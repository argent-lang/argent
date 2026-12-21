//! Declared source-value types before actor handles are erased to Sil byte arrays.

use std::collections::{BTreeMap, BTreeSet};

use silverscript_lang::ast::{
    ArrayDim, BinaryOp, Expr, ExprKind, IndexedIntrospectionKind, IntrospectionKind, Span, UnaryOp, UnarySuffixKind,
};

use crate::compiler::resolve::{ActorSourceBinding, Binding, LocalId, ResolvedDeclaration, ResolvedModules, ResolvedName};
use crate::compiler::syntax::node::{ChildEdge, DeclId, NodeId, RootSlot, SourceNodeCursor, SymbolKind};
use crate::compiler::syntax::source::Origin;
use crate::compiler::syntax::{Cardinality, EmitSpec, word};

use super::ConstResolver;
use super::types::{CallableId, CallableSignature, ResolvedType, ResolvedTypeBase, TypeTable};

#[derive(Clone, Debug)]
pub(super) struct SourceValueType {
    pub(super) base: ResolvedTypeBase,
    pub(super) dimensions: Vec<ArrayDim>,
    /// Only a direct linked actor literal supports both its authored and base views.
    pub(super) literal_base: Option<DeclId>,
}

impl SourceValueType {
    pub(super) fn declared(ty: &ResolvedType) -> Self {
        let dimensions = match ty.array {
            Some(crate::compiler::syntax::ArrayDim::Dynamic) => vec![ArrayDim::Dynamic],
            Some(crate::compiler::syntax::ArrayDim::Fixed(length)) => vec![ArrayDim::Fixed(length)],
            None => Vec::new(),
        };
        Self { base: ty.base.clone(), dimensions, literal_base: None }
    }

    pub(super) fn element(&self) -> Option<Self> {
        let mut element = self.clone();
        element.dimensions.pop()?;
        Some(element)
    }

    pub(super) fn is_nominal(&self) -> bool {
        self.base.is_p2sh() || matches!(self.base, ResolvedTypeBase::ActorHandle(_) | ResolvedTypeBase::ActorEnum(_))
    }

    pub(super) fn is_nominal_concat_operand(&self) -> bool {
        self.base.is_p2sh()
            || matches!(self.base, ResolvedTypeBase::ActorHandle(_))
            || (matches!(self.base, ResolvedTypeBase::ActorEnum(_)) && !self.dimensions.is_empty())
    }

    pub(super) fn is_bytes32(&self) -> bool {
        matches!(&self.base, ResolvedTypeBase::Builtin(name) if name == "byte") && self.dimensions == [ArrayDim::Fixed(32)]
    }

    pub(super) fn concat_nominal_arrays(left: &Self, right: &Self) -> Option<Self> {
        if !left.is_nominal()
            || left.base != right.base
            || left.dimensions.is_empty()
            || left.dimensions.len() != right.dimensions.len()
        {
            return None;
        }
        let inner_len = left.dimensions.len() - 1;
        let inner_mismatch = left.dimensions[..inner_len].iter().zip(&right.dimensions[..inner_len]).any(|(l, r)| match (l, r) {
            (ArrayDim::Fixed(a), ArrayDim::Fixed(b)) => a != b,
            (ArrayDim::Dynamic, ArrayDim::Fixed(_)) | (ArrayDim::Fixed(_), ArrayDim::Dynamic) => true,
            _ => false,
        });
        if inner_mismatch {
            return None;
        }
        let outer = match (left.dimensions.last(), right.dimensions.last()) {
            (Some(ArrayDim::Fixed(a)), Some(ArrayDim::Fixed(b))) => a.checked_add(*b).map_or(ArrayDim::Inferred, ArrayDim::Fixed),
            _ => ArrayDim::Inferred,
        };
        let mut dimensions = left.dimensions[..inner_len].to_vec();
        dimensions.push(outer);
        Some(Self { base: left.base.clone(), dimensions, literal_base: None })
    }

    pub(super) fn has_proven_shape_mismatch(&self, other: &Self) -> bool {
        self.dimensions.len() != other.dimensions.len()
            || self.dimensions.iter().zip(&other.dimensions).any(|(left, right)| match (left, right) {
                (ArrayDim::Fixed(left), ArrayDim::Fixed(right)) => left != right,
                (ArrayDim::Dynamic, ArrayDim::Fixed(_)) | (ArrayDim::Fixed(_), ArrayDim::Dynamic) => true,
                _ => false,
            })
    }
}

struct InputReferenceType {
    state: Option<DeclId>,
    ranged: bool,
}

impl InputReferenceType {
    fn new(state: Option<DeclId>, cardinality: &Cardinality) -> Self {
        Self { state, ranged: !matches!(cardinality, Cardinality::One) }
    }

    fn state_value(&self) -> Option<SourceValueType> {
        Some(SourceValueType {
            base: ResolvedTypeBase::State(self.state?),
            dimensions: if self.ranged { vec![ArrayDim::Dynamic] } else { Vec::new() },
            literal_base: None,
        })
    }
}

/// Queries bound declarations, not initializer provenance or generated Sil types.
pub(super) struct SourceValueResolver<'a, 'src> {
    pub(super) program: &'a ResolvedModules<'src>,
    types: &'a TypeTable,
    pub(super) owner: DeclId,
    references: BTreeMap<(usize, usize), Binding>,
    type_sites: BTreeMap<usize, SourceValueType>,
    locals: BTreeMap<LocalId, SourceValueType>,
    consumed_inputs: BTreeMap<LocalId, InputReferenceType>,
    observed_inputs: BTreeMap<LocalId, BTreeMap<String, InputReferenceType>>,
    emitted_outputs: BTreeMap<LocalId, bool>,
    grouped_outputs: BTreeMap<LocalId, BTreeMap<String, bool>>,
    actor_state: Option<DeclId>,
}

impl<'a, 'src> SourceValueResolver<'a, 'src> {
    pub(super) fn new(program: &'a ResolvedModules<'src>, types: &'a TypeTable, owner: DeclId, constants: &ConstResolver) -> Self {
        let bindings = program.bindings(owner);
        let mut references = BTreeMap::new();
        let mut type_sites = BTreeMap::new();
        let mut indexed_types = BTreeMap::new();
        for (site, binding) in &bindings.sites {
            let node = program.nodes().node(*site);
            let Origin::Authored { start, end, .. } = node.origin else { continue };
            references.insert((start, end), binding.clone());
            let Some(authored) = program.type_use(*site) else { continue };
            let base = match binding {
                Binding::Source(ResolvedName::Declaration(id)) if authored.actor_state.is_some() => ResolvedTypeBase::ActorHandle(*id),
                Binding::Source(ResolvedName::Declaration(id)) if id.kind() == SymbolKind::State => ResolvedTypeBase::State(*id),
                Binding::Source(ResolvedName::Declaration(id)) if id.kind() == SymbolKind::ActorEnum => {
                    ResolvedTypeBase::ActorEnum(*id)
                }
                Binding::Source(ResolvedName::AppMember(member)) if member.actor.kind() == SymbolKind::ActorEnum => {
                    ResolvedTypeBase::ActorEnum(member.actor)
                }
                _ => ResolvedTypeBase::Builtin(authored.ty.base.type_name()),
            };
            let dimensions = authored
                .ty
                .array_dims
                .iter()
                .enumerate()
                .map(|(index, dimension)| {
                    if let ArrayDim::Constant(_) = dimension
                        && let Some(constant) = bindings.dimension_constants.get(&(*site, index))
                        && let Some(name) = types.display_names.get(constant)
                        && let Ok(value) = constants.resolve_int(name)
                        && let Ok(length) = usize::try_from(value)
                    {
                        return ArrayDim::Fixed(length);
                    }
                    dimension.clone()
                })
                .collect();
            let value = SourceValueType { base, dimensions, literal_base: None };
            type_sites.insert(start, value.clone());
            indexed_types.insert(*site, value);
        }
        let mut locals = BTreeMap::new();
        for (site, binding) in &bindings.sites {
            let Binding::Local(local) = binding else { continue };
            let mut address = program.nodes().node(*site).address.clone();
            match address.children.pop() {
                Some(ChildEdge::BindingName) => {}
                Some(ChildEdge::LoopBinding) => {
                    locals.insert(*local, Self::builtin("int"));
                    continue;
                }
                Some(ChildEdge::ParamName(index)) if matches!(address.root, RootSlot::Entry(_)) => {
                    address.children.push(ChildEdge::CallTarget);
                    if let Some(Binding::InterfaceMethod { interface, index: method }) =
                        program.nodes().find(&address).and_then(|id| bindings.sites.get(&id))
                        && let Some(param) = types.dispatch_methods[&(*interface, *method)].params.get(index)
                    {
                        locals.insert(*local, SourceValueType::declared(param));
                    }
                    continue;
                }
                _ => continue,
            }
            address.children.push(ChildEdge::TypeUse);
            if let Some(ty) = program.nodes().find(&address).and_then(|site| indexed_types.get(&site)) {
                locals.insert(*local, ty.clone());
            }
        }
        for ((root, index), local) in &bindings.parameter_ids {
            let ty = match root {
                RootSlot::Declaration => {
                    types.callables.get(&CallableId { owner, member: None }).and_then(|sig| sig.params.get(*index))
                }
                RootSlot::ActorFunction(member) => {
                    types.callables.get(&CallableId { owner, member: Some(*member) }).and_then(|sig| sig.params.get(*index))
                }
                RootSlot::Entry(entry) => types.entry_params.get(&(owner, *entry, *index)),
                _ => None,
            };
            if let Some(ty) = ty {
                locals.insert(*local, SourceValueType::declared(ty));
            }
        }
        locals.extend(bindings.entry_spawn_covenants.values().map(|local| (*local, Self::builtin(word::COVENANT_ID))));
        let mut resolver = Self {
            program,
            types,
            owner,
            references,
            type_sites,
            locals,
            consumed_inputs: BTreeMap::new(),
            observed_inputs: BTreeMap::new(),
            emitted_outputs: BTreeMap::new(),
            grouped_outputs: BTreeMap::new(),
            actor_state: types.actor_states.get(&owner).copied(),
        };
        resolver.seed_clause_references();
        resolver
    }

    fn actor_state(&self, actor: DeclId) -> Option<DeclId> {
        self.program.actor_state(actor).filter(|state| !self.program.is_implicit_state(*state))
    }

    fn interaction_state(&self, site: NodeId) -> Option<DeclId> {
        let bindings = self.program.bindings(self.owner);
        if let Some(state) = bindings.open_state_targets.get(&site) {
            return Some(*state);
        }
        if let Some(target) = bindings.actor_targets.get(&site) {
            let actor = match target {
                ResolvedName::Declaration(actor) => *actor,
                ResolvedName::AppMember(member) => member.actor,
                _ => return None,
            };
            return self.actor_state(actor);
        }
        let value = match bindings.local_actor_targets.get(&site)? {
            ActorSourceBinding::Local(local) => self.locals.get(local)?.clone(),
            ActorSourceBinding::StateField(index) => {
                let state = self.storage_state(self.actor_state?)?;
                SourceValueType::declared(self.types.state_fields.get(&(state, *index))?)
            }
        };
        match value.base {
            ResolvedTypeBase::ActorHandle(state) => Some(state),
            _ => None,
        }
    }

    fn seed_clause_references(&mut self) {
        let ResolvedDeclaration::Actor(actor) = self.program.declaration(self.owner) else { return };
        let bindings = self.program.bindings(self.owner);
        for (entry_index, entry) in actor.entries.iter().enumerate() {
            for (index, input) in entry.consumes.iter().enumerate() {
                if let Some(local) = bindings.entry_consumes.get(&(entry_index, index)) {
                    let state = bindings.entry_consume_targets.get(&(entry_index, index)).and_then(|target| self.actor_state(*target));
                    self.consumed_inputs.insert(*local, InputReferenceType::new(state, &input.cardinality));
                }
            }
            for (observe_index, observe) in entry.observes.iter().enumerate() {
                let Some(group) = bindings.entry_observes.get(&(entry_index, observe_index)) else { continue };
                self.grouped_outputs.insert(
                    *group,
                    observe.outputs.iter().map(|output| (output.name.clone(), output.cardinality != Cardinality::One)).collect(),
                );
                for (input_index, input) in observe.inputs.iter().enumerate() {
                    let cursor = SourceNodeCursor::new(self.owner, RootSlot::Entry(entry_index))
                        .child(ChildEdge::Observe(observe_index))
                        .child(ChildEdge::ObservedInput(input_index))
                        .child(ChildEdge::ActorTarget);
                    let site = self.program.nodes().find(&cursor.address);
                    let state = site.and_then(|site| self.interaction_state(site));
                    if let (Some(site), Some(state)) = (site, state)
                        && bindings.open_state_targets.contains_key(&site)
                        && let Some(ActorSourceBinding::Local(local)) = bindings.local_actor_targets.get(&site)
                    {
                        self.locals.insert(
                            *local,
                            SourceValueType { base: ResolvedTypeBase::ActorHandle(state), dimensions: Vec::new(), literal_base: None },
                        );
                    }
                    self.observed_inputs
                        .entry(*group)
                        .or_default()
                        .insert(input.name.clone(), InputReferenceType::new(state, &input.cardinality));
                }
            }
            for (index, spawn) in entry.spawns.iter().enumerate() {
                if let Some(group) = bindings.entry_spawns.get(&(entry_index, index)) {
                    self.grouped_outputs.insert(
                        *group,
                        spawn.outputs.iter().map(|output| (output.name.clone(), output.cardinality != Cardinality::One)).collect(),
                    );
                }
            }
            if let EmitSpec::Outputs(outputs) = &entry.emits {
                for (index, output) in outputs.iter().enumerate() {
                    if let Some(local) = bindings.entry_emits.get(&(entry_index, index)) {
                        self.emitted_outputs.insert(*local, output.cardinality != Cardinality::One);
                    }
                }
            }
        }
    }

    fn group_member<'expr>(&self, expr: &'expr Expr<'_>, side: &str) -> Option<(LocalId, &'expr str)> {
        let ExprKind::FieldAccess { source, field, .. } = &expr.kind else { return None };
        let ExprKind::FieldAccess { source: group, field: members, .. } = &source.kind else { return None };
        let Some(Binding::Local(group)) = self.binding(group.span) else { return None };
        (members == side).then_some((*group, field))
    }

    fn input_reference(&self, expr: &Expr<'_>) -> Option<&InputReferenceType> {
        match &expr.kind {
            ExprKind::Identifier(_) => {
                let Some(Binding::Local(local)) = self.binding(expr.span) else { return None };
                self.consumed_inputs.get(local)
            }
            _ => {
                let (group, field) = self.group_member(expr, word::INPUTS)?;
                self.observed_inputs.get(&group)?.get(field)
            }
        }
    }

    fn output_is_ranged(&self, expr: &Expr<'_>) -> Option<bool> {
        if let ExprKind::Identifier(_) = &expr.kind {
            let Some(Binding::Local(local)) = self.binding(expr.span) else { return None };
            return self.emitted_outputs.get(local).copied();
        }
        let (group, field) = self.group_member(expr, word::OUTPUTS)?;
        self.grouped_outputs.get(&group)?.get(field).copied()
    }

    pub(super) fn binding(&self, span: Span<'_>) -> Option<&Binding> {
        self.references.get(&(span.start(), span.end()))
    }

    pub(super) fn type_at(&self, span: Span<'_>) -> Option<SourceValueType> {
        self.type_sites.get(&span.start()).cloned()
    }

    pub(super) fn callable(&self, span: Span<'_>) -> Option<&CallableSignature> {
        let callable = CallableId::from_binding(self.owner, self.binding(span)?)?;
        self.types.callables.get(&callable)
    }

    pub(super) fn named_value(&self, span: Span<'_>, name: &str) -> Option<SourceValueType> {
        match self.binding(span)? {
            Binding::Local(local) => self.locals.get(local).cloned().or_else(|| self.consumed_inputs.get(local)?.state_value()),
            Binding::ActorField => self.actor_state.and_then(|state| {
                self.field(&SourceValueType { base: ResolvedTypeBase::State(state), dimensions: Vec::new(), literal_base: None }, name)
            }),
            Binding::Source(ResolvedName::Declaration(id)) if id.kind() == SymbolKind::Const => {
                self.types.constants.get(id).map(SourceValueType::declared)
            }
            Binding::EnumVariant { enumeration, .. } => {
                Some(SourceValueType { base: ResolvedTypeBase::ActorEnum(*enumeration), dimensions: Vec::new(), literal_base: None })
            }
            Binding::Source(ResolvedName::Declaration(id)) if id.kind() == SymbolKind::ActorEnum => Some(SourceValueType {
                base: ResolvedTypeBase::ActorEnum(*id),
                dimensions: vec![ArrayDim::Inferred],
                literal_base: None,
            }),
            Binding::Source(ResolvedName::AppMember(member)) if member.actor.kind() == SymbolKind::ActorEnum => {
                Some(SourceValueType {
                    base: ResolvedTypeBase::ActorEnum(member.actor),
                    dimensions: vec![ArrayDim::Inferred],
                    literal_base: None,
                })
            }
            Binding::Source(ResolvedName::AppMember(member)) if member.actor.kind() == SymbolKind::Actor => {
                let state = self.actor_state(member.actor)?;
                Some(SourceValueType {
                    base: ResolvedTypeBase::ActorHandle(state),
                    dimensions: Vec::new(),
                    literal_base: self.storage_state(state),
                })
            }
            _ => None,
        }
    }

    fn storage_state(&self, mut state: DeclId) -> Option<DeclId> {
        let mut visited = BTreeSet::new();
        loop {
            if !visited.insert(state) {
                return None;
            }
            let ResolvedDeclaration::State(declaration) = self.program.declaration(state) else { return None };
            let Some(expansion) = &declaration.expansion else { return Some(state) };
            let ResolvedName::Declaration(base) = *self.program.bindings(state).names.get(&expansion.base)? else { return None };
            state = base;
        }
    }

    pub(super) fn field(&self, source: &SourceValueType, field: &str) -> Option<SourceValueType> {
        if !source.dimensions.is_empty() {
            return None;
        }
        let (state, is_physical_state) = match &source.base {
            ResolvedTypeBase::State(state) => (*state, false),
            ResolvedTypeBase::Builtin(name) if name == "State" => (self.storage_state(self.actor_state?)?, true),
            _ => return None,
        };
        let ResolvedDeclaration::State(declaration) = self.program.declaration(state) else { return None };
        if let Some(expansion) = &declaration.expansion {
            if let Some(digest) = expansion.digests.iter().find(|digest| digest.field == field) {
                let ResolvedName::Declaration(state) = *self.program.bindings(state).names.get(&digest.state)? else { return None };
                return Some(SourceValueType { base: ResolvedTypeBase::State(state), dimensions: Vec::new(), literal_base: None });
            }
            let storage = self.storage_state(state)?;
            return self.field(
                &SourceValueType { base: ResolvedTypeBase::State(storage), dimensions: Vec::new(), literal_base: None },
                field,
            );
        }
        let index = declaration.fields.iter().position(|candidate| candidate.name == field)?;
        if !is_physical_state && declaration.fields[index].virtual_slot {
            return None;
        }
        if let Some(ty) = self.types.state_fields.get(&(state, index)) {
            return Some(SourceValueType::declared(ty));
        }
        // A linked actor's state need not belong to the selected source closure.
        TypeTable::resolve_type(self.program, state, &declaration.fields[index].ty).ok().as_ref().map(SourceValueType::declared)
    }

    fn builtin(name: &str) -> SourceValueType {
        SourceValueType { base: ResolvedTypeBase::Builtin(name.to_string()), dimensions: Vec::new(), literal_base: None }
    }

    fn input_member(field: &str) -> Option<SourceValueType> {
        match field {
            word::COVENANT_ID => Some(Self::builtin(word::COVENANT_ID)),
            word::VALUE => Some(Self::builtin("int")),
            _ => None,
        }
    }

    fn builtin_bytes(dimension: ArrayDim) -> SourceValueType {
        SourceValueType { base: ResolvedTypeBase::Builtin("byte".to_string()), dimensions: vec![dimension], literal_base: None }
    }

    fn parse_builtin_type_name(name: &str) -> Option<SourceValueType> {
        match name {
            "int" | "bool" | "byte" | "string" | "temporal" | "pubkey" | "sig" | "datasig" | word::COVENANT_ID | word::P2SH => {
                Some(Self::builtin(name))
            }
            "byte[]" => Some(Self::builtin_bytes(ArrayDim::Dynamic)),
            _ => {
                let rest = name.strip_prefix("byte[")?.strip_suffix(']')?;
                let len = rest.parse::<usize>().ok()?;
                Some(Self::builtin_bytes(ArrayDim::Fixed(len)))
            }
        }
    }

    pub(super) fn cast_target(&self, name: &str, name_span: Span<'_>) -> Option<SourceValueType> {
        if let Some(target_name) = name.strip_prefix("__as_cast_") {
            return self.type_at(name_span).or_else(|| Self::parse_builtin_type_name(target_name));
        }
        if self.callable(name_span).is_some() {
            return None;
        }
        Self::parse_builtin_type_name(name)
    }

    pub(super) fn call_result(&self, name: &str, name_span: Span<'_>, args: &[Expr<'_>]) -> Option<SourceValueType> {
        if let Some(Binding::InterfaceMethod { interface, index }) = self.binding(name_span) {
            return self.types.dispatch_methods.get(&(*interface, *index)).map(|call| SourceValueType::declared(&call.result));
        }
        if name == word::STATE && matches!(self.binding(name_span), Some(Binding::Builtin)) {
            let [reference] = args else { return None };
            if matches!(self.binding(reference.span), Some(Binding::RuntimeRoot))
                && matches!(&reference.kind, ExprKind::Identifier(ident) if ident == "self")
            {
                return self.actor_state.map(|state| SourceValueType {
                    base: ResolvedTypeBase::State(state),
                    dimensions: Vec::new(),
                    literal_base: None,
                });
            }
            return self.expression(reference);
        }
        if name == "readInputState" && matches!(self.binding(name_span), Some(Binding::Builtin)) {
            return self.actor_state.and_then(|state| self.storage_state(state)).map(|_| Self::builtin("State"));
        }
        if let Some(signature) = self.callable(name_span) {
            return signature.result.as_ref().map(SourceValueType::declared);
        }
        if let Some(target) = self.cast_target(name, name_span) {
            return Some(target);
        }
        match name {
            "blake2b" | "blake2bWithKey" | "blake2s" | "blake3" | "blake3WithKey" | "sha256" | "OpSha256" | "templateHash"
            | "digest" | "OpInputCovenantId" | "OpOutputCovenantId" | "OpOutpointTxId" => {
                Some(Self::builtin_bytes(ArrayDim::Fixed(32)))
            }
            "qm31Add" | "qm31Sub" | "qm31Mul" => {
                let [left, right] = args else { return None };
                let dimension = match (self.qm31_operand_dimension(left)?, self.qm31_operand_dimension(right)?) {
                    (ArrayDim::Fixed(16), _) | (_, ArrayDim::Fixed(16)) => ArrayDim::Fixed(16),
                    (ArrayDim::Fixed(left), ArrayDim::Fixed(right)) => ArrayDim::Fixed(left.max(right)),
                    _ => ArrayDim::Dynamic,
                };
                Some(Self::builtin_bytes(dimension))
            }
            "qm31Inv" => {
                let [operand] = args else { return None };
                self.qm31_operand_dimension(operand).map(Self::builtin_bytes)
            }
            "OpTxInputSpkSubstr"
            | "OpTxOutputSpkSubstr"
            | "OpTxPayloadSubstr"
            | "OpTxInputScriptSigSubstr"
            | "OpTxSubnetId"
            | "OpNum2Bin" => Some(Self::builtin_bytes(ArrayDim::Dynamic)),
            "OpBin2Num"
            | "signed"
            | "unsigned"
            | "OpCovInputCount"
            | "OpCovInputIdx"
            | "OpAuthOutputCount"
            | "OpAuthOutputIdx"
            | "OpCovOutputCount"
            | "OpCovOutputIdx"
            | "OpOutpointIndex"
            | "OpTxGas"
            | "OpTxInputScriptSigLen"
            | "OpTxInputSeq"
            | "OpTxInputSpkLen"
            | "OpTxOutputSpkLen"
            | "OpTxPayloadLen" => Some(Self::builtin("int")),
            "checkSig" | "checkSigEcdsa" | "checkMsgSig" | "checkMsgSigEcdsa" | "co_spent" | "OpTxInputIsCoinbase" => {
                Some(Self::builtin("bool"))
            }
            _ => None,
        }
    }

    fn qm31_operand_dimension(&self, operand: &Expr<'_>) -> Option<ArrayDim> {
        let ty = self.expression(operand)?;
        if !matches!(&ty.base, ResolvedTypeBase::Builtin(name) if name == "byte") {
            return None;
        }
        match ty.dimensions.as_slice() {
            [ArrayDim::Fixed(width @ (4 | 8 | 16))] => Some(ArrayDim::Fixed(*width)),
            [ArrayDim::Dynamic | ArrayDim::Inferred] => Some(ArrayDim::Dynamic),
            _ => None,
        }
    }

    /// Infer an inline flat `byte[32][N]` array literal's handle type only when
    /// it appears as a `+` operand and every element proves the same scalar
    /// nominal handle state. Never propagates `literal_base`.
    pub(super) fn concat_operand(&self, expr: &Expr<'_>) -> Option<SourceValueType> {
        if let ExprKind::Array { type_span, values, .. } = &expr.kind
            && let Some(carrier) = self.type_at(*type_span)
            && matches!(&carrier.base, ResolvedTypeBase::Builtin(name) if name == "byte")
            && let [ArrayDim::Fixed(32), outer] = carrier.dimensions.as_slice()
            && !values.is_empty()
        {
            let mut common_state: Option<DeclId> = None;
            for value in values {
                let Some(element) = self.expression(value) else {
                    return Some(carrier);
                };
                let ResolvedTypeBase::ActorHandle(state) = element.base else {
                    return Some(carrier);
                };
                if !element.dimensions.is_empty() || common_state.is_some_and(|existing| existing != state) {
                    return Some(carrier);
                }
                common_state = Some(state);
            }
            if let Some(state) = common_state {
                return Some(SourceValueType {
                    base: ResolvedTypeBase::ActorHandle(state),
                    dimensions: vec![outer.clone()],
                    literal_base: None,
                });
            }
        }
        self.expression(expr)
    }

    pub(super) fn expression(&self, expr: &Expr<'_>) -> Option<SourceValueType> {
        match &expr.kind {
            ExprKind::Identifier(name) => self.named_value(expr.span, name),
            ExprKind::Int(_) | ExprKind::NumberWithUnit { .. } => Some(Self::builtin("int")),
            ExprKind::Bool(_) => Some(Self::builtin("bool")),
            ExprKind::Byte(_) => Some(Self::builtin("byte")),
            ExprKind::String(_) => Some(Self::builtin("string")),
            ExprKind::Temporal(_) | ExprKind::DateLiteral(_) => Some(Self::builtin("temporal")),
            ExprKind::Unary { op, .. } => Some(match op {
                UnaryOp::Not => Self::builtin("bool"),
                UnaryOp::Neg => Self::builtin("int"),
            }),
            ExprKind::Binary { op, left, right } => match op {
                BinaryOp::Eq
                | BinaryOp::Ne
                | BinaryOp::Lt
                | BinaryOp::Le
                | BinaryOp::Gt
                | BinaryOp::Ge
                | BinaryOp::And
                | BinaryOp::Or => Some(Self::builtin("bool")),
                BinaryOp::Add => {
                    let left_ty = self.concat_operand(left);
                    let right_ty = self.concat_operand(right);
                    if left_ty.as_ref().is_some_and(SourceValueType::is_nominal_concat_operand)
                        || right_ty.as_ref().is_some_and(SourceValueType::is_nominal_concat_operand)
                    {
                        return match (left_ty, right_ty) {
                            (Some(l), Some(r)) => SourceValueType::concat_nominal_arrays(&l, &r),
                            _ => None,
                        };
                    }
                    if let Some(left_ty) = left_ty
                        && matches!(&left_ty.base, ResolvedTypeBase::Builtin(name) if name == "byte" || name.starts_with("byte["))
                    {
                        Some(Self::builtin_bytes(ArrayDim::Dynamic))
                    } else {
                        Some(Self::builtin("int"))
                    }
                }
                _ => Some(Self::builtin("int")),
            },
            ExprKind::Ternary { then_expr, else_expr, .. } => {
                let then_ty = self.expression(then_expr)?;
                let else_ty = self.expression(else_expr)?;
                (then_ty.base == else_ty.base && !then_ty.has_proven_shape_mismatch(&else_ty)).then_some(then_ty)
            }
            ExprKind::UnarySuffix { kind: UnarySuffixKind::Length, .. } => Some(Self::builtin("int")),
            ExprKind::Introspection(kind) => Some(match kind {
                IntrospectionKind::ActiveScriptPubKey => Self::builtin_bytes(ArrayDim::Dynamic),
                IntrospectionKind::ActiveInputIndex
                | IntrospectionKind::ThisBytecodeSize
                | IntrospectionKind::ThisBytecodeSizeDataPrefix
                | IntrospectionKind::TxVersion
                | IntrospectionKind::TxInputsLength
                | IntrospectionKind::TxOutputsLength => Self::builtin("int"),
            }),
            ExprKind::IndexedIntrospection { kind, .. } => Some(match kind {
                IndexedIntrospectionKind::InputScriptPubKey
                | IndexedIntrospectionKind::OutputScriptPubKey
                | IndexedIntrospectionKind::InputSigScript => Self::builtin_bytes(ArrayDim::Dynamic),
                IndexedIntrospectionKind::InputOutpointTxId => Self::builtin_bytes(ArrayDim::Fixed(32)),
                IndexedIntrospectionKind::InputValue
                | IndexedIntrospectionKind::OutputValue
                | IndexedIntrospectionKind::InputOutpointIndex => Self::builtin("int"),
            }),
            ExprKind::Call { name, name_span, args, .. } => self.call_result(name, *name_span, args),
            ExprKind::ArrayIndex { source, .. } => self.expression(source)?.element(),
            ExprKind::FieldAccess { source, field, .. } => {
                if let Some(input) = self.input_reference(expr) {
                    return input.state_value();
                }
                if matches!(self.binding(source.span), Some(Binding::RuntimeRoot))
                    && matches!(&source.kind, ExprKind::Identifier(name) if name == "self")
                {
                    if let Some(state) = self.actor_state
                        && let Some(field_ty) = self.field(
                            &SourceValueType { base: ResolvedTypeBase::State(state), dimensions: Vec::new(), literal_base: None },
                            field,
                        )
                    {
                        return Some(field_ty);
                    }
                    return Self::input_member(field);
                }
                let (reference, indexed) = match &source.kind {
                    ExprKind::ArrayIndex { source, .. } => (source.as_ref(), true),
                    _ => (source.as_ref(), false),
                };
                if let Some(input) = self.input_reference(reference)
                    && input.ranged == indexed
                    && let Some(member) = Self::input_member(field)
                {
                    return Some(member);
                }
                if field == word::VALUE && self.output_is_ranged(reference) == Some(indexed) {
                    return Some(Self::builtin("int"));
                }
                self.field(&self.expression(source)?, field)
            }
            ExprKind::StructLiteral { name_span, .. } | ExprKind::New { name_span, .. } => self.type_at(*name_span),
            ExprKind::Array { type_span, .. } => self.type_at(*type_span),
            ExprKind::Append { source, args, .. } => {
                let mut ty = self.expression(source)?;
                if let ArrayDim::Fixed(length) = ty.dimensions.last_mut()? {
                    *length = length.checked_add(args.len())?;
                }
                Some(ty)
            }
            ExprKind::Slice { source, .. } => {
                let mut ty = self.expression(source)?;
                *ty.dimensions.last_mut()? = ArrayDim::Dynamic;
                Some(ty)
            }
            ExprKind::Split { source, .. } => {
                let mut ty = self.expression(source)?;
                *ty.dimensions.last_mut()? = ArrayDim::Inferred;
                Some(ty)
            }
        }
    }

    pub(super) fn display(&self, ty: &SourceValueType) -> String {
        let source_name = |id| {
            self.program
                .source_declaration_name(self.owner.module, id)
                .unwrap_or_else(|| self.program.declaration(id).name().to_string())
        };
        let mut name = match &ty.base {
            ResolvedTypeBase::ActorHandle(state) => format!("actor_type<{}>", source_name(*state)),
            ResolvedTypeBase::ActorEnum(id) | ResolvedTypeBase::State(id) | ResolvedTypeBase::Actor(id) => source_name(*id),
            ResolvedTypeBase::Builtin(name) => name.clone(),
        };
        for dimension in &ty.dimensions {
            match dimension {
                ArrayDim::Fixed(length) => name.push_str(&format!("[{length}]")),
                ArrayDim::Constant(length) => name.push_str(&format!("[{length}]")),
                ArrayDim::Dynamic | ArrayDim::Inferred => name.push_str("[]"),
            }
        }
        name
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::compiler::loader::load_inline_program;

    #[test]
    fn signature_builtins_infer_scalar_bool() {
        let program = load_inline_program("signature-builtins.ag".into(), "fn probe() -> bool { return true; }".into())
            .expect("source resolves");
        let names = program.selected_declaration_names(None, &[]).expect("declarations resolve");
        let types = TypeTable::new(&program, &names).expect("source types resolve");
        let constants = ConstResolver::from_resolved(&program, &names);
        let resolver = SourceValueResolver::new(&program, &types, types.names["probe"], &constants);
        let span = Span::new("", 0, 0).expect("valid empty span");

        for name in ["checkSig", "checkSigEcdsa", "checkMsgSig", "checkMsgSigEcdsa"] {
            let result = resolver.call_result(name, span, &[]);
            assert_eq!(result.as_ref().map(|ty| resolver.display(ty)).as_deref(), Some("bool"), "{name}");
        }
        for name in ["checkDataSig", "checkMultiSig"] {
            assert!(resolver.call_result(name, span, &[]).is_none(), "{name}");
        }
    }
}
