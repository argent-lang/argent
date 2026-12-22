//! Bind public methods and validate dispatch sites before Sil lowering.

use std::collections::{BTreeMap, BTreeSet};

use argent_artifact::dispatch::{DISPATCH_CODEC_VERSION, DispatchBus, DispatchField, DispatchLayout, DispatchMethod, DispatchType};
use silverscript_lang::ast::{
    Expr, ExprKind, Span, Statement,
    visit::{AstVisitorMut, walk_expr_mut, walk_statement_mut},
};

use crate::compiler::loader::{ResolvedDeclaration, ResolvedModules};
use crate::compiler::resolve::{Binding, LocalId, ResolvedName};
use crate::compiler::syntax::node::{ChildEdge, DeclId, EntryId, RootSlot, SourceNodeCursor, SymbolKind};
use crate::compiler::syntax::source::Origin;
use crate::compiler::syntax::{ArrayDim, AuthoredEntryStatement, EntryKind, is_p2sh_input_binding, word};
use crate::error::{ArgentError, Result};

use super::link::LinkedActorId;
use super::source_values::{SourceValueResolver, SourceValueType};
use super::{AppCompilationContext, ResolvedType, ResolvedTypeBase, StaticActorId, TypeTable};

#[cfg(test)]
mod tests;

pub(crate) type MethodKey = (DeclId, usize);

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(crate) enum DispatchTarget {
    CovenantId,
    P2shInput,
}

#[derive(Debug)]
pub(crate) struct MethodPlan {
    pub(crate) schema: DispatchMethod,
    pub(crate) layout: DispatchLayout,
    pub(crate) params: Vec<ResolvedType>,
    pub(crate) result: ResolvedType,
}

#[derive(Debug, Default)]
pub(crate) struct DispatchPlan {
    pub(crate) has_bus: bool,
    pub(crate) serves: BTreeMap<EntryId, MethodKey>,
    // One representative per method ID, sorted by the full ID.
    method_order: Vec<MethodKey>,
    calls: CallSites,
    fixed_inputs: BTreeMap<CallSite, StaticActorId>,
}

impl DispatchPlan {
    pub(crate) fn method_table(&self, types: &TypeTable) -> Vec<DispatchMethod> {
        self.method_order.iter().map(|key| types.dispatch_methods[key].schema.clone()).collect()
    }

    pub(crate) fn method_ordinal(&self, types: &TypeTable, key: MethodKey) -> usize {
        let id = types.dispatch_methods[&key].layout.method_id;
        self.method_order
            .binary_search_by_key(&id, |key| types.dispatch_methods[key].layout.method_id)
            .expect("dispatch method is in the artifact method table")
    }

    pub(crate) fn bus(&self, entry: EntryId, types: &TypeTable) -> Option<DispatchBus> {
        self.has_bus.then(|| match self.serves.get(&entry) {
            Some(key) => DispatchBus::Serve { method: types.dispatch_methods[key].schema.clone() },
            None => DispatchBus::Empty,
        })
    }

    pub(crate) fn call(&self, owner: DeclId, span: Span<'_>) -> Option<(MethodKey, DispatchTarget)> {
        self.calls.get(&(owner, span.start(), span.end())).copied()
    }

    pub(crate) fn called_methods(&self, actor: DeclId) -> BTreeSet<(MethodKey, DispatchTarget)> {
        self.calls.iter().filter_map(|((owner, _, _), call)| (*owner == actor).then_some(*call)).collect()
    }

    pub(crate) fn fixed_input(&self, owner: DeclId, span: Span<'_>) -> Option<&StaticActorId> {
        self.fixed_inputs.get(&(owner, span.start(), span.end()))
    }

    pub(crate) fn local_fixed_targets(&self, owner: DeclId) -> impl Iterator<Item = DeclId> {
        self.fixed_inputs.iter().filter_map(move |((caller, _, _), target)| match target {
            StaticActorId::InApp(actor) if *caller == owner => Some(*actor),
            _ => None,
        })
    }

    pub(crate) fn validate_fixed_layouts(&self, model: &AppCompilationContext<'_>) -> Result<()> {
        for (&(owner, start, end), target) in &self.fixed_inputs {
            if let StaticActorId::InApp(actor) = target
                && (!model.fixed_actors.contains(actor) || !model.has_empty_physical_layout(*actor)?)
            {
                return Err(model.resolution.error_at_origin(
                    Origin::Authored { source: model.resolution.nodes().source(owner), start, end },
                    fixed_script_error(&model.types.display_names[actor]),
                ));
            }
        }
        Ok(())
    }

    pub(crate) fn build(model: &AppCompilationContext<'_>, constants: &super::ConstResolver) -> Result<Self> {
        let methods: BTreeMap<_, _> =
            model.types.dispatch_methods.iter().map(|(&key, method)| (method.layout.method_id, key)).collect();
        let mut plan = Self { method_order: methods.into_values().collect(), ..Self::default() };
        for (owner, _) in model.app_actors.iter_with_ids() {
            let actor = model.actor_by_decl(owner)?;
            let bound = &model.resolution.bindings(owner).names;
            let mut implemented = BTreeMap::new();
            for interface in &actor.implements {
                let ResolvedName::Declaration(id) = bound[interface] else { unreachable!("bound interface declaration") };
                if implemented.insert(id, interface).is_some() {
                    return Err(ArgentError::at(
                        model.resolution.declaration_path(owner),
                        format!("repeated implements `{interface}`"),
                    ));
                }
                plan.has_bus = true;
            }
            let mut served = BTreeSet::new();
            for (index, entry) in actor.entries.iter().enumerate() {
                let id = EntryId { actor: owner, index };
                let body = model.resolution.entry_body(id)?;
                for (index, stmt) in body.iter().enumerate() {
                    let AuthoredEntryStatement::Serve { interface, method, method_span, binders, .. } = stmt else { continue };
                    let name = interface.segments.join("::");
                    let key @ (interface, _) = serve_method(model.resolution, id, index);
                    let error = |message| source_error(model.resolution, owner, *method_span, message);
                    if !implemented.contains_key(&interface) {
                        return Err(error(format!("actor `{}` must implement `{name}` to `serve {name}::{method}`", actor.name)));
                    }
                    if entry.kind == EntryKind::Delegate {
                        return Err(error(format!(
                            "a delegate cannot `serve {name}::{method}` because serving requires the slot-zero leader"
                        )));
                    }
                    let spec = &model.types.dispatch_methods[&key];
                    if binders.len() != spec.params.len() {
                        return Err(error(format!(
                            "serve `{name}::{method}` expects {} binders, got {}",
                            spec.params.len(),
                            binders.len()
                        )));
                    }
                    plan.serves.insert(id, key);
                    served.insert(key);
                }
            }
            for (key, method) in &model.types.dispatch_methods {
                if let Some(name) = implemented.get(&key.0)
                    && !served.contains(key)
                {
                    return Err(ArgentError::at(
                        model.resolution.declaration_path(owner),
                        format!("actor `{}` implements `{name}` but has no serve for `{name}::{}`", actor.name, method.schema.method),
                    ));
                }
            }
        }
        for (owner, _) in model.app_actors.iter_with_ids() {
            let actor = model.actor_by_decl(owner)?;
            let mut visitor = CallPlanner::new(model, owner, constants, &plan.serves);
            for (index, _) in actor.entries.iter().enumerate() {
                let entry = EntryId { actor: owner, index };
                visitor.entry = entry;
                visitor.serving_entry = plan.serves.contains_key(&entry);
                for stmt in model.resolution.entry_body(entry)? {
                    if let AuthoredEntryStatement::Serve { answer, .. } = stmt {
                        let spec = &model.types.dispatch_methods[&plan.serves[&entry]];
                        visitor.check_dispatch_value(answer, &SourceValueType::declared(&spec.result), "serve result");
                    }
                    stmt.visit_with(&mut visitor);
                }
            }
            if let Some(error) = visitor.error {
                return Err(error);
            }
            plan.calls.extend(visitor.calls);
            plan.fixed_inputs.extend(visitor.fixed_inputs);
        }
        Ok(plan)
    }
}

fn serve_method(program: &ResolvedModules<'_>, entry: EntryId, statement: usize) -> MethodKey {
    let cursor = SourceNodeCursor::new(entry.actor, RootSlot::Entry(entry.index))
        .child(ChildEdge::Body)
        .child(ChildEdge::Statement(statement))
        .child(ChildEdge::CallTarget);
    let target = program.nodes().find(&cursor.address).expect("indexed serve method");
    let Binding::InterfaceMethod { interface, index } = program.bindings(entry.actor).sites[&target] else {
        unreachable!("bound serve method")
    };
    (interface, index)
}

fn fixed_script_error(actor: &str) -> String {
    format!("`bind_input` requires a fixed actor with a complete script; `{actor}` has no fixed script")
}

impl AppCompilationContext<'_> {
    /// Coordination and optional delegates already enforce slot zero.
    /// A fixed, outputless validator can serve at any input position.
    pub(crate) fn needs_dispatch_leader_guard(&self, entry: EntryId) -> Result<bool> {
        let plan = self.input_plan_by_id(entry)?;
        Ok(plan.current_group_policy() == super::CurrentInputGroupPolicy::Batchable
            && !plan.requires_optional_delegate_guard()
            && (!self.has_empty_physical_layout(entry.actor)?
                || self.entry_model_by_id(entry)?.groups().any(|group| !group.outputs().is_empty())))
    }

    pub(crate) fn dispatch_call(&self, owner: DeclId, span: Span<'_>) -> Option<(MethodKey, &MethodPlan)> {
        let (key, _) = self.dispatch.call(owner, span)?;
        Some((key, &self.types.dispatch_methods[&key]))
    }
}

impl TypeTable {
    pub(super) fn build_dispatch_methods(&mut self, program: &ResolvedModules<'_>, declarations: BTreeSet<DeclId>) -> Result<()> {
        for id in declarations.into_iter().filter(|id| id.kind() == SymbolKind::Interface) {
            let ResolvedDeclaration::Interface(interface) = program.declaration(id) else { unreachable!() };
            for (index, method) in interface.methods.iter().enumerate() {
                let params =
                    method.params.iter().map(|param| Self::resolve_type(program, id, &param.ty)).collect::<Result<Vec<_>>>()?;
                let result = Self::resolve_type(program, id, method.return_ty.as_ref().expect("interface result type"))?;
                let field = |ty: &ResolvedType, edge| {
                    let cursor = SourceNodeCursor::new(id, RootSlot::InterfaceMethod(index)).child(edge);
                    let site = program.nodes().find(&cursor.address).expect("indexed interface type");
                    let origin = program.nodes().node(site).origin;
                    schema_type(program, self, ty, origin, None, &mut BTreeSet::new())
                };
                let schema = DispatchMethod {
                    version: DISPATCH_CODEC_VERSION,
                    interface: interface.name.clone(),
                    method: method.name.clone(),
                    params: params
                        .iter()
                        .enumerate()
                        .map(|(index, ty)| field(ty, ChildEdge::ParamType(index)))
                        .collect::<Result<_>>()?,
                    result: field(&result, ChildEdge::ReturnType)?,
                };
                let layout = schema.layout().map_err(|error| {
                    let cursor = SourceNodeCursor::new(id, RootSlot::InterfaceMethod(index)).child(ChildEdge::Name);
                    let site = program.nodes().find(&cursor.address).expect("indexed interface method");
                    program.error_at_origin(
                        program.nodes().node(site).origin,
                        format!("interface method `{}::{}`: {error}", interface.name, method.name),
                    )
                })?;
                self.dispatch_methods.insert((id, index), MethodPlan { schema, layout, params, result });
            }
        }
        Ok(())
    }
}

fn schema_type(
    program: &ResolvedModules<'_>,
    types: &TypeTable,
    ty: &ResolvedType,
    origin: Origin,
    field_name: Option<(&str, &str)>,
    visiting: &mut BTreeSet<DeclId>,
) -> Result<DispatchType> {
    let error = |message: String| {
        let message = match field_name {
            Some((state, field)) => format!("state `{state}` field `{field}`: {message}"),
            None => message,
        };
        program.error_at_origin(origin, message)
    };
    match (&ty.base, ty.array) {
        (ResolvedTypeBase::Builtin(name), None) if name == "bool" => Ok(DispatchType::Bool),
        (ResolvedTypeBase::Builtin(name), None) if name == "int" => Ok(DispatchType::Int),
        (ResolvedTypeBase::Builtin(name), None) if name == "byte" => Ok(DispatchType::Byte),
        (base, None) if base.is_p2sh() => Ok(DispatchType::Bytes { len: 32 }),
        (ResolvedTypeBase::Builtin(name), Some(ArrayDim::Fixed(len))) if name == "byte" && len > 0 => Ok(DispatchType::Bytes { len }),
        (ResolvedTypeBase::State(id), None) => {
            let ResolvedDeclaration::State(state) = program.declaration(*id) else { unreachable!() };
            if state.expansion.is_some() || state.fields.is_empty() || !visiting.insert(*id) {
                return Err(error(format!("state `{}` has no fixed dispatch layout", state.name)));
            }
            let mut fields = Vec::new();
            for (index, field) in state.fields.iter().enumerate() {
                let slot = if field.virtual_slot { RootSlot::FieldName(index) } else { RootSlot::FieldType(index) };
                let cursor = SourceNodeCursor::new(*id, slot);
                let site = program.nodes().find(&cursor.address).expect("indexed state field");
                let field_origin = program.nodes().node(site).origin;
                if field.virtual_slot {
                    return Err(program.error_at_origin(
                        field_origin,
                        format!("virtual field `{}.{}` has no fixed dispatch layout", state.name, field.name),
                    ));
                }
                let ty = schema_type(
                    program,
                    types,
                    &types.state_fields[&(*id, index)],
                    field_origin,
                    Some((&state.name, &field.name)),
                    visiting,
                )?;

                fields.push(DispatchField { name: field.name.clone(), ty });
            }
            visiting.remove(id);
            Ok(DispatchType::Struct { fields })
        }
        _ => Err(error("dispatch fields require bool, int, byte, nonempty fixed bytes, or a fixed-layout state".into())),
    }
}

type CallSite = (DeclId, usize, usize);
type CallSites = BTreeMap<CallSite, (MethodKey, DispatchTarget)>;

struct CallPlanner<'a, 'src> {
    source: SourceValueResolver<'a, 'src>,
    model: &'a AppCompilationContext<'src>,
    owner: DeclId,
    entry: EntryId,
    serves: &'a BTreeMap<EntryId, MethodKey>,
    calls: CallSites,
    fixed_inputs: BTreeMap<CallSite, StaticActorId>,
    fixed_locals: BTreeMap<LocalId, DeclId>,
    serving_entry: bool,
    error: Option<ArgentError>,
}

impl<'a, 'src> CallPlanner<'a, 'src> {
    fn new(
        model: &'a AppCompilationContext<'src>,
        owner: DeclId,
        constants: &super::ConstResolver,
        serves: &'a BTreeMap<EntryId, MethodKey>,
    ) -> Self {
        Self {
            source: SourceValueResolver::new(model.resolution, &model.types, owner, constants),
            model,
            owner,
            entry: EntryId { actor: owner, index: 0 },
            serves,
            calls: BTreeMap::new(),
            fixed_inputs: BTreeMap::new(),
            fixed_locals: BTreeMap::new(),
            serving_entry: false,
            error: None,
        }
    }

    fn reject(&mut self, span: Span<'_>, message: String) {
        self.error.get_or_insert_with(|| source_error(self.model.resolution, self.owner, span, message));
    }

    fn check_value(&mut self, expr: &Expr<'_>, expected: &SourceValueType, context: &str) {
        let Some(actual) = self.source.expression(expr) else {
            if expected.base.is_p2sh() {
                self.reject(expr.span, format!("{context} expects `{}`", self.source.display(expected)));
            }
            return;
        };
        if let ExprKind::String(text) = &expr.kind
            && matches!(&expected.base, ResolvedTypeBase::Builtin(name) if name == "byte")
            && expected.dimensions == [silverscript_lang::ast::ArrayDim::Fixed(text.len())]
        {
            return;
        }
        if actual.base != expected.base || actual.has_proven_shape_mismatch(expected) {
            self.reject(
                expr.span,
                format!("{context} expects `{}`, got `{}`", self.source.display(expected), self.source.display(&actual)),
            );
        }
    }

    fn check_dispatch_value(&mut self, expr: &Expr<'_>, expected: &SourceValueType, context: &str) {
        self.require_named_literals(expr, context);
        self.check_value(expr, expected, context);
    }

    fn check_bind_input_argument(&mut self, expr: &Expr<'_>, expected: &str, context: &str) {
        let Some(actual) = self.source.expression(expr) else {
            self.reject(expr.span, format!("bind_input {context} requires an expression of type `{expected}`"));
            return;
        };
        if !matches!(&actual.base, ResolvedTypeBase::Builtin(name) if name == expected) || !actual.dimensions.is_empty() {
            self.reject(expr.span, format!("bind_input {context} must be `{expected}`, got `{}`", self.source.display(&actual)));
        }
    }

    fn require_named_literals(&mut self, expr: &Expr<'_>, context: &str) {
        match &expr.kind {
            ExprKind::StructLiteral { name, .. } if name.is_empty() => {
                self.reject(expr.span, format!("{context} requires an explicitly named struct literal (`Type {{ ... }}`)"));
            }
            ExprKind::StructLiteral { fields, .. } => {
                for field in fields {
                    self.require_named_literals(&field.expr, context);
                }
            }
            _ => {}
        }
    }

    fn check_result_binding(&mut self, expr: &Expr<'_>, expected: Option<SourceValueType>) {
        if let Some(expected) = expected
            && let ExprKind::Call { name_span, .. } = &expr.kind
            && self.method_key(*name_span).is_some()
        {
            self.check_value(expr, &expected, "dispatch result binding");
        }
    }
}

impl CallPlanner<'_, '_> {
    fn method_key(&self, span: Span<'_>) -> Option<MethodKey> {
        match self.source.binding(span)? {
            Binding::InterfaceMethod { interface, index } => Some((*interface, *index)),
            _ => None,
        }
    }

    fn bind_input(&mut self, name_span: Span<'_>, expected: &Expr<'_>) {
        let Some(Binding::StaticP2shActor(actor)) = self.source.binding(expected.span) else {
            self.check_bind_input_argument(expected, word::P2SH, "expected hash");
            return;
        };
        let (id, target) = match *actor {
            ResolvedName::Declaration(id) if self.model.app_actors.name(id).is_some() => (id, StaticActorId::InApp(id)),
            ResolvedName::AppMember(member) => {
                let linked = LinkedActorId::from_member(member, self.model.resolution);
                if self.model.linked_actors.get(&linked).is_none_or(|actor| actor.fixed_spk.is_none()) {
                    self.reject(expected.span, fixed_script_error(expected.span.as_str()));
                    return;
                }
                (member.actor, StaticActorId::Linked(linked))
            }
            _ => {
                self.reject(expected.span, fixed_script_error(expected.span.as_str()));
                return;
            }
        };
        let Some(Binding::Local(local)) = self.source.binding(name_span) else { unreachable!("bound p2sh_input declaration") };
        self.fixed_locals.insert(*local, id);
        let span = expected.span;
        self.fixed_inputs.insert((self.owner, span.start(), span.end()), target);
    }

    fn check_static_method(&mut self, actor: DeclId, key: MethodKey, name: &str, span: Span<'_>) {
        let program = self.model.resolution;
        let ResolvedDeclaration::Actor(declaration) = program.declaration(actor) else { unreachable!("bound static actor") };
        let implements = declaration
            .implements
            .iter()
            .any(|interface| program.bindings(actor).names.get(interface) == Some(&ResolvedName::Declaration(key.0)));
        let serves = declaration.entries.iter().enumerate().any(|(index, _)| {
            let entry = EntryId { actor, index };
            if self.model.app_actors.name(actor).is_some() {
                self.serves.get(&entry) == Some(&key)
            } else {
                program.entry_body(entry).is_ok_and(|body| {
                    body.iter().enumerate().any(|(index, stmt)| {
                        matches!(stmt, AuthoredEntryStatement::Serve { .. }) && serve_method(program, entry, index) == key
                    })
                })
            }
        });
        if !implements || !serves {
            self.reject(
                span,
                format!("actor `{}` must implement the interface and serve `{name}` to dispatch to it", declaration.name),
            );
        }
    }

    fn target(&mut self, expr: &Expr<'_>, key: MethodKey, name: &str) -> DispatchTarget {
        let bindings = self.model.resolution.bindings(self.owner);
        if matches!(&expr.kind, ExprKind::Identifier(_))
            && let Some(Binding::Local(local)) = self.source.binding(expr.span)
            && bindings.p2sh_inputs.contains(local)
        {
            if let Some(actor) = self.fixed_locals.get(local).copied() {
                self.check_static_method(actor, key, name, expr.span);
            }
            return DispatchTarget::P2shInput;
        }
        let (reference, indexed) = match &expr.kind {
            ExprKind::ArrayIndex { source, .. } => (source.as_ref(), true),
            _ => (expr, false),
        };
        if matches!(&reference.kind, ExprKind::Identifier(_))
            && let Some(Binding::Local(local)) = self.source.binding(reference.span)
            && let Some((&(_, consume), _)) =
                bindings.entry_consumes.iter().find(|((entry, _), id)| *entry == self.entry.index && *id == local)
        {
            let entry = self.model.entry_model_by_id(self.entry).expect("dispatch entry has a model");
            let interaction = &entry.current().inputs()[consume];
            if indexed != interaction.location().is_range() {
                let message = if indexed {
                    "a singleton consumed dispatch target cannot be indexed"
                } else {
                    "a ranged consumed dispatch target requires an element index"
                };
                self.reject(expr.span, message.into());
            } else if let Some(StaticActorId::InApp(actor)) = interaction.target().single_static_actor() {
                self.check_static_method(*actor, key, name, expr.span);
            } else {
                self.reject(expr.span, "a consumed dispatch target requires a statically declared actor".into());
            }
            return DispatchTarget::P2shInput;
        }
        if self.source.expression(expr).is_some_and(|actual| actual.base.is_p2sh()) {
            self.reject(expr.span, "dispatch on a `p2sh` value requires a `p2sh_input` binding from `bind_input`".into());
        } else {
            let covenant_id = ResolvedType { base: ResolvedTypeBase::Builtin(word::COVENANT_ID.to_string()), array: None };
            self.check_dispatch_value(expr, &SourceValueType::declared(&covenant_id), "dispatch covenant ID argument");
        }
        DispatchTarget::CovenantId
    }

    fn call(&mut self, name: &str, args: &[Expr<'_>], name_span: Span<'_>) {
        let Some(key) = self.method_key(name_span) else { return };
        let method = &self.model.types.dispatch_methods[&key];
        let expected = method.params.len() + 1;
        if args.len() != expected {
            self.reject(
                name_span,
                format!("method `{name}` expects {expected} arguments including a covenant ID or input target, got {}", args.len()),
            );
            return;
        }
        let (target, arguments) = args.split_first().expect("dispatch call has a target argument");
        let target = self.target(target, key, name);
        for (index, (argument, param)) in arguments.iter().zip(&method.params).enumerate() {
            self.check_dispatch_value(argument, &SourceValueType::declared(param), &format!("dispatch argument {}", index + 2));
        }
        self.calls.insert((self.owner, name_span.start(), name_span.end()), (key, target));
    }
}

impl<'ast> AstVisitorMut<'ast> for CallPlanner<'_, '_> {
    fn visit_expr(&mut self, expr: &mut Expr<'ast>) {
        walk_expr_mut(self, expr);
        if let ExprKind::Call { name, args, name_span } = &expr.kind {
            self.call(name, args, *name_span);
        }
    }

    fn visit_statement(&mut self, statement: &mut Statement<'ast>) {
        walk_statement_mut(self, statement);
        match statement {
            Statement::Return { span, .. } if self.serving_entry => {
                self.reject(*span, "return is forbidden in an entry that must serve unconditionally".into());
            }
            Statement::FunctionCall { name_span, .. } if self.method_key(*name_span).is_some() => {
                self.reject(*name_span, "dispatch result cannot be discarded; use the result or bind it to a local".into());
            }
            Statement::FunctionCallAssign { name_span, .. } | Statement::StateFunctionCallAssign { name_span, .. }
                if self.method_key(*name_span).is_some() =>
            {
                self.reject(*name_span, "bind the dispatch result to a local before destructuring".into());
            }
            Statement::VariableDefinition { type_ref, type_span, name_span, expr: Some(expr), .. } => {
                if is_p2sh_input_binding(type_ref) {
                    let ExprKind::Call { args, .. } = &expr.kind else { unreachable!("parsed bind_input call") };
                    let [expected, index] = args.as_slice() else { unreachable!("parsed bind_input arguments") };
                    self.bind_input(*name_span, expected);
                    self.check_bind_input_argument(index, "int", "input index");
                } else {
                    self.check_result_binding(expr, self.source.type_at(*type_span));
                }
            }
            Statement::Assign { name, name_span, expr, .. } => {
                self.check_result_binding(expr, self.source.named_value(*name_span, name));
            }
            _ => {}
        }
    }
}

fn source_error(program: &ResolvedModules<'_>, owner: DeclId, span: Span<'_>, message: String) -> ArgentError {
    program.error_at_origin(Origin::Authored { source: program.nodes().source(owner), start: span.start(), end: span.end() }, message)
}
