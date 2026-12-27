//! Source-site observations. The checker traverses the expression tree and
//! decides how the bindings affect the retained Sil node.

use std::collections::BTreeMap;

use argent_validator::check::constants::{Cast, Dim, Reference, Resolution, StateType};
use silverscript_lang::ast::{ArrayDim, Expr, ExprKind, TypeRef};
use silverscript_lang::span::Span;

use crate::compiler::codegen::sil::{ImportedTemplateSpec, hidden_imported_template_const_name};
use crate::compiler::model::{
    AppCompilationContext, ContractStateLowering, FixedArrayLength, PlannedStateValue, SilStateType, SourceStateId, StateValueShape,
};
use crate::compiler::resolve::{Binding, ResolvedName};
use crate::compiler::syntax::node::{DeclId, NodeId, ReferenceRole, SymbolKind};
use crate::compiler::syntax::source::Origin;
use crate::error::{ArgentError, Result};

pub(super) struct Bindings<'m, 'src> {
    pub(super) model: &'m AppCompilationContext<'src>,
    scopes: BTreeMap<DeclId, Sites>,
}

#[derive(Default)]
struct Sites {
    names: BTreeMap<(usize, usize), NodeId>,
    state_types: BTreeMap<usize, DeclId>,
    dimensions: BTreeMap<usize, TypeRef>,
}

pub(super) struct ActorBindings<'a, 'm, 'src> {
    bindings: &'a Bindings<'m, 'src>,
    state: &'a ContractStateLowering,
}

impl<'m, 'src> Bindings<'m, 'src> {
    pub(super) fn new(model: &'m AppCompilationContext<'src>) -> Self {
        let scopes = model.consts.iter().map(|&(owner, _)| (owner, Sites::new(model, owner))).collect();
        Self { model, scopes }
    }

    pub(super) fn for_actor(&self, actor: DeclId) -> Result<ActorBindings<'_, 'm, 'src>> {
        Ok(ActorBindings { bindings: self, state: self.model.state_lowering_by_id(actor)? })
    }
}

impl Sites {
    fn new(model: &AppCompilationContext<'_>, owner: DeclId) -> Self {
        let mut sites = Self::default();
        let bindings = model.resolution.bindings(owner);
        for (&id, binding) in &bindings.sites {
            let node = model.resolution.nodes().node(id);
            let Origin::Authored { start, end, .. } = node.origin else { continue };
            sites.names.insert((start, end), id);
            if node.reference_role == Some(ReferenceRole::Type)
                && let Binding::Source(ResolvedName::Declaration(target)) = binding
                && target.kind() == SymbolKind::State
            {
                sites.state_types.insert(start, *target);
            }
        }
        for (&(site, index), constant) in &bindings.dimension_constants {
            let Origin::Authored { start, .. } = model.resolution.nodes().node(site).origin else { continue };
            let ty = sites
                .dimensions
                .entry(start)
                .or_insert_with(|| model.resolution.type_use(site).expect("bound dimension has a parsed type").ty.clone());
            ty.array_dims[index] = ArrayDim::Constant(model.types.display_names[constant].clone());
        }
        sites
    }
}

impl ActorBindings<'_, '_, '_> {
    fn at(&self, owner: DeclId, span: Span<'_>) -> Reference {
        let model = self.bindings.model;
        let Some(site) = self.bindings.scopes[&owner].names.get(&(span.start(), span.end())) else {
            return Reference::Unbound;
        };
        match &model.resolution.bindings(owner).sites[site] {
            Binding::Builtin => Reference::Builtin,
            Binding::Source(ResolvedName::Declaration(id)) => {
                let name = model.types.display_names[id].as_bytes().to_vec();
                if id.kind() == SymbolKind::ActorEnum { Reference::EnumType(name) } else { Reference::Name(name) }
            }
            Binding::Source(ResolvedName::AppMember(member)) => {
                let name = if let Some(linked) = model.linked_actor_values.expressions.get(site) {
                    hidden_imported_template_const_name(&ImportedTemplateSpec::from_linked(&model.linked_actors[linked])).into_bytes()
                } else {
                    model.types.app_member_display_names[member].as_bytes().to_vec()
                };
                Reference::Name(name)
            }
            Binding::EnumVariant { enumeration, actor } => {
                let ordinal = model.types.enum_variants[enumeration]
                    .iter()
                    .position(|candidate| candidate == actor)
                    .expect("bound enum variant has a position");
                Reference::EnumVariant(i64::try_from(ordinal).expect("actor enum variant fits in an integer literal"))
            }
            _ => Reference::Unbound,
        }
    }
}

impl Resolution<Expr<'_>, DeclId> for ActorBindings<'_, '_, '_> {
    fn reference(&self, owner: DeclId, expr: &Expr<'_>) -> Reference {
        let span = match &expr.kind {
            ExprKind::Identifier(_) => expr.span,
            ExprKind::Call { name_span, .. } | ExprKind::New { name_span, .. } => *name_span,
            ExprKind::FieldAccess { field_span, .. } => *field_span,
            _ => return Reference::Unbound,
        };
        self.at(owner, span)
    }

    fn field_label(&self, owner: DeclId, expr: &Expr<'_>, index: usize) -> Option<Vec<u8>> {
        let ExprKind::StructLiteral { fields, .. } = &expr.kind else { return None };
        match self.at(owner, fields.get(index)?.name_span) {
            Reference::Name(name) | Reference::EnumType(name) => Some(name),
            _ => None,
        }
    }

    fn state_type(&self, owner: DeclId, expr: &Expr<'_>) -> Option<Vec<u8>> {
        let span = match &expr.kind {
            ExprKind::StructLiteral { name_span, .. } | ExprKind::New { name_span, .. } => *name_span,
            ExprKind::Array { type_span, .. } => *type_span,
            _ => return None,
        };
        let id = self.bindings.scopes[&owner].state_types.get(&span.start())?;
        let source = self.bindings.model.source_state_id_by_decl(*id).expect("bound state identity");
        Some(state_name(self.state, &source).expect("bound state representation").as_bytes().to_vec())
    }

    fn array_builtin(&self, owner: DeclId, expr: &Expr<'_>) -> bool {
        let ExprKind::Array { type_span, .. } = &expr.kind else { return false };
        matches!(self.at(owner, *type_span), Reference::Builtin)
    }

    fn dimension(&self, owner: DeclId, expr: &Expr<'_>, index: usize) -> Option<Vec<u8>> {
        let ExprKind::Array { type_span, .. } = &expr.kind else { return None };
        match self.bindings.scopes[&owner].dimensions.get(&type_span.start())?.array_dims.get(index)? {
            ArrayDim::Constant(name) => Some(name.as_bytes().to_vec()),
            _ => None,
        }
    }

    fn cast(&self, owner: DeclId, expr: &Expr<'_>) -> Cast {
        let ExprKind::Call { name_span, .. } = &expr.kind else { return Cast::Unchanged };
        let start = name_span.start();
        if self.bindings.model.types.p2sh_casts.contains(&(owner, start)) {
            Cast::P2sh
        } else if let Some(ty) = self.bindings.scopes[&owner].dimensions.get(&start) {
            Cast::BoundType(ty.type_name().into_bytes())
        } else {
            Cast::Unchanged
        }
    }
}

pub(super) fn state_type(model: &AppCompilationContext<'_>, actor: DeclId, value: &PlannedStateValue) -> Result<StateType> {
    let name = state_name(model.state_lowering_by_id(actor)?, value.source())
        .ok_or_else(|| ArgentError::new(format!("constant state `{}` has no authored Sil representation", value.source().as_str())))?;
    let dim = match value.shape() {
        StateValueShape::Scalar => None,
        StateValueShape::FixedArray(FixedArrayLength::Known(len)) => Some(Dim::Fixed(len)),
        StateValueShape::FixedArray(FixedArrayLength::Unresolved) => Some(Dim::Inferred),
        StateValueShape::DynamicArray => Some(Dim::Dynamic),
    };
    Ok(StateType { name: name.as_bytes().to_vec(), dim })
}

fn state_name<'a>(layout: &'a ContractStateLowering, source: &'a SourceStateId) -> Option<&'a str> {
    match layout.source_representation(source)?.sil_type() {
        SilStateType::State => Some("State"),
        SilStateType::Source(planned) if planned == source => Some(planned.as_str()),
        _ => None,
    }
}
