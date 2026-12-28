//! Source identity and type facts indexed by the authored callable and sites.
use argent_artifact::dispatch::DispatchType;
use argent_validator::check::values::dispatch::{Method, Receiver};
use argent_validator::check::values::types::{DeclaredType, Dimension, TypeBase};
use argent_validator::check::values::{Binding, Helpers, Names, Role, Site};
use argent_validator::generated_names::{DISPATCH_READER_PREFIX, RESERVED_GENERATED_PREFIX};
use silverscript_lang::ast::Statement;

use crate::compiler::model::{AppCompilationContext, CallableId, ResolvedType, ResolvedTypeBase, SilStateType};
use crate::compiler::naming::to_snake;
use crate::compiler::resolve::{Binding as SourceBinding, LocalId, ResolvedName};
use crate::compiler::syntax::node::{DeclId, NodeId, ReferenceRole, RootSlot, SymbolKind};
use crate::compiler::syntax::source::Origin;
use crate::compiler::syntax::{ArrayDim, word};
use crate::error::{ArgentError, Result};

#[derive(Clone, Copy)]
pub(crate) struct BodyKey {
    actor: DeclId,
    owner: DeclId,
    root: RootSlot,
}

impl BodyKey {
    pub(crate) fn entry(id: crate::compiler::syntax::node::EntryId) -> Self {
        Self { actor: id.actor, owner: id.actor, root: RootSlot::Entry(id.index) }
    }

    fn helper(self) -> Option<CallableId> {
        let member = match self.root {
            RootSlot::Declaration => None,
            RootSlot::ActorFunction(index) => Some(index),
            _ => return None,
        };
        Some(CallableId { owner: self.owner, member })
    }
}

fn reference_role(role: Role) -> ReferenceRole {
    match role {
        Role::Value => ReferenceRole::Value,
        Role::Call => ReferenceRole::Call,
        Role::Type => ReferenceRole::Type,
        Role::Binder => ReferenceRole::Binding,
        Role::Write => ReferenceRole::AssignmentTarget,
    }
}

fn matches_site(model: &AppCompilationContext<'_>, key: BodyKey, id: NodeId, site: Site) -> bool {
    let node = model.resolution.nodes().node(id);
    node.address.owner == key.owner
        && node.address.root == key.root
        && matches!(node.origin, Origin::Authored { start, end, .. } if start == site.start && end == site.end)
}

fn bound_site<'a>(model: &'a AppCompilationContext<'_>, key: BodyKey, site: Site, role: Role) -> Option<(NodeId, &'a SourceBinding)> {
    let role = reference_role(role);
    model.resolution.bindings(key.owner).sites.iter().find_map(|(id, binding)| {
        let node = model.resolution.nodes().node(*id);
        (node.reference_role == Some(role) && matches_site(model, key, *id, site)).then_some((*id, binding))
    })
}

fn display<'a>(model: &'a AppCompilationContext<'_>, id: DeclId) -> Option<&'a [u8]> {
    Some(model.types.display_names.get(&id)?.as_bytes())
}

fn state_name<'a>(model: &'a AppCompilationContext<'_>, key: BodyKey, id: DeclId) -> Option<&'a [u8]> {
    let source = model.source_state_id_by_decl(id).ok()?;
    let representation = model.state_lowering_by_id(key.actor).ok()?.source_representation(&source)?;
    match representation.sil_type() {
        SilStateType::State => Some(b"State"),
        SilStateType::Source(_) => display(model, id),
        SilStateType::StoragePhysical(_) | SilStateType::TargetPhysical(_) => None,
    }
}

impl Names for AppCompilationContext<'_> {
    type Key = BodyKey;

    fn method(&self, key: BodyKey, site: Site) -> Option<Method> {
        let (_, SourceBinding::InterfaceMethod { interface, index }) = bound_site(self, key, site, Role::Call)? else { return None };
        let schema = &self.types.dispatch_methods.get(&(*interface, *index))?.schema;
        let name = format!("{DISPATCH_READER_PREFIX}{}_{}_{}", interface.module.index(), interface.index, index);
        let widths = schema.params.iter().map(|ty| if let DispatchType::Bytes { len } = ty { Some(*len) } else { None }).collect();
        Some(Method { input: format!("{name}_p2sh").into_bytes(), covenant: name.into_bytes(), widths })
    }

    fn receiver(&self, key: BodyKey, site: Site) -> Receiver {
        let Some((_, SourceBinding::Local(id))) = bound_site(self, key, site, Role::Value) else { return Receiver::Covenant };
        let bindings = self.resolution.bindings(key.owner);
        if bindings.p2sh_inputs.contains(id) {
            Receiver::BoundInput
        } else if bindings.entry_consumes.values().any(|handle| handle == id) {
            Receiver::Consumed
        } else {
            Receiver::Covenant
        }
    }

    fn binding(&self, key: BodyKey, site: Site, role: Role) -> Binding<'_> {
        let Some((id, binding)) = bound_site(self, key, site, role) else { return Binding::Invalid };
        match binding {
            SourceBinding::Local(local) if matches!(key.root, RootSlot::Entry(_)) => {
                self.local_name(key, local.index).map_or(Binding::Invalid, Binding::Entry)
            }
            SourceBinding::Local(local) => Binding::Local(local.index),
            SourceBinding::Source(ResolvedName::Declaration(decl)) => display(self, *decl).map_or(Binding::Invalid, Binding::Named),
            SourceBinding::Source(ResolvedName::AppMember(member)) => {
                if let Some(link) = self.linked_actor_values.expressions.get(&id) {
                    let encoded = format!("{}::{}", link.app, link.actor);
                    let stem = encoded.replace(|ch: char| !ch.is_ascii_alphanumeric() && ch != '_', "_");
                    Binding::Linked(format!("{RESERVED_GENERATED_PREFIX}{}_template_const", to_snake(&stem)).into_bytes())
                } else {
                    self.types.app_member_display_names.get(member).map_or(Binding::Invalid, |name| Binding::Named(name.as_bytes()))
                }
            }
            SourceBinding::EnumVariant { enumeration, actor } => self
                .types
                .enum_variants
                .get(enumeration)
                .and_then(|variants| variants.iter().position(|candidate| candidate == actor))
                .and_then(|index| i64::try_from(index).ok())
                .map_or(Binding::Invalid, Binding::EnumVariant),
            SourceBinding::ActorHelper(index) => self
                .actor_by_decl(key.owner)
                .ok()
                .and_then(|actor| actor.functions.get(*index))
                .map_or(Binding::Invalid, |function| Binding::Named(function.name.as_bytes())),
            SourceBinding::Builtin | SourceBinding::ActorField | SourceBinding::RuntimeRoot => Binding::Builtin,
            _ => Binding::Invalid,
        }
    }

    fn local_name(&self, key: BodyKey, id: usize) -> Option<&[u8]> {
        let local = LocalId { owner: key.owner, callable: key.root, index: id };
        Some(self.resolution.bindings(local.owner).local_names.get(&local)?.as_bytes())
    }

    fn co_spent(&self, key: BodyKey, site: Site) -> bool {
        let Some((id, _)) = bound_site(self, key, site, Role::Call) else { return false };
        self.types.co_spent_sites.contains(&id)
    }

    fn actor_field(&self, key: BodyKey, site: Site) -> bool {
        self.types.actor_field_uses.keys().any(|id| matches_site(self, key, *id, site))
    }

    fn cast_name(&self, key: BodyKey, site: Site) -> Option<Vec<u8>> {
        let (id, _) = bound_site(self, key, site, Role::Type)?;
        let node = self.resolution.nodes().node(id);
        if node.address.children.last() != Some(&crate::compiler::syntax::node::ChildEdge::CallTarget) {
            return None;
        }
        let mut ty = self.resolution.type_use(id)?.ty.clone();
        let bindings = self.resolution.bindings(key.owner);
        for (index, dim) in ty.array_dims.iter_mut().enumerate() {
            if let Some(constant) = bindings.dimension_constants.get(&(id, index)) {
                *dim = silverscript_lang::ast::ArrayDim::Constant(self.types.display_names.get(constant)?.clone());
            }
        }
        Some(format!("__as_cast_{}", ty.type_name()).into_bytes())
    }

    fn p2sh_cast(&self, key: BodyKey, site: Site) -> bool {
        self.types.p2sh_casts.contains(&(key.owner, site.start))
    }

    fn dimension(&self, key: BodyKey, site: Site, index: usize) -> Option<&[u8]> {
        let bindings = self.resolution.bindings(key.owner);
        let id = bindings
            .dimension_constants
            .iter()
            .find_map(|((id, i), constant)| (*i == index && matches_site(self, key, *id, site)).then_some(*constant))?;
        display(self, id)
    }

    fn enum_domain(&self, key: BodyKey, site: Site) -> bool {
        matches!(bound_site(self, key, site, Role::Value), Some((_, SourceBinding::Source(ResolvedName::Declaration(id)))) if id.kind() == SymbolKind::ActorEnum)
    }

    fn enum_type(&self, key: BodyKey, site: Site) -> bool {
        matches!(bound_site(self, key, site, Role::Type), Some((_, SourceBinding::Source(ResolvedName::Declaration(id)))) if id.kind() == SymbolKind::ActorEnum)
    }

    fn state_type(&self, key: BodyKey, site: Site) -> Option<&[u8]> {
        let (_, SourceBinding::Source(ResolvedName::Declaration(id))) = bound_site(self, key, site, Role::Type)? else {
            return None;
        };
        state_name(self, key, *id).or_else(|| display(self, *id))
    }
}

fn declared<'a>(model: &'a AppCompilationContext<'_>, key: BodyKey, ty: &'a ResolvedType) -> Option<DeclaredType<'a>> {
    let base = match &ty.base {
        ResolvedTypeBase::Builtin(name) => match name.as_str() {
            word::COVENANT_ID | word::P2SH | word::ACTOR_TYPE => TypeBase::NominalBytes,
            "State" | "bytes" => TypeBase::Custom(name.as_bytes()),
            _ => TypeBase::Builtin(name.as_bytes()),
        },
        ResolvedTypeBase::ActorHandle(_) => TypeBase::NominalBytes,
        ResolvedTypeBase::ActorEnum(_) => TypeBase::Enum,
        ResolvedTypeBase::State(id) => TypeBase::Custom(state_name(model, key, *id)?),
        ResolvedTypeBase::Actor(id) => TypeBase::Custom(display(model, *id)?),
    };
    let dimension = ty.array.map(|dimension| match dimension {
        ArrayDim::Dynamic => Dimension::Dynamic,
        ArrayDim::Fixed(n) => Dimension::Fixed(n),
    });
    Some(DeclaredType { base, dimension })
}

impl<'i> Helpers<Statement<'i>> for AppCompilationContext<'i> {
    fn helper(&self, actor: DeclId, index: usize) -> Result<BodyKey> {
        let callable = if let Some((owner, _)) = self.functions.get(index) {
            CallableId { owner: *owner, member: None }
        } else {
            let member = index - self.functions.len();
            self.actor_by_decl(actor)?.functions.get(member).ok_or_else(|| ArgentError::new("missing actor helper"))?;
            CallableId { owner: actor, member: Some(member) }
        };
        Ok(BodyKey { actor, owner: callable.owner, root: callable.member.map_or(RootSlot::Declaration, RootSlot::ActorFunction) })
    }

    fn parameter(&self, key: BodyKey, index: usize) -> Option<usize> {
        Some(self.resolution.bindings(key.owner).parameter_ids.get(&(key.root, index))?.index)
    }

    fn parameter_type(&self, key: BodyKey, index: usize) -> Option<DeclaredType<'_>> {
        declared(self, key, self.types.callables.get(&key.helper()?)?.params.get(index)?)
    }

    fn result_type(&self, key: BodyKey) -> Option<DeclaredType<'_>> {
        declared(self, key, self.types.callables.get(&key.helper()?)?.result.as_ref()?)
    }
}
