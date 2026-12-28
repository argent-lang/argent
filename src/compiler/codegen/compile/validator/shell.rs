//! Read one actor's bound source, planned physical state, and retained Sil.
//! Name allocation, declaration resolution and packed source widths are
//! compiler inputs. The shell gate derives the layout from the selected route
//! cut and its ordered families. It trusts that upstream route selection, and
//! checks the physical layout and shell built from it.

use argent_validator::check::shell::{
    self, Actor, ActorId, Contract, Digest, Dim, Family, Field, FieldId, GeneratedId, Leaf, Lowering, Parameter, PhysicalField,
    SilType, Source, SourceField, SourceFieldId, SourceLayout, SourceRelation, SourceSchemaField, SourceType, StorageField,
    StorageFieldId, StorageMap,
};
use silverscript_lang::ast::{self as sil, ContractAst, ExprKind, TypeBase};

use super::CompiledActors;
use crate::compiler::codegen::sil::{hidden_actor_suffix, route_family_suffix_by_id};
use crate::compiler::model::{
    AppCompilationContext, GeneratedFieldId, PhysicalFieldId, RouteRootLeaf, SourceFieldLowering, SourceStateId,
    SourceStorageRelation, StaticActorId,
};
use crate::compiler::resolve::ResolvedName;
use crate::compiler::syntax::node::{DeclId, RootSlot};
use crate::compiler::syntax::{ArrayDim, TypeRef};
use crate::error::{ArgentError, Result};

mod artifact;
pub(in crate::compiler::codegen) use artifact::check_artifact;

#[cfg(test)]
#[path = "tests/shell.rs"]
mod tests;

struct Reader;

impl<'m, 'i> shell::Reader<AppCompilationContext<'m>, DeclId, ContractAst<'i>, ArgentError> for Reader {
    fn read(&self, model: &AppCompilationContext<'m>, id: DeclId, retained: &ContractAst<'i>) -> Result<shell::Inputs> {
        let source = source(model, id)?;
        let plan = state_layout(model, id)?;
        let layout = model.state_lowering_by_id(id)?.active().physical();
        let physical = physical_fields(model, layout)?;
        Ok(shell::Inputs { source, plan, physical, contract: contract(retained) })
    }
}

pub(super) fn check(model: &AppCompilationContext<'_>, actors: &CompiledActors<'_>) -> Result<()> {
    match shell::program(&Reader, model, actors) {
        Ok(()) => Ok(()),
        Err(shell::ProgramError::MissingActor) => Err(ArgentError::new("translation validation failed: missing selected actor")),
        Err(shell::ProgramError::Lookup(error)) => Err(error),
        Err(shell::ProgramError::Actor(id, error)) => Err(diagnostic(actors.contract(id)?.name.as_str(), error)),
    }
}

fn physical_fields(
    model: &AppCompilationContext<'_>,
    layout: &crate::compiler::model::PhysicalStateLayout,
) -> Result<Vec<PhysicalField>> {
    layout
        .fields()
        .iter()
        .map(|field| {
            Ok(PhysicalField {
                id: field_id(model, field.id())?,
                name: field.sil_name().as_bytes().to_vec(),
                ty: source_type(field.ty()),
                spelling: field.sil_type().as_bytes().to_vec(),
                packed_len: field.packed_len(),
            })
        })
        .collect()
}

fn diagnostic(actor: &str, error: shell::Error) -> ArgentError {
    ArgentError::new(format!("translation validation failed for actor `{actor}` shell: {error:?}"))
}

fn source(model: &AppCompilationContext<'_>, id: DeclId) -> Result<Source> {
    let actor = model.actor_by_decl(id)?;
    let state_id = *model.types.actor_states.get(&id).ok_or_else(|| ArgentError::new("actor has no bound state"))?;
    let source = model.source_state_id_by_decl(state_id)?;
    let state = model.state_by_source(&source)?;
    let (storage, digests) = match &state.expansion {
        Some(expansion) => {
            let base = model.source_state_id_by_decl(model.bound_state_use(state_id, RootSlot::StateBase)?)?;
            let digests = expansion
                .digests
                .iter()
                .enumerate()
                .map(|(index, digest)| {
                    let memory = model.source_state_id_by_decl(model.bound_state_use(state_id, RootSlot::DigestState(index))?)?;
                    Ok(Digest {
                        field: digest.field.as_bytes().to_vec(),
                        state: memory.as_str().as_bytes().to_vec(),
                        authored_type: digest.state.as_bytes().to_vec(),
                    })
                })
                .collect::<Result<Vec<_>>>()?;
            (base, Some(digests))
        }
        None => (source.clone(), None),
    };
    let declaration = model.state_by_source(&storage)?;
    let fields = declaration
        .fields
        .iter()
        .enumerate()
        .map(|(index, field)| {
            Ok(SourceField {
                name: field.name.as_bytes().to_vec(),
                ty: source_type(&field.ty),
                resolved_ty: resolved_field_type(model, &storage, &field.ty),
                virtual_slot: field.virtual_slot,
                packed_len: model.shell_packed_width(&storage, index, field)?,
            })
        })
        .collect::<Result<Vec<_>>>()?;
    let leaves = model
        .route_leaves_by_actor
        .get(&id)
        .ok_or_else(|| ArgentError::new("actor has no route cut"))?
        .iter()
        .map(|leaf| match leaf {
            RouteRootLeaf::Actor(id) => Ok(Leaf::Actor(route_actor(model, *id)?)),
            RouteRootLeaf::Family(id) => Ok(Leaf::Family(id.as_bytes().to_vec())),
        })
        .collect::<Result<Vec<_>>>()?;
    let families = model
        .route_families
        .iter()
        .map(|family| {
            Ok(Family {
                id: family.id.as_bytes().to_vec(),
                stem: route_family_suffix_by_id(&family.id).into_bytes(),
                members: family.actor_ids.iter().map(|id| route_actor(model, *id)).collect::<Result<Vec<_>>>()?,
                table: family
                    .table_actor_ids
                    .iter()
                    .map(|id| Ok(model.actor_by_decl(*id)?.name.as_bytes().to_vec()))
                    .collect::<Result<Vec<_>>>()?,
            })
        })
        .collect::<Result<Vec<_>>>()?;
    Ok(Source {
        app: model.app_name.as_bytes().to_vec(),
        actor: actor.name.as_bytes().to_vec(),
        state: source.as_str().as_bytes().to_vec(),
        storage: storage.as_str().as_bytes().to_vec(),
        fields,
        digests,
        leaves,
        families,
    })
}

fn resolved_field_type(model: &AppCompilationContext<'_>, storage: &SourceStateId, ty: &TypeRef) -> SourceType {
    let mut view = source_type(ty);
    if let Some(owner) = model.state_decl_id_by_source(storage) {
        let bindings = model.resolution.bindings(owner);
        if !ty.is_builtin()
            && let Some(ResolvedName::Declaration(id)) = bindings.names.get(&ty.name)
        {
            view.name = model.types.display_names[id].as_bytes().to_vec();
        }
        if let Some(state) = &ty.actor_state
            && let Some(ResolvedName::Declaration(id)) = bindings.names.get(state)
        {
            view.actor_state = Some(model.types.display_names[id].as_bytes().to_vec());
        }
    }
    view
}

fn route_actor(model: &AppCompilationContext<'_>, id: DeclId) -> Result<Actor> {
    let name = &model.actor_by_decl(id)?.name;
    Ok(Actor { name: name.as_bytes().to_vec(), stem: hidden_actor_suffix(name).into_bytes() })
}

fn actor_id(model: &AppCompilationContext<'_>, id: &StaticActorId, label: &str) -> Result<ActorId> {
    let resolved = match id {
        StaticActorId::InApp(id) => model.actor_by_decl(*id)?.name.as_bytes().to_vec(),
        StaticActorId::Linked(id) => model.static_actor_reference(&StaticActorId::Linked(id.clone()))?.into_bytes(),
    };
    Ok(ActorId { resolved, label: label.as_bytes().to_vec() })
}

fn state_name(model: &AppCompilationContext<'_>, state: &SourceStateId) -> Result<Vec<u8>> {
    // Resolve the nominal ID before reading its canonical label.
    model.state_by_source(state)?;
    if let Some(id) = model.state_decl_id_by_source(state) {
        Ok(model.source_state_id_by_decl(id)?.as_str().as_bytes().to_vec())
    } else {
        Ok(state.as_str().as_bytes().to_vec())
    }
}

fn field_id(model: &AppCompilationContext<'_>, id: &PhysicalFieldId) -> Result<FieldId> {
    Ok(match id {
        PhysicalFieldId::Storage(id) => FieldId::Storage(storage_id(model, id.state(), id.field())?),
        PhysicalFieldId::Generated(id) => FieldId::Generated(generated_id(model, id)?),
    })
}

fn storage_id(model: &AppCompilationContext<'_>, state: &SourceStateId, field: &str) -> Result<StorageFieldId> {
    Ok(StorageFieldId { state: state_name(model, state)?, field: field.as_bytes().to_vec() })
}

fn source_field_id(model: &AppCompilationContext<'_>, field: &crate::compiler::model::SourceFieldId) -> Result<SourceFieldId> {
    Ok(SourceFieldId { state: state_name(model, field.state())?, field: field.field().as_bytes().to_vec() })
}

fn state_layout(model: &AppCompilationContext<'_>, actor: DeclId) -> Result<SourceLayout> {
    let active = model.state_lowering_by_id(actor)?.active();
    let bound_state = model.source_state_id_by_decl(model.types.actor_states[&actor])?;
    let actor = active.shell_actor();
    let source_fields = active
        .source_fields()
        .iter()
        .map(|(id, ty)| Ok(SourceSchemaField { id: source_field_id(model, id)?, ty: source_type(ty) }))
        .collect::<Result<Vec<_>>>()?;
    let storage_fields = active
        .storage_fields()
        .iter()
        .map(|(id, ty, packed_len)| {
            Ok(StorageField { id: storage_id(model, id.state(), id.field())?, ty: source_type(ty), packed_len: *packed_len })
        })
        .collect::<Result<Vec<_>>>()?;
    let relation = active.storage_to_physical();
    let storage_map = relation
        .storage_pairs()
        .iter()
        .map(|field| {
            let storage = field.storage();
            Ok(StorageMap {
                storage: storage_id(model, storage.state(), storage.field())?,
                physical: field_id(model, field.physical())?,
            })
        })
        .collect::<Result<Vec<_>>>()?;
    let generated = if relation.is_identity() {
        None
    } else {
        Some(relation.generated_fields().iter().map(|id| generated_id(model, id)).collect::<Result<Vec<_>>>()?)
    };
    Ok(SourceLayout {
        actor: actor_id(model, actor.identity(), actor.actor())?,
        state: state_name(model, active.shell_state())?,
        storage: state_name(model, active.shell_storage())?,
        storage_binding: state_name(model, model.storage_source_id(&bound_state))?,
        source_fields,
        storage_fields,
        source_relation: source_relation(model, active.source_to_storage())?,
        generated,
        storage_map,
    })
}

fn source_relation(model: &AppCompilationContext<'_>, relation: &SourceStorageRelation) -> Result<SourceRelation> {
    let fields = relation
        .fields()
        .iter()
        .map(|field| {
            let storage = field.storage();
            let storage = storage_id(model, storage.state(), storage.field())?;
            Ok(match field {
                SourceFieldLowering::Identity { source, .. } => {
                    Lowering::Identity { source: source_field_id(model, source)?, storage }
                }
                SourceFieldLowering::Digest { source, expanded_state, .. } => {
                    Lowering::Digest { source: source_field_id(model, source)?, storage, memory: state_name(model, expanded_state)? }
                }
                SourceFieldLowering::Virtual { .. } => Lowering::Virtual(storage),
            })
        })
        .collect::<Result<Vec<_>>>()?;
    Ok(match relation {
        SourceStorageRelation::Identity { .. } => SourceRelation::Identity(fields),
        SourceStorageRelation::Expanded { .. } => SourceRelation::Expanded(fields),
        SourceStorageRelation::Abstract { .. } => SourceRelation::Abstract(fields),
    })
}

fn generated_id(model: &AppCompilationContext<'_>, id: &GeneratedFieldId) -> Result<GeneratedId> {
    Ok(match id {
        GeneratedFieldId::Template(actor) => GeneratedId::Template(actor_id(model, actor.identity(), actor.actor())?),
        GeneratedFieldId::RouteFamilyDigest { app, family } => {
            GeneratedId::Digest { app: app.as_bytes().to_vec(), family: family.as_bytes().to_vec() }
        }
        GeneratedFieldId::RouteFamilyTable { app, family, actors } => GeneratedId::Table {
            app: app.as_bytes().to_vec(),
            family: family.as_bytes().to_vec(),
            actors: actors.iter().map(|actor| actor_id(model, actor.identity(), actor.actor())).collect::<Result<Vec<_>>>()?,
        },
    })
}

fn source_type(ty: &TypeRef) -> SourceType {
    SourceType {
        name: ty.name.as_bytes().to_vec(),
        dim: match ty.array {
            None => Dim::Scalar,
            Some(ArrayDim::Fixed(len)) => Dim::Fixed(len),
            Some(ArrayDim::Dynamic) => Dim::Dynamic,
        },
        actor_state: ty.actor_state.as_ref().map(|name| name.as_bytes().to_vec()),
    }
}

fn contract(contract: &ContractAst<'_>) -> Contract {
    Contract {
        name: contract.name.as_bytes().to_vec(),
        pragma: contract.pragma.as_ref().map(|pragma| (pragma.name.as_bytes().to_vec(), pragma.value.as_bytes().to_vec())),
        params: contract.params.iter().map(|param| parameter(&param.name, &param.type_ref)).collect(),
        fields: contract
            .fields
            .iter()
            .map(|field| Field {
                declaration: parameter(&field.name, &field.type_ref),
                initializer: match &field.expr.kind {
                    ExprKind::Identifier(name) => Some(name.as_bytes().to_vec()),
                    _ => None,
                },
            })
            .collect(),
    }
}

fn parameter(name: &str, type_ref: &sil::TypeRef) -> Parameter {
    Parameter { name: name.as_bytes().to_vec(), ty: sil_type(type_ref) }
}

fn sil_type(ty: &sil::TypeRef) -> Option<SilType> {
    let (base, builtin): (&str, bool) = match &ty.base {
        TypeBase::Int => ("int", true),
        TypeBase::Temporal => ("temporal", true),
        TypeBase::Bool => ("bool", true),
        TypeBase::Byte => ("byte", true),
        TypeBase::String => ("string", true),
        TypeBase::Pubkey => ("pubkey", true),
        TypeBase::Sig => ("sig", true),
        TypeBase::Datasig => ("datasig", true),
        TypeBase::Custom(name) => (name, false),
        TypeBase::Tuple(_) => return None,
    };
    let (inner, outer) = match ty.array_dims.as_slice() {
        [] => (Dim::Scalar, Dim::Scalar),
        [inner] => (sil_dim(inner)?, Dim::Scalar),
        [inner, outer] => (sil_dim(inner)?, sil_dim(outer)?),
        _ => return None,
    };
    Some(SilType { base: base.as_bytes().to_vec(), builtin, inner, outer })
}

fn sil_dim(dim: &sil::ArrayDim) -> Option<Dim> {
    match dim {
        sil::ArrayDim::Fixed(len) => Some(Dim::Fixed(*len)),
        sil::ArrayDim::Dynamic => Some(Dim::Dynamic),
        sil::ArrayDim::Inferred | sil::ArrayDim::Constant(_) => None,
    }
}
