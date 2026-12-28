//! Read retained Sil declarations, resolved source states, and final artifact rows.

use std::collections::BTreeMap;

use argent_validator::check::structs::{
    self, ArgentField, ArgentRow, Base, Contract, Dim, Error, PhysicalBinding, SilField, SilRow, SourceField, SourceRow, SourceType,
    WireField, WireRow, WireType,
};
use silverscript_lang::ast as sil;

use super::CompiledActors;
use crate::artifact::{Artifact, SourceArrayArtifact, TypeArtifact};
use crate::compiler::codegen::sil::render_sil_state_type;
use crate::compiler::model::{
    AppCompilationContext, PhysicalFieldId, PhysicalTargetId, ResolvedTypeBase, SilStateType, SourceStateId, TargetPhysicalPlan,
};
use crate::compiler::syntax::node::{DeclId, RootSlot};
use crate::compiler::syntax::{ArrayDim, FieldDecl};
use crate::error::{ArgentError, Result};

#[cfg(test)]
mod tests;

impl CompiledActors<'_> {
    pub(in crate::compiler::codegen) fn check_artifact_structs(
        &self,
        model: &AppCompilationContext<'_>,
        artifact: &Artifact,
    ) -> Result<()> {
        let mut index = Index { sources: model.state_sources().enumerate().map(|(i, id)| (id, i)).collect(), fields: BTreeMap::new() };
        let sources = model.state_sources().map(|id| source_row(model, &index, id)).collect::<Result<Vec<_>>>()?;
        let contracts = model
            .app_actors
            .iter_with_ids()
            .map(|(id, _)| contract(model, &mut index, id, self.contract(id)?))
            .collect::<Result<Vec<_>>>()?;
        let sil_rows = artifact
            .sil_abi
            .structs
            .iter()
            .map(|(name, row)| WireRow {
                name: bytes(name),
                fields: row.fields.iter().map(|field| wire_field(&field.name, &field.ty)).collect(),
            })
            .collect::<Vec<_>>();
        let argent_rows = artifact
            .argent
            .states
            .iter()
            .map(|(name, row)| ArgentRow {
                name: bytes(name),
                fields: row
                    .fields
                    .iter()
                    .map(|field| ArgentField {
                        field: wire_field(&field.name, &field.ty),
                        source_type: field.source_type.as_ref().map(|ty| SourceType {
                            name: bytes(&ty.name),
                            array: ty.array.map(|dim| match dim {
                                SourceArrayArtifact::Dynamic => Dim::Dynamic,
                                SourceArrayArtifact::Fixed(len) => Dim::Fixed(len),
                            }),
                            actor_state: ty.actor_state.as_deref().map(bytes),
                        }),
                        virtual_slot: field.virtual_slot,
                    })
                    .collect(),
            })
            .collect::<Vec<_>>();
        structs::check(&sources, &contracts, &sil_rows, &argent_rows).map_err(|error| {
            let reason = match error {
                Error::ArgentCount => "Argent state row count differs from source".to_string(),
                Error::ArgentRow(index) => {
                    let name = String::from_utf8_lossy(&argent_rows[index].name);
                    format!("Argent state row `{name}` differs from source")
                }
                Error::SilCount => "unclaimed Sil ABI struct row".to_string(),
                Error::SilContract(index) => {
                    let name = model.app_actors.iter().nth(index).map_or("?", String::as_str);
                    format!("Sil ABI struct rows differ from retained contract `{name}`")
                }
            };
            ArgentError::new(format!("translation validation failed: {reason}"))
        })
    }
}

struct Index<'a> {
    sources: BTreeMap<&'a SourceStateId, usize>,
    fields: BTreeMap<PhysicalFieldId, usize>,
}

impl Index<'_> {
    fn source(&self, id: &SourceStateId) -> Result<usize> {
        self.sources.get(id).copied().ok_or_else(|| ArgentError::new("artifact struct has an unbound source identity"))
    }
}

fn source_row(model: &AppCompilationContext<'_>, index: &Index<'_>, id: &SourceStateId) -> Result<SourceRow> {
    let state = model.state_by_source(id)?;
    let owner = model.state_decl_id_by_source(id);
    let base = match &state.expansion {
        Some(expansion) => {
            let base = match owner {
                Some(owner) => model.source_state_id_by_decl(model.bound_state_use(owner, RootSlot::StateBase)?)?,
                None => model.source_state_id(&expansion.base)?,
            };
            Some(index.source(&base)?)
        }
        None => None,
    };
    let fields =
        state.fields.iter().enumerate().map(|(index, field)| source_field(model, owner, index, field)).collect::<Result<Vec<_>>>()?;
    Ok(SourceRow { name: bytes(id.as_str()), base, fields })
}

fn source_field(model: &AppCompilationContext<'_>, owner: Option<DeclId>, index: usize, field: &FieldDecl) -> Result<SourceField> {
    let ty = &field.ty;
    let mut name = ty.name.as_str();
    let mut actor_state = ty.actor_state.as_deref();
    if let Some(owner) = owner {
        let resolved = model
            .types
            .state_fields
            .get(&(owner, index))
            .ok_or_else(|| ArgentError::new("artifact state field has no resolved type"))?;
        match &resolved.base {
            ResolvedTypeBase::Builtin(_) => {}
            ResolvedTypeBase::State(id) | ResolvedTypeBase::ActorEnum(id) | ResolvedTypeBase::Actor(id) => {
                name = &model.types.display_names[id];
            }
            ResolvedTypeBase::ActorHandle(id) => actor_state = Some(&model.types.display_names[id]),
        }
    }
    let ty = SourceType {
        name: bytes(name),
        actor_state: actor_state.map(bytes),
        array: ty.array.map(|dim| match dim {
            ArrayDim::Dynamic => Dim::Dynamic,
            ArrayDim::Fixed(len) => Dim::Fixed(len),
        }),
    };
    Ok(SourceField { name: bytes(&field.name), ty, virtual_slot: field.virtual_slot })
}

fn contract(
    model: &AppCompilationContext<'_>,
    index: &mut Index<'_>,
    id: DeclId,
    contract: &sil::ContractAst<'_>,
) -> Result<Contract> {
    let source = model.source_state_id_by_decl(model.types.actor_states[&id])?;
    let lowering = model.state_lowering_by_id(id)?;
    let mut physical = Vec::new();
    for plan in lowering.target_physical_plans() {
        if let Some(binding) = physical_binding(index, plan.sil_type(), plan)? {
            physical.push(binding);
        }
    }
    for output in lowering.output_physical_types() {
        let target = lowering.target(output.canonical_target()).ok_or_else(|| ArgentError::new("missing output type binding"))?;
        if let Some(binding) = physical_binding(index, output.sil_type(), target)? {
            physical.push(binding);
        }
    }
    let runtime = contract.fields.iter().map(|field| sil_field(&field.name, &field.type_ref)).collect::<Result<Vec<_>>>()?;
    let structs = contract
        .structs
        .iter()
        .map(|row| {
            let fields = row.fields.iter().map(|field| sil_field(&field.name, &field.type_ref)).collect::<Result<Vec<_>>>()?;
            Ok(SilRow { name: bytes(&row.name), fields })
        })
        .collect::<Result<Vec<_>>>()?;
    Ok(Contract { source: index.source(&source)?, runtime, structs, physical })
}

fn physical_binding(index: &mut Index<'_>, ty: &SilStateType, plan: &TargetPhysicalPlan) -> Result<Option<PhysicalBinding>> {
    match ty {
        SilStateType::State | SilStateType::Source(_) | SilStateType::TargetPhysical(PhysicalTargetId::ActorDomain { .. }) => {
            return Ok(None);
        }
        SilStateType::StoragePhysical(_) | SilStateType::TargetPhysical(_) => {}
    }
    let name = render_sil_state_type(ty)?;
    let source = index.source(plan.source())?;
    let fields = plan
        .physical()
        .fields()
        .iter()
        .map(|field| {
            let next = index.fields.len();
            *index.fields.entry(field.id().clone()).or_insert(next)
        })
        .collect();
    Ok(Some(PhysicalBinding { name: name.into_bytes(), source, fields }))
}

fn sil_field(name: &str, ty: &sil::TypeRef) -> Result<SilField> {
    let (base, primitive) = match &ty.base {
        sil::TypeBase::Int => ("int", true),
        sil::TypeBase::Temporal => ("temporal", true),
        sil::TypeBase::Bool => ("bool", true),
        sil::TypeBase::Byte => ("byte", true),
        sil::TypeBase::String => ("string", true),
        sil::TypeBase::Pubkey => ("pubkey", true),
        sil::TypeBase::Sig => ("sig", true),
        sil::TypeBase::Datasig => ("datasig", true),
        sil::TypeBase::Custom(name) => (name.as_str(), false),
        sil::TypeBase::Tuple(_) => return Err(ArgentError::new("retained struct field has tuple type")),
    };
    let dimensions = ty
        .array_dims
        .iter()
        .map(|dim| match dim {
            sil::ArrayDim::Dynamic => Ok(Dim::Dynamic),
            sil::ArrayDim::Fixed(len) => Ok(Dim::Fixed(*len)),
            sil::ArrayDim::Constant(_) | sil::ArrayDim::Inferred => Err(ArgentError::new("retained struct field has unresolved size")),
        })
        .collect::<Result<Vec<_>>>()?;
    Ok(SilField { name: bytes(name), base: Base { name: bytes(base), primitive }, dimensions })
}

fn wire_field(name: &str, ty: &TypeArtifact) -> WireField {
    let mut arrays = Vec::new();
    let mut ty = ty;
    let (base, primitive, packed) = loop {
        match ty {
            TypeArtifact::FixedArray { item, len } => {
                arrays.push(Dim::Fixed(*len));
                ty = item;
            }
            TypeArtifact::DynamicArray { item } => {
                arrays.push(Dim::Dynamic);
                ty = item;
            }
            TypeArtifact::Int => break ("int", true, None),
            TypeArtifact::Temporal => break ("temporal", true, None),
            TypeArtifact::Bool => break ("bool", true, None),
            TypeArtifact::Byte => break ("byte", true, None),
            TypeArtifact::Text => break ("string", true, None),
            TypeArtifact::Pubkey => break ("pubkey", true, None),
            TypeArtifact::Sig => break ("sig", true, None),
            TypeArtifact::Datasig => break ("datasig", true, None),
            TypeArtifact::Bytes => break ("byte", true, Some(Dim::Dynamic)),
            TypeArtifact::FixedBytes { len } => break ("byte", true, Some(Dim::Fixed(*len))),
            TypeArtifact::Struct { name } => break (name.as_str(), false, None),
        }
    };
    WireField { name: bytes(name), ty: WireType { base: Base { name: bytes(base), primitive }, packed, arrays } }
}

fn bytes(name: &str) -> Vec<u8> {
    name.as_bytes().to_vec()
}
