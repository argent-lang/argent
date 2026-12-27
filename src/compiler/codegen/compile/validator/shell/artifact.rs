//! Read portable artifact schema and runtime layout records.

use argent_validator::check::shell::{
    self, Artifact as ShellArtifact, ArtifactField, Dim, Expansion, Handle, RuntimePlan, RuntimeRole, RuntimeSlot, SchemaField,
    SilType, SourceType, WireType,
};

use crate::artifact::{
    ArgentFieldArtifact, Artifact, RuntimeFieldRoleArtifact, SourceArrayArtifact, StateExpansionArtifact, TypeArtifact,
};
use crate::compiler::codegen::sil::hidden_actor_suffix;
use crate::compiler::model::AppCompilationContext;
use crate::compiler::syntax::node::DeclId;
use crate::error::{ArgentError, Result};

use super::{diagnostic, source};

pub(in crate::compiler::codegen) fn check_artifact(model: &AppCompilationContext<'_>, artifact: &Artifact) -> Result<()> {
    for (id, _) in model.app_actors.iter_with_ids() {
        check_actor(model, id, artifact)?;
    }
    Ok(())
}

pub(super) fn check_actor(model: &AppCompilationContext<'_>, id: DeclId, artifact: &Artifact) -> Result<()> {
    let source = source(model, id)?;
    let actor = model.actor_by_decl(id)?.name.as_str();
    let state = String::from_utf8_lossy(&source.state);
    let storage = String::from_utf8_lossy(&source.storage);
    let fail = || ArgentError::new(format!("translation validation failed for actor `{actor}` shell: missing artifact layout"));
    let declaration = artifact.argent.actors.get(actor).ok_or_else(fail)?;
    let schema = artifact.argent.states.get(state.as_ref()).ok_or_else(fail)?;
    let storage_schema = artifact.argent.states.get(storage.as_ref()).ok_or_else(fail)?;
    let abi = artifact.sil_abi.contract(actor).ok_or_else(fail)?;
    let plan = &artifact.argent.template_plan;
    let receipt_key = format!("template/{}", hidden_actor_suffix(actor));
    let receipt = plan.templates.get(&receipt_key).ok_or_else(fail)?;
    let handle = &receipt.actor_type_handle;
    let view = ShellArtifact {
        state: declaration.state.as_bytes().to_vec(),
        contract: declaration.abi.contract.as_bytes().to_vec(),
        runtime_source: abi.runtime_state.source.as_bytes().to_vec(),
        schema_fields: schema.fields.iter().map(schema_field).collect(),
        storage_fields: storage_schema.fields.iter().map(schema_field).collect(),
        expansion: artifact.argent.state_expansions.get(state.as_ref()).map(expansion),
        runtime_fields: abi.runtime_state.fields.iter().map(|field| artifact_field(&field.name, &field.ty)).collect(),
        runtime_plan: plan.runtime_states.get(actor).map(|runtime| RuntimePlan {
            source: runtime.source.as_bytes().to_vec(),
            fields: runtime
                .field_roles
                .iter()
                .map(|field| RuntimeSlot { name: field.name.as_bytes().to_vec(), role: runtime_role(&field.role) })
                .collect(),
        }),
        handle: Handle {
            actor: receipt.actor.as_bytes().to_vec(),
            contract: receipt.contract.as_bytes().to_vec(),
            state: handle.state.as_bytes().to_vec(),
            context_fields: handle.context_fields.iter().map(|name| name.as_bytes().to_vec()).collect(),
        },
    };
    shell::check_artifact(&source, &view).map_err(|error| diagnostic(actor, error))
}

fn schema_field(field: &ArgentFieldArtifact) -> SchemaField {
    SchemaField {
        field: artifact_field(&field.name, &field.ty),
        source_type: field.source_type.as_ref().map(|ty| SourceType {
            name: ty.name.as_bytes().to_vec(),
            actor_state: ty.actor_state.as_ref().map(|state| state.as_bytes().to_vec()),
            dim: match ty.array {
                None => Dim::Scalar,
                Some(SourceArrayArtifact::Dynamic) => Dim::Dynamic,
                Some(SourceArrayArtifact::Fixed(len)) => Dim::Fixed(len),
            },
        }),
        virtual_slot: field.virtual_slot,
    }
}

fn expansion(expansion: &StateExpansionArtifact) -> Expansion {
    Expansion {
        base: expansion.base.as_bytes().to_vec(),
        digests: expansion.digests.iter().map(|digest| (digest.field.as_bytes().to_vec(), digest.state.as_bytes().to_vec())).collect(),
    }
}

fn runtime_role(role: &RuntimeFieldRoleArtifact) -> RuntimeRole {
    match role {
        RuntimeFieldRoleArtifact::Template { contract } => RuntimeRole::Template(contract.as_bytes().to_vec()),
        RuntimeFieldRoleArtifact::TemplateTable { contracts } => {
            RuntimeRole::Table(contracts.iter().map(|name| name.as_bytes().to_vec()).collect())
        }
        RuntimeFieldRoleArtifact::TemplateDigest { id } => RuntimeRole::Digest(id.as_bytes().to_vec()),
        RuntimeFieldRoleArtifact::TemplateRoot { .. } => RuntimeRole::Root,
    }
}

fn artifact_field(name: &str, ty: &TypeArtifact) -> ArtifactField {
    ArtifactField { name: name.as_bytes().to_vec(), ty: wire_type(ty) }
}

fn wire_type(ty: &TypeArtifact) -> Option<WireType> {
    let (outer, item) = array_item(ty);
    let (inner, base) = array_item(item);
    let (name, builtin, inner, outer, packed_bytes) = match base {
        TypeArtifact::FixedBytes { len } if matches!(inner, Dim::Scalar) => ("byte", true, Dim::Fixed(*len), outer, true),
        TypeArtifact::Bytes if matches!(inner, Dim::Scalar) => ("byte", true, Dim::Dynamic, outer, true),
        TypeArtifact::FixedBytes { .. } | TypeArtifact::Bytes => return None,
        scalar => {
            let (name, builtin) = scalar_name(scalar)?;
            let (inner, outer) = if matches!(inner, Dim::Scalar) { (outer, Dim::Scalar) } else { (inner, outer) };
            (name, builtin, inner, outer, false)
        }
    };
    Some(WireType { ty: SilType { base: name.as_bytes().to_vec(), builtin, inner, outer }, packed_bytes })
}

fn array_item(ty: &TypeArtifact) -> (Dim, &TypeArtifact) {
    match ty {
        TypeArtifact::FixedArray { item, len } => (Dim::Fixed(*len), item),
        TypeArtifact::DynamicArray { item } => (Dim::Dynamic, item),
        _ => (Dim::Scalar, ty),
    }
}

fn scalar_name(ty: &TypeArtifact) -> Option<(&str, bool)> {
    Some(match ty {
        TypeArtifact::Int => ("int", true),
        TypeArtifact::Temporal => ("temporal", true),
        TypeArtifact::Bool => ("bool", true),
        TypeArtifact::Byte => ("byte", true),
        TypeArtifact::Text => ("string", true),
        TypeArtifact::Pubkey => ("pubkey", true),
        TypeArtifact::Sig => ("sig", true),
        TypeArtifact::Datasig => ("datasig", true),
        TypeArtifact::Struct { name } => (name, false),
        _ => return None,
    })
}
