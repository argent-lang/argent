//! Check the portable schema and runtime field roles for the selected actor.

use alloc::vec::Vec;

use super::{
    Dim, Error, Generated, Role, SilType, Source, SourceField, SourceType, actor_handle, address, bytes_type, generated_fields, lower,
    same_bytes, same_source_type, same_type,
};

pub struct WireType {
    pub ty: SilType,
    /// FixedBytes and Bytes use dedicated wire variants.
    pub packed_bytes: bool,
}

pub struct ArtifactField {
    pub name: Vec<u8>,
    pub ty: Option<WireType>,
}

pub struct SchemaField {
    pub field: ArtifactField,
    pub source_type: Option<SourceType>,
    pub virtual_slot: bool,
}

pub struct Expansion {
    pub base: Vec<u8>,
    pub digests: Vec<(Vec<u8>, Vec<u8>)>,
}

pub enum RuntimeRole {
    Template(Vec<u8>),
    Table(Vec<Vec<u8>>),
    Digest(Vec<u8>),
    Root,
}

pub struct RuntimeSlot {
    pub name: Vec<u8>,
    pub role: RuntimeRole,
}

pub struct RuntimePlan {
    pub source: Vec<u8>,
    pub fields: Vec<RuntimeSlot>,
}

pub struct Handle {
    pub actor: Vec<u8>,
    pub contract: Vec<u8>,
    pub state: Vec<u8>,
    pub context_fields: Vec<Vec<u8>>,
}

pub struct Artifact {
    pub state: Vec<u8>,
    pub contract: Vec<u8>,
    pub runtime_source: Vec<u8>,
    pub schema_fields: Vec<SchemaField>,
    pub storage_fields: Vec<SchemaField>,
    pub expansion: Option<Expansion>,
    pub runtime_fields: Vec<ArtifactField>,
    pub runtime_plan: Option<RuntimePlan>,
    pub handle: Handle,
}

pub fn check_artifact(source: &Source, artifact: &Artifact) -> Result<(), Error> {
    if !same_bytes(&artifact.state, &source.state)
        || !same_bytes(&artifact.contract, &source.actor)
        || !matches_schema(&source.fields, &artifact.schema_fields)
        || !matches_schema(&source.fields, &artifact.storage_fields)
        || !matches_expansion(source, &artifact.expansion)
    {
        return Err(Error::ArtifactSchema);
    }
    let Some(prefix_fields) = generated_fields(source) else { return Err(Error::RoutePlan) };
    if !same_bytes(&artifact.runtime_source, b"State")
        || !matches_runtime_fields(source, &artifact.runtime_fields, &prefix_fields)
        || !matches_roles(source, &artifact.runtime_plan, &prefix_fields)
        || !matches_handle(source, &artifact.handle, &prefix_fields)
    {
        return Err(Error::ArtifactRuntime);
    }
    Ok(())
}

fn matches_schema(source: &[SourceField], emitted: &[SchemaField]) -> bool {
    if source.len() != emitted.len() {
        return false;
    }
    let mut i = 0;
    while i < source.len() {
        if !matches_schema_field(&source[i], &emitted[i]) {
            return false;
        }
        i += 1;
    }
    true
}

fn matches_schema_field(source: &SourceField, emitted: &SchemaField) -> bool {
    let ty = &source.resolved_ty;
    let sil = lower(ty);
    let needs_source_type = address(ty) || actor_handle(ty);
    same_bytes(&emitted.field.name, &source.name)
        && matches_wire_type(&emitted.field.ty, &sil)
        && emitted.virtual_slot == source.virtual_slot
        && matches_annotation(&emitted.source_type, ty, needs_source_type)
}

fn matches_annotation(actual: &Option<SourceType>, expected: &SourceType, required: bool) -> bool {
    match actual {
        Some(actual) => required && same_source_type(actual, expected),
        None => !required,
    }
}

fn matches_wire_type(actual: &Option<WireType>, expected: &SilType) -> bool {
    let Some(actual) = actual else { return false };
    let packed_bytes = expected.builtin && same_bytes(&expected.base, b"byte") && !matches!(expected.inner, Dim::Scalar);
    actual.packed_bytes == packed_bytes && same_type(&actual.ty, expected)
}

fn matches_expansion(source: &Source, actual: &Option<Expansion>) -> bool {
    let Some(expected) = &source.digests else { return actual.is_none() };
    let Some(actual) = actual else { return false };
    same_bytes(&actual.base, &source.storage) && matches_digests(&actual.digests, expected)
}

fn matches_digests(actual: &[(Vec<u8>, Vec<u8>)], expected: &[super::Digest]) -> bool {
    if actual.len() != expected.len() {
        return false;
    }
    let mut i = 0;
    while i < expected.len() {
        let (field, state) = &actual[i];
        if !same_bytes(field, &expected[i].field) || !same_bytes(state, &expected[i].state) {
            return false;
        }
        i += 1;
    }
    true
}

fn matches_runtime_fields(source: &Source, fields: &[ArtifactField], prefix_fields: &[Generated]) -> bool {
    let prefix = prefix_fields.len();
    fields.len() == prefix + source.fields.len()
        && matches_runtime_prefix(fields, prefix_fields)
        && matches_runtime_storage(&source.fields, fields, prefix)
}

fn matches_runtime_prefix(fields: &[ArtifactField], prefix_fields: &[Generated]) -> bool {
    let mut i = 0;
    while i < prefix_fields.len() {
        let expected = &prefix_fields[i];
        let actual = &fields[i];
        if !same_bytes(&actual.name, &expected.name) || !matches_wire_type(&actual.ty, &lower(&bytes_type(expected.len))) {
            return false;
        }
        i += 1;
    }
    true
}

fn matches_runtime_storage(source: &[SourceField], fields: &[ArtifactField], prefix: usize) -> bool {
    let mut i = 0;
    while i < source.len() {
        let actual = &fields[prefix + i];
        let expected = &source[i];
        if !same_bytes(&actual.name, &expected.name) || !matches_wire_type(&actual.ty, &lower(&expected.ty)) {
            return false;
        }
        i += 1;
    }
    true
}

fn matches_roles(source: &Source, actual: &Option<RuntimePlan>, prefix_fields: &[Generated]) -> bool {
    let Some(actual) = actual else { return prefix_fields.is_empty() };
    !prefix_fields.is_empty()
        && same_bytes(&actual.source, &source.state)
        && matches_role_fields(source, &actual.fields, prefix_fields)
}

fn matches_role_fields(source: &Source, actual: &[RuntimeSlot], prefix_fields: &[Generated]) -> bool {
    if actual.len() != prefix_fields.len() {
        return false;
    }
    let mut i = 0;
    while i < prefix_fields.len() {
        let expected = &prefix_fields[i];
        let actual = &actual[i];
        if !same_bytes(&actual.name, &expected.name) || !same_role(source, &actual.role, &expected.role) {
            return false;
        }
        i += 1;
    }
    true
}

fn same_role(source: &Source, actual: &RuntimeRole, expected: &Role) -> bool {
    match (actual, expected) {
        (RuntimeRole::Template(left), Role::Template(right)) | (RuntimeRole::Digest(left), Role::Digest(right)) => {
            same_bytes(left, right)
        }
        (RuntimeRole::Table(actors), Role::Table(index)) => same_names(actors, &source.families[*index].table),
        _ => false,
    }
}

fn same_names(left: &[Vec<u8>], right: &[Vec<u8>]) -> bool {
    if left.len() != right.len() {
        return false;
    }
    let mut i = 0;
    while i < left.len() {
        if !same_bytes(&left[i], &right[i]) {
            return false;
        }
        i += 1;
    }
    true
}

fn matches_handle(source: &Source, handle: &Handle, prefix_fields: &[Generated]) -> bool {
    if !same_bytes(&handle.actor, &source.actor)
        || !same_bytes(&handle.contract, &source.actor)
        || !same_bytes(&handle.state, &source.storage)
        || handle.context_fields.len() != prefix_fields.len()
    {
        return false;
    }
    let mut i = 0;
    while i < prefix_fields.len() {
        if !same_bytes(&handle.context_fields[i], &prefix_fields[i].name) {
            return false;
        }
        i += 1;
    }
    true
}
