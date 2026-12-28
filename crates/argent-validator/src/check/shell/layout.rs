//! The active physical layout also carries nominal schemas and field maps.

use alloc::vec::Vec;

use super::{
    ActorId, Digest, Dim, FieldId, Generated, GeneratedId, Source, SourceField, SourceType, same_actor, same_bytes, same_generated,
    same_source_type,
};

pub struct SourceFieldId {
    pub state: Vec<u8>,
    pub field: Vec<u8>,
}

pub struct SourceSchemaField {
    pub id: SourceFieldId,
    pub ty: SourceType,
}

pub struct StorageFieldId {
    pub state: Vec<u8>,
    pub field: Vec<u8>,
}

pub struct StorageField {
    pub id: StorageFieldId,
    pub ty: SourceType,
    pub packed_len: usize,
}

pub enum Lowering {
    Identity { source: SourceFieldId, storage: StorageFieldId },
    Digest { source: SourceFieldId, storage: StorageFieldId, memory: Vec<u8> },
    Virtual(StorageFieldId),
}

pub enum SourceRelation {
    Identity(Vec<Lowering>),
    Expanded(Vec<Lowering>),
    Abstract(Vec<Lowering>),
}

pub struct StorageMap {
    pub storage: StorageFieldId,
    pub physical: FieldId,
}

pub struct SourceLayout {
    pub actor: ActorId,
    pub state: Vec<u8>,
    pub storage: Vec<u8>,
    pub storage_binding: Vec<u8>,
    pub source_fields: Vec<SourceSchemaField>,
    pub storage_fields: Vec<StorageField>,
    pub source_relation: SourceRelation,
    /// Being augmented is distinct from the absence of compiler-owned fields.
    pub generated: Option<Vec<GeneratedId>>,
    pub storage_map: Vec<StorageMap>,
}

pub(super) fn matches(source: &Source, actual: &SourceLayout, prefix_fields: &[Generated]) -> bool {
    if !same_actor(&actual.actor, &source.actor)
        || !same_bytes(&actual.state, &source.state)
        || !same_bytes(&actual.storage, &source.storage)
        || !same_bytes(&actual.storage_binding, &source.storage)
        || source.fields.len() != actual.storage_fields.len()
        || source.fields.len() != actual.storage_map.len()
    {
        return false;
    }
    matches_generated(source, &actual.generated, prefix_fields) && matches_storage(source, actual) && matches_source(source, actual)
}

fn matches_generated(source: &Source, actual: &Option<Vec<GeneratedId>>, expected: &[Generated]) -> bool {
    let Some(fields) = actual else { return expected.is_empty() };
    if expected.is_empty() || fields.len() != expected.len() {
        return false;
    }
    let mut i = 0;
    while i < fields.len() {
        if !same_generated(source, &fields[i], &expected[i].role) {
            return false;
        }
        i += 1;
    }
    true
}

fn matches_storage(source: &Source, actual: &SourceLayout) -> bool {
    let mut i = 0;
    while i < source.fields.len() {
        let field = &source.fields[i];
        let stored = &actual.storage_fields[i];
        let projection = &actual.storage_map[i];
        let FieldId::Storage(physical) = &projection.physical else { return false };
        if !storage_field(&stored.id, source, field)
            || !storage_field(&projection.storage, source, field)
            || !storage_field(physical, source, field)
            || !same_source_type(&stored.ty, &field.ty)
            || stored.packed_len != field.packed_len
        {
            return false;
        }
        i += 1;
    }
    true
}

pub(super) fn storage_field(actual: &StorageFieldId, source: &Source, expected: &SourceField) -> bool {
    same_bytes(&actual.state, &source.storage) && same_bytes(&actual.field, &expected.name)
}

fn matches_source(source: &Source, actual: &SourceLayout) -> bool {
    let mapping = match &actual.source_relation {
        SourceRelation::Identity(mapping) if source.digests.is_none() && !contains_virtual(&source.fields) => mapping,
        SourceRelation::Expanded(mapping) if source.digests.is_some() => mapping,
        SourceRelation::Abstract(mapping) if source.digests.is_none() && contains_virtual(&source.fields) => mapping,
        _ => return false,
    };
    mapping.len() == source.fields.len() && matches_source_fields(source, mapping, &actual.source_fields)
}

fn matches_source_fields(source: &Source, mapping: &[Lowering], fields: &[SourceSchemaField]) -> bool {
    let mut i = 0;
    let mut authored = 0;
    while i < source.fields.len() {
        match match_source_slot(source, &mapping[i], fields, i, authored) {
            Some(next) => authored = next,
            None => return false,
        }
        i += 1;
    }
    authored == fields.len()
}

fn match_source_slot(
    source: &Source,
    lowering: &Lowering,
    fields: &[SourceSchemaField],
    index: usize,
    authored: usize,
) -> Option<usize> {
    let field = &source.fields[index];
    let digest = digest_slot(&source.digests, &field.name);
    if !matches_lowering(source, field, lowering, digest) {
        return None;
    }
    next_authored(source, field, fields, authored, digest)
}

fn next_authored(
    source: &Source,
    field: &SourceField,
    fields: &[SourceSchemaField],
    index: usize,
    digest: Option<&Digest>,
) -> Option<usize> {
    if digest.is_none() && field.virtual_slot {
        return Some(index);
    }
    if index < fields.len() && authored_field(source, field, &fields[index], digest) { Some(index + 1) } else { None }
}

fn matches_lowering(source: &Source, field: &SourceField, actual: &Lowering, digest: Option<&Digest>) -> bool {
    match (actual, digest) {
        (Lowering::Digest { source: id, storage, memory }, Some(digest)) => {
            field.virtual_slot
                && source_field(id, source, field)
                && storage_field(storage, source, field)
                && same_bytes(memory, &digest.state)
        }
        (Lowering::Virtual(storage), None) => field.virtual_slot && storage_field(storage, source, field),
        (Lowering::Identity { source: id, storage }, None) => {
            !field.virtual_slot && source_field(id, source, field) && storage_field(storage, source, field)
        }
        _ => false,
    }
}

fn authored_field(source: &Source, field: &SourceField, actual: &SourceSchemaField, digest: Option<&Digest>) -> bool {
    if !source_field(&actual.id, source, field) {
        return false;
    }
    match digest {
        Some(digest) => {
            same_bytes(&actual.ty.name, &digest.authored_type)
                && matches!(actual.ty.dim, Dim::Scalar)
                && actual.ty.actor_state.is_none()
        }
        None => same_source_type(&actual.ty, &field.ty),
    }
}

fn source_field(actual: &SourceFieldId, source: &Source, expected: &SourceField) -> bool {
    same_bytes(&actual.state, &source.state) && same_bytes(&actual.field, &expected.name)
}

fn digest_slot<'a>(digests: &'a Option<Vec<Digest>>, name: &[u8]) -> Option<&'a Digest> {
    let Some(digests) = digests else { return None };
    let mut i = 0;
    while i < digests.len() {
        if same_bytes(&digests[i].field, name) {
            return Some(&digests[i]);
        }
        i += 1;
    }
    None
}

fn contains_virtual(fields: &[SourceField]) -> bool {
    let mut i = 0;
    while i < fields.len() {
        if fields[i].virtual_slot {
            return true;
        }
        i += 1;
    }
    false
}
