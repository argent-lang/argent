//! Exact global struct and state rows, after contract-local Sil types are merged.

use alloc::vec::Vec;

#[derive(Clone, Copy)]
pub enum Dim {
    Dynamic,
    Fixed(usize),
}

pub struct Base {
    pub name: Vec<u8>,
    pub primitive: bool,
}

pub struct SilField {
    pub name: Vec<u8>,
    pub base: Base,
    /// Declaration order, from the innermost dimension outwards.
    pub dimensions: Vec<Dim>,
}

pub struct SilRow {
    pub name: Vec<u8>,
    pub fields: Vec<SilField>,
}

pub struct WireType {
    pub base: Base,
    /// The separate Bytes and FixedBytes wire variants.
    pub packed: Option<Dim>,
    /// Array constructors peeled from the outside in.
    pub arrays: Vec<Dim>,
}

pub struct WireField {
    pub name: Vec<u8>,
    pub ty: WireType,
}

pub struct WireRow {
    pub name: Vec<u8>,
    pub fields: Vec<WireField>,
}

pub struct SourceType {
    pub name: Vec<u8>,
    pub array: Option<Dim>,
    pub actor_state: Option<Vec<u8>>,
}

pub struct SourceField {
    pub name: Vec<u8>,
    pub ty: SourceType,
    pub virtual_slot: bool,
}

pub struct SourceRow {
    pub name: Vec<u8>,
    /// Index of the declared expansion base, when present.
    pub base: Option<usize>,
    pub fields: Vec<SourceField>,
}

pub struct ArgentField {
    pub field: WireField,
    pub source_type: Option<SourceType>,
    pub virtual_slot: bool,
}

pub struct ArgentRow {
    pub name: Vec<u8>,
    pub fields: Vec<ArgentField>,
}

pub struct PhysicalBinding {
    pub name: Vec<u8>,
    /// The nominal source and ordered physical field identities.
    pub source: usize,
    pub fields: Vec<usize>,
}

pub struct Contract {
    /// Index of the actor's bound source state.
    pub source: usize,
    pub runtime: Vec<SilField>,
    pub structs: Vec<SilRow>,
    pub physical: Vec<PhysicalBinding>,
}

#[derive(Debug, PartialEq, Eq)]
pub enum Error {
    ArgentCount,
    ArgentRow(usize),
    SilCount,
    SilContract(usize),
}

#[derive(Clone, Copy)]
enum Identity {
    Source(usize),
    Physical { contract: usize, binding: usize },
}

fn same_identity(contracts: &[Contract], left: Identity, right: Identity) -> bool {
    match (left, right) {
        (Identity::Source(a), Identity::Source(b)) => a == b,
        (Identity::Physical { contract, binding }, Identity::Physical { contract: other, binding: other_binding }) => {
            same_physical(&contracts[contract].physical[binding], &contracts[other].physical[other_binding])
        }
        _ => false,
    }
}

fn same_physical(left: &PhysicalBinding, right: &PhysicalBinding) -> bool {
    if left.source != right.source || left.fields.len() != right.fields.len() {
        return false;
    }
    let mut i = 0;
    while i < left.fields.len() {
        if left.fields[i] != right.fields[i] {
            return false;
        }
        i += 1;
    }
    true
}

fn same_name(left: &[u8], right: &[u8]) -> bool {
    left == right
}

fn same_optional_name(left: &Option<Vec<u8>>, right: &Option<Vec<u8>>) -> bool {
    match (left, right) {
        (None, None) => true,
        (Some(a), Some(b)) => same_name(a, b),
        _ => false,
    }
}

fn same_dim(left: Dim, right: Dim) -> bool {
    match (left, right) {
        (Dim::Dynamic, Dim::Dynamic) => true,
        (Dim::Fixed(a), Dim::Fixed(b)) => a == b,
        _ => false,
    }
}

fn same_array(left: Option<Dim>, right: Option<Dim>) -> bool {
    match (left, right) {
        (None, None) => true,
        (Some(a), Some(b)) => same_dim(a, b),
        _ => false,
    }
}

fn matches_type(actual: &WireType, base: &[u8], primitive: bool, dimensions: &[Dim]) -> bool {
    if actual.base.primitive != primitive || !same_name(&actual.base.name, base) {
        return false;
    }
    let packed = primitive && same_name(base, b"byte") && !dimensions.is_empty();
    let (expected, start) = if packed { (Some(dimensions[0]), 1) } else { (None, 0) };
    if !same_array(actual.packed, expected) || actual.arrays.len() != dimensions.len() - start {
        return false;
    }
    let mut i = start;
    while i < dimensions.len() {
        if !same_dim(actual.arrays[dimensions.len() - 1 - i], dimensions[i]) {
            return false;
        }
        i += 1;
    }
    true
}

fn matches_source_type(actual: &WireType, expected: &SourceType) -> bool {
    let semantic = semantic_type(expected);
    let bytes = same_name(&expected.name, b"bytes");
    let mut dimensions = Vec::new();
    if semantic {
        dimensions.push(Dim::Fixed(32));
    } else if bytes {
        dimensions.push(Dim::Dynamic);
    }
    if let Some(dim) = expected.array {
        dimensions.push(dim);
    }
    if semantic || bytes {
        matches_type(actual, b"byte", true, &dimensions)
    } else {
        matches_type(actual, &expected.name, primitive(&expected.name), &dimensions)
    }
}

fn primitive(name: &[u8]) -> bool {
    same_name(name, b"int")
        || same_name(name, b"temporal")
        || same_name(name, b"bool")
        || same_name(name, b"byte")
        || same_name(name, b"string")
        || same_name(name, b"pubkey")
        || same_name(name, b"sig")
        || same_name(name, b"datasig")
}

fn semantic_type(ty: &SourceType) -> bool {
    same_name(&ty.name, b"cov_id")
        || same_name(&ty.name, b"p2sh")
        || (same_name(&ty.name, b"actor_type") && ty.actor_state.is_some() && ty.array.is_none())
}

fn matches_annotation(actual: &Option<SourceType>, expected: &SourceType) -> bool {
    let required = semantic_type(expected);
    match actual {
        Some(ty) => {
            required
                && same_name(&ty.name, &expected.name)
                && same_optional_name(&ty.actor_state, &expected.actor_state)
                && same_array(ty.array, expected.array)
        }
        None => !required,
    }
}

fn matches_argent_fields(actual: &[ArgentField], expected: &[SourceField]) -> bool {
    if actual.len() != expected.len() {
        return false;
    }
    let mut i = 0;
    while i < expected.len() {
        let field = &actual[i];
        let source = &expected[i];
        if !same_name(&field.field.name, &source.name)
            || field.virtual_slot != source.virtual_slot
            || !matches_source_type(&field.field.ty, &source.ty)
            || !matches_annotation(&field.source_type, &source.ty)
        {
            return false;
        }
        i += 1;
    }
    true
}

fn source_index(sources: &[SourceRow], name: &[u8]) -> Option<usize> {
    let mut i = 0;
    while i < sources.len() {
        if same_name(&sources[i].name, name) {
            return Some(i);
        }
        i += 1;
    }
    None
}

fn argent(sources: &[SourceRow], actual: &[ArgentRow]) -> Result<(), Error> {
    if sources.len() != actual.len() {
        return Err(Error::ArgentCount);
    }
    let mut seen = empty_slots(sources.len());
    let mut i = 0;
    while i < actual.len() {
        let row = &actual[i];
        let Some(index) = source_index(sources, &row.name) else { return Err(Error::ArgentRow(i)) };
        if seen[index].is_some() {
            return Err(Error::ArgentRow(i));
        }
        let declaration = &sources[index];
        let layout = match declaration.base {
            None => declaration,
            Some(base) => {
                let Some(storage) = sources.get(base) else { return Err(Error::ArgentRow(i)) };
                if storage.base.is_some() {
                    return Err(Error::ArgentRow(i));
                }
                storage
            }
        };
        if !matches_argent_fields(&row.fields, &layout.fields) {
            return Err(Error::ArgentRow(i));
        }
        seen[index] = Some(index);
        i += 1;
    }
    Ok(())
}

fn local_state(base: &Base) -> bool {
    !base.primitive && same_name(&base.name, b"State")
}

fn matches_sil_fields(actual: &[WireField], expected: &[SilField], canonical: &[u8]) -> bool {
    if actual.len() != expected.len() {
        return false;
    }
    let mut i = 0;
    while i < expected.len() {
        let field = &expected[i];
        let wire = &actual[i];
        let matches = if local_state(&field.base) {
            matches_type(&wire.ty, canonical, false, &field.dimensions)
        } else {
            matches_type(&wire.ty, &field.base.name, field.base.primitive, &field.dimensions)
        };
        if !same_name(&wire.name, &field.name) || !matches {
            return false;
        }
        i += 1;
    }
    true
}

fn matches_alias(actual: &[WireField], source: &SourceRow) -> bool {
    if source.base.is_some() || actual.len() != source.fields.len() {
        return false;
    }
    let mut i = 0;
    while i < actual.len() {
        let field = &source.fields[i];
        if field.virtual_slot || !same_name(&field.name, &actual[i].name) || !matches_source_type(&actual[i].ty, &field.ty) {
            return false;
        }
        i += 1;
    }
    true
}

fn references_state(fields: &[SilField]) -> bool {
    let mut i = 0;
    while i < fields.len() {
        if local_state(&fields[i].base) {
            return true;
        }
        i += 1;
    }
    false
}

#[expect(clippy::manual_map, reason = "Keep the constructor explicit for extraction without Option::map")]
fn binding(sources: &[SourceRow], contracts: &[Contract], at: usize, name: &[u8]) -> Option<Identity> {
    let physical = &contracts[at].physical;
    let mut id = match source_index(sources, name) {
        Some(source) => Some(Identity::Source(source)),
        None => None,
    };
    let mut i = 0;
    while i < physical.len() {
        if same_name(&physical[i].name, name) {
            let next = Identity::Physical { contract: at, binding: i };
            if let Some(previous) = id
                && !same_identity(contracts, previous, next)
            {
                return None;
            }
            id = Some(next);
        }
        i += 1;
    }
    id
}

fn empty_slots<T>(len: usize) -> Vec<Option<T>> {
    let mut slots = Vec::new();
    let mut i = 0;
    while i < len {
        slots.push(None);
        i += 1;
    }
    slots
}

fn row_index(actual: &[WireRow], name: &[u8]) -> Option<usize> {
    let mut i = 0;
    while i < actual.len() {
        if same_name(&actual[i].name, name) {
            return Some(i);
        }
        i += 1;
    }
    None
}

fn claim(contracts: &[Contract], slot: &mut Option<Identity>, id: Identity) -> bool {
    match *slot {
        Some(previous) => same_identity(contracts, previous, id),
        None => {
            *slot = Some(id);
            true
        }
    }
}

fn sil_declarations(
    sources: &[SourceRow],
    contracts: &[Contract],
    at: usize,
    canonical: &[u8],
    actual: &[WireRow],
    seen: &mut [Option<Identity>],
) -> bool {
    let contract = &contracts[at];
    let mut i = 0;
    while i < contract.structs.len() {
        let row = &contract.structs[i];
        let Some(index) = row_index(actual, &row.name) else { return false };
        let Some(id) = binding(sources, contracts, at, &row.name) else { return false };
        if same_name(&row.name, b"State")
            || !matches_sil_fields(&actual[index].fields, &row.fields, canonical)
            || !claim(contracts, &mut seen[index], id)
        {
            return false;
        }
        i += 1;
    }
    true
}

fn needs_alias(structs: &[SilRow]) -> bool {
    let mut i = 0;
    while i < structs.len() {
        if references_state(&structs[i].fields) {
            return true;
        }
        i += 1;
    }
    false
}

fn sil_contract(sources: &[SourceRow], contracts: &[Contract], at: usize, actual: &[WireRow], seen: &mut [Option<Identity>]) -> bool {
    let contract = &contracts[at];
    let Some(source) = sources.get(contract.source) else { return false };
    if !sil_declarations(sources, contracts, at, &source.name, actual, seen) {
        return false;
    }
    if !needs_alias(&contract.structs) {
        return true;
    }
    let Some(index) = row_index(actual, &source.name) else { return false };
    let Some(id) = binding(sources, contracts, at, &source.name) else { return false };
    let fields = &actual[index].fields;
    matches_alias(fields, source)
        && matches_sil_fields(fields, &contract.runtime, &source.name)
        && claim(contracts, &mut seen[index], id)
}

/// Each portable Sil row must be claimed by a retained declaration, or by
/// a referenced physical State with the exact authored layout. Repeated
/// claims agree on both the translated fields and the declaration identity.
pub fn check(sources: &[SourceRow], contracts: &[Contract], sil_rows: &[WireRow], argent_rows: &[ArgentRow]) -> Result<(), Error> {
    if let Err(error) = argent(sources, argent_rows) {
        return Err(error);
    }
    let mut seen = empty_slots(sil_rows.len());
    let mut i = 0;
    while i < contracts.len() {
        if !sil_contract(sources, contracts, i, sil_rows, &mut seen) {
            return Err(Error::SilContract(i));
        }
        i += 1;
    }
    if all_claimed(&seen) { Ok(()) } else { Err(Error::SilCount) }
}

fn all_claimed(seen: &[Option<Identity>]) -> bool {
    let mut i = 0;
    while i < seen.len() {
        if seen[i].is_none() {
            return false;
        }
        i += 1;
    }
    true
}
