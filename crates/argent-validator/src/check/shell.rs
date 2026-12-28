//! Validate the state carried by one actor contract. The bound source
//! declaration and the upstream route cut are inputs. The physical layout,
//! retained Sil, and artifact must each implement that same state shell.

use alloc::vec::Vec;

use crate::ast::generated;
use crate::check::{Contracts, Model};
use crate::generated_names::{GENERATED_INIT_PREFIX, INIT_PREFIX, RESERVED_GENERATED_PREFIX};

mod artifact;
mod layout;
pub use artifact::{
    Artifact, ArtifactField, Expansion, Handle, RuntimePlan, RuntimeRole, RuntimeSlot, SchemaField, WireType, check_artifact,
};
pub use layout::{Lowering, SourceFieldId, SourceLayout, SourceRelation, SourceSchemaField, StorageField, StorageFieldId, StorageMap};

#[derive(Clone, Copy)]
pub enum Dim {
    Scalar,
    Dynamic,
    Fixed(usize),
}

pub struct SourceType {
    pub name: Vec<u8>,
    pub dim: Dim,
    pub actor_state: Option<Vec<u8>>,
}

pub struct SilType {
    pub base: Vec<u8>,
    pub builtin: bool,
    pub inner: Dim,
    pub outer: Dim,
}

pub struct Parameter {
    pub name: Vec<u8>,
    pub ty: Option<SilType>,
}

pub struct Field {
    pub declaration: Parameter,
    /// Present exactly when the initializer is a direct identifier.
    pub initializer: Option<Vec<u8>>,
}

pub struct Contract {
    pub name: Vec<u8>,
    pub pragma: Option<(Vec<u8>, Vec<u8>)>,
    pub params: Vec<Parameter>,
    pub fields: Vec<Field>,
}

pub struct Actor {
    pub name: Vec<u8>,
    pub stem: Vec<u8>,
}

pub enum Leaf {
    Actor(Actor),
    Family(Vec<u8>),
}

pub struct Family {
    pub id: Vec<u8>,
    pub stem: Vec<u8>,
    pub members: Vec<Actor>,
    pub table: Vec<Vec<u8>>,
}

pub struct SourceField {
    pub name: Vec<u8>,
    pub ty: SourceType,
    pub virtual_slot: bool,
    pub packed_len: usize,
    pub resolved_ty: SourceType,
}

pub struct Digest {
    pub field: Vec<u8>,
    /// Bound memory-state identity.
    pub state: Vec<u8>,
    /// Authored memory-state type spelling in the source layout.
    pub authored_type: Vec<u8>,
}

pub struct Source {
    pub app: Vec<u8>,
    pub actor: Vec<u8>,
    pub state: Vec<u8>,
    /// Resolved declaration before the physical plan is built.
    pub storage: Vec<u8>,
    pub fields: Vec<SourceField>,
    pub digests: Option<Vec<Digest>>,
    pub leaves: Vec<Leaf>,
    pub families: Vec<Family>,
}

pub struct ActorId {
    pub resolved: Vec<u8>,
    pub label: Vec<u8>,
}

pub enum GeneratedId {
    Template(ActorId),
    Digest { app: Vec<u8>, family: Vec<u8> },
    Table { app: Vec<u8>, family: Vec<u8>, actors: Vec<ActorId> },
}

pub enum FieldId {
    Generated(GeneratedId),
    Storage(StorageFieldId),
}

pub struct PhysicalField {
    pub id: FieldId,
    pub name: Vec<u8>,
    pub ty: SourceType,
    pub spelling: Vec<u8>,
    pub packed_len: usize,
}

#[derive(Debug, PartialEq, Eq)]
pub enum Error {
    ContractName,
    Pragma,
    RoutePlan,
    PhysicalLayout,
    Constructor,
    Field(usize),
    PhysicalField(usize),
    StateLayout,
    ArtifactSchema,
    ArtifactRuntime,
}

/// The inputs for one shell check, projected from the selected actor and its retained contract.
pub struct Inputs {
    pub source: Source,
    pub plan: SourceLayout,
    pub physical: Vec<PhysicalField>,
    pub contract: Contract,
}

pub trait Reader<M, Id, C, E> {
    fn read(&self, model: &M, id: Id, contract: &C) -> Result<Inputs, E>;
}

pub enum ProgramError<Id, E> {
    MissingActor,
    Lookup(E),
    Actor(Id, Error),
}

/// Check every selected actor in app order, using the same model and contract
/// table as the other validator passes.
pub fn program<M: Model, C>(
    reader: &impl Reader<M, M::Id, C, M::Error>,
    model: &M,
    compiled: &impl Contracts<C, M::Id, M::Error>,
) -> Result<(), ProgramError<M::Id, M::Error>> {
    let count = model.app().actor_count;
    let mut index = 0;
    while index < count {
        let Some((id, _)) = model.actor(index) else { return Err(ProgramError::MissingActor) };
        let contract = match compiled.contract(id) {
            Ok(contract) => contract,
            Err(error) => return Err(ProgramError::Lookup(error)),
        };
        let inputs = match reader.read(model, id, contract) {
            Ok(inputs) => inputs,
            Err(error) => return Err(ProgramError::Lookup(error)),
        };
        match check(&inputs.source, &inputs.plan, &inputs.physical, &inputs.contract) {
            Ok(()) => index += 1,
            Err(error) => return Err(ProgramError::Actor(id, error)),
        }
    }
    Ok(())
}

enum Role {
    Template(Vec<u8>),
    Digest(Vec<u8>),
    Table(usize),
}

struct Generated {
    role: Role,
    name: Vec<u8>,
    len: usize,
}

pub fn check(source: &Source, plan: &SourceLayout, physical: &[PhysicalField], contract: &Contract) -> Result<(), Error> {
    if !same_bytes(&source.actor, &contract.name) {
        return Err(Error::ContractName);
    }
    if !valid_pragma(contract) {
        return Err(Error::Pragma);
    }
    let Some(prefix_fields) = generated_fields(source) else { return Err(Error::RoutePlan) };
    let count = prefix_fields.len() + source.fields.len();
    if physical.len() != count {
        return Err(Error::PhysicalLayout);
    }
    if contract.params.len() != count || contract.fields.len() != count {
        return Err(Error::Constructor);
    }
    if !layout::matches(source, plan, &prefix_fields) {
        return Err(Error::StateLayout);
    }
    check_generated(source, physical, contract, &prefix_fields)?;
    check_storage(source, physical, contract, prefix_fields.len())
}

fn valid_pragma(contract: &Contract) -> bool {
    let Some((name, version)) = &contract.pragma else { return false };
    same_bytes(name, b"silverscript") && same_bytes(version, b"^0.1.0")
}

fn check_generated(
    source: &Source,
    physical: &[PhysicalField],
    contract: &Contract,
    prefix_fields: &[Generated],
) -> Result<(), Error> {
    let mut i = 0;
    while i < prefix_fields.len() {
        let expected = &prefix_fields[i];
        let actual = &physical[i];
        let ty = bytes_type(expected.len);
        let FieldId::Generated(id) = &actual.id else { return Err(Error::PhysicalField(i)) };
        if !same_generated(source, id, &expected.role) || !physical_field(actual, &expected.name, &ty, expected.len) {
            return Err(Error::PhysicalField(i));
        }
        if !sil_field(contract, i, &expected.name, &lower(&ty), true) {
            return Err(Error::Field(i));
        }
        i += 1;
    }
    Ok(())
}

fn check_storage(source: &Source, physical: &[PhysicalField], contract: &Contract, prefix: usize) -> Result<(), Error> {
    let mut j = 0;
    while j < source.fields.len() {
        let i = prefix + j;
        let expected = &source.fields[j];
        let actual = &physical[i];
        let FieldId::Storage(id) = &actual.id else { return Err(Error::PhysicalField(i)) };
        if !layout::storage_field(id, source, expected) || !physical_field(actual, &expected.name, &expected.ty, expected.packed_len) {
            return Err(Error::PhysicalField(i));
        }
        if !sil_field(contract, i, &expected.name, &lower(&expected.ty), false) {
            return Err(Error::Field(i));
        }
        j += 1;
    }
    Ok(())
}

fn sil_field(contract: &Contract, i: usize, name: &[u8], ty: &SilType, is_generated: bool) -> bool {
    let (mut init, suffix) = if is_generated {
        (const { GENERATED_INIT_PREFIX.as_bytes() }.to_vec(), &name[const { RESERVED_GENERATED_PREFIX.as_bytes() }.len()..])
    } else {
        (const { INIT_PREFIX.as_bytes() }.to_vec(), name)
    };
    init.extend_from_slice(suffix);
    let param = &contract.params[i];
    let field = &contract.fields[i];
    let Some(param_ty) = &param.ty else { return false };
    let Some(field_ty) = &field.declaration.ty else { return false };
    same_bytes(&param.name, &init)
        && same_type(param_ty, ty)
        && same_bytes(&field.declaration.name, name)
        && same_type(field_ty, ty)
        && has_name(&field.initializer, &init)
}

fn physical_field(actual: &PhysicalField, name: &[u8], ty: &SourceType, len: usize) -> bool {
    same_bytes(&actual.name, name)
        && same_source_type(&actual.ty, ty)
        && same_bytes(&actual.spelling, &layout_spelling(ty))
        && actual.packed_len == len
}

fn same_generated(source: &Source, actual: &GeneratedId, expected: &Role) -> bool {
    match (actual, expected) {
        (GeneratedId::Template(a), Role::Template(name)) => same_actor(a, name),
        (GeneratedId::Digest { app, family }, Role::Digest(id)) => same_bytes(app, &source.app) && same_bytes(family, id),
        (GeneratedId::Table { app, family, actors }, Role::Table(index)) => {
            let expected = &source.families[*index];
            same_bytes(app, &source.app) && same_bytes(family, &expected.id) && same_table(actors, &expected.table)
        }
        _ => false,
    }
}

fn same_actor(actor: &ActorId, name: &[u8]) -> bool {
    same_bytes(&actor.resolved, name) && same_bytes(&actor.label, name)
}

fn same_table(actual: &[ActorId], expected: &[Vec<u8>]) -> bool {
    if actual.len() != expected.len() {
        return false;
    }
    let mut i = 0;
    while i < actual.len() {
        if !same_actor(&actual[i], &expected[i]) {
            return false;
        }
        i += 1;
    }
    true
}

fn same_bytes(left: &[u8], right: &[u8]) -> bool {
    left == right
}

fn has_name(actual: &Option<Vec<u8>>, expected: &[u8]) -> bool {
    match actual {
        Some(name) => same_bytes(name, expected),
        None => false,
    }
}

fn same_name(left: &Option<Vec<u8>>, right: &Option<Vec<u8>>) -> bool {
    match right {
        Some(name) => has_name(left, name),
        None => left.is_none(),
    }
}

fn same_dim(left: Dim, right: Dim) -> bool {
    match (left, right) {
        (Dim::Scalar, Dim::Scalar) | (Dim::Dynamic, Dim::Dynamic) => true,
        (Dim::Fixed(left), Dim::Fixed(right)) => left == right,
        _ => false,
    }
}

fn same_type(left: &SilType, right: &SilType) -> bool {
    same_bytes(&left.base, &right.base)
        && left.builtin == right.builtin
        && same_dim(left.inner, right.inner)
        && same_dim(left.outer, right.outer)
}

fn same_source_type(left: &SourceType, right: &SourceType) -> bool {
    same_bytes(&left.name, &right.name) && same_dim(left.dim, right.dim) && same_name(&left.actor_state, &right.actor_state)
}

fn bytes_type(len: usize) -> SourceType {
    SourceType { name: b"byte".to_vec(), dim: Dim::Fixed(len), actor_state: None }
}

fn lower(ty: &SourceType) -> SilType {
    if actor_handle(ty) || address(ty) {
        return SilType { base: b"byte".to_vec(), builtin: true, inner: Dim::Fixed(32), outer: ty.dim };
    }
    let builtin = same_bytes(&ty.name, b"int")
        || same_bytes(&ty.name, b"temporal")
        || same_bytes(&ty.name, b"bool")
        || same_bytes(&ty.name, b"byte")
        || same_bytes(&ty.name, b"string")
        || same_bytes(&ty.name, b"pubkey")
        || same_bytes(&ty.name, b"sig")
        || same_bytes(&ty.name, b"datasig");
    SilType { base: ty.name.to_vec(), builtin, inner: ty.dim, outer: Dim::Scalar }
}

fn actor_handle(ty: &SourceType) -> bool {
    same_bytes(&ty.name, b"actor_type") && matches!(ty.dim, Dim::Scalar) && ty.actor_state.is_some()
}

fn address(ty: &SourceType) -> bool {
    same_bytes(&ty.name, b"cov_id") || same_bytes(&ty.name, b"p2sh")
}

fn layout_spelling(ty: &SourceType) -> Vec<u8> {
    if actor_handle(ty) || (matches!(ty.dim, Dim::Scalar) && address(ty)) {
        return b"byte[32]".to_vec();
    }
    let mut name = ty.name.to_vec();
    match ty.dim {
        Dim::Scalar => {}
        Dim::Dynamic => name.extend_from_slice(b"[]"),
        Dim::Fixed(value) => {
            name.push(b'[');
            append_decimal(&mut name, value);
            name.push(b']');
        }
    }
    name
}

fn append_decimal(name: &mut Vec<u8>, mut value: usize) {
    let mut divisor = 1;
    while value / divisor >= 10 {
        divisor *= 10;
    }
    while divisor > 0 {
        name.push(b'0' + (value / divisor) as u8);
        value %= divisor;
        divisor /= 10;
    }
}

fn generated_fields(source: &Source) -> Option<Vec<Generated>> {
    let own = own_family(&source.families, &source.actor);
    let direct = direct_templates(source, own);
    let Some(mut fields) = add_digests(source, own, direct) else { return None };
    if let Some(index) = own {
        let family = &source.families[index];
        let Some(len) = family.table.len().checked_mul(32) else { return None };
        fields = add_family_templates(family, fields);
        fields.push(Generated { role: Role::Table(index), name: generated(&family.stem, b"_routes"), len });
    }
    Some(fields)
}

fn direct_templates(source: &Source, own: Option<usize>) -> Vec<Generated> {
    let mut fields = Vec::new();
    let mut i = 0;
    while i < source.leaves.len() {
        if let Leaf::Actor(actor) = &source.leaves[i] {
            let in_own = match own {
                Some(index) => contains_actor(&source.families[index].members, &actor.name),
                None => false,
            };
            if !in_own {
                fields.push(template(actor));
            }
        }
        i += 1;
    }
    fields
}

fn add_digests(source: &Source, own: Option<usize>, mut fields: Vec<Generated>) -> Option<Vec<Generated>> {
    let mut i = 0;
    while i < source.leaves.len() {
        match digest_field(source, own, i) {
            Ok(Some(field)) => fields.push(field),
            Ok(None) => {}
            Err(()) => return None,
        }
        i += 1;
    }
    Some(fields)
}

fn digest_field(source: &Source, own: Option<usize>, i: usize) -> Result<Option<Generated>, ()> {
    let Leaf::Family(id) = &source.leaves[i] else { return Ok(None) };
    let Some(index) = by_family(&source.families, id) else { return Err(()) };
    if matches!(own, Some(owner) if owner == index) {
        return Ok(None);
    }
    Ok(Some(Generated { role: Role::Digest(id.to_vec()), name: generated(&source.families[index].stem, b"_routes_digest"), len: 32 }))
}

fn add_family_templates(family: &Family, mut fields: Vec<Generated>) -> Vec<Generated> {
    let mut i = 0;
    while i < family.members.len() {
        if let Some(field) = family_template(family, i) {
            fields.push(field);
        }
        i += 1;
    }
    fields
}

fn family_template(family: &Family, i: usize) -> Option<Generated> {
    let actor = &family.members[i];
    if contains_name(&family.table, &actor.name) { None } else { Some(template(actor)) }
}

fn template(actor: &Actor) -> Generated {
    Generated { role: Role::Template(actor.name.to_vec()), name: generated(&actor.stem, b"_template"), len: 32 }
}

fn contains_name(names: &[Vec<u8>], name: &[u8]) -> bool {
    let mut i = 0;
    while i < names.len() {
        if same_bytes(&names[i], name) {
            return true;
        }
        i += 1;
    }
    false
}

fn contains_actor(actors: &[Actor], name: &[u8]) -> bool {
    let mut i = 0;
    while i < actors.len() {
        if same_bytes(&actors[i].name, name) {
            return true;
        }
        i += 1;
    }
    false
}

fn own_family(families: &[Family], actor: &[u8]) -> Option<usize> {
    let mut i = 0;
    while i < families.len() {
        if contains_actor(&families[i].members, actor) {
            return Some(i);
        }
        i += 1;
    }
    None
}

fn by_family(families: &[Family], id: &[u8]) -> Option<usize> {
    let mut i = 0;
    while i < families.len() {
        if same_bytes(&families[i].id, id) {
            return Some(i);
        }
        i += 1;
    }
    None
}
