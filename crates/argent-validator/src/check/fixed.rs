//! Validate embedded in-app scripts against the completed bytecode. Derive
//! consume obligations from source declarations and their resolved targets.

use alloc::vec::Vec;

use super::{Contracts, Model, fixed_stem};
use crate::ast::{COV, Program, Sil, Ty, binding, bytes, generated, named, preserves};

pub struct ArtifactContract<'a> {
    pub bytecode: &'a [u8],
    pub runtime_fields: usize,
    pub state_span_len: usize,
}

pub trait Products {
    /// UTF-8 bytes of the selected artifact name.
    fn name_bytes<'a>(&self, name: &'a str) -> &'a [u8];

    fn artifact_contract(&self, name: &str) -> Option<ArtifactContract<'_>>;

    /// Consensus encoding, including the version bytes observed by the VM.
    fn versioned_p2sh(&self, bytecode: &[u8]) -> Vec<u8>;
}

pub enum Error<E> {
    Lookup(E),
    MissingDeclaration,
    Constant { owner: usize, target: usize },
    Binding { owner: usize, entry: usize, consume: usize },
}

struct Actor<Id> {
    id: Id,
    constant: Vec<u8>,
    local: Vec<u8>,
}

#[derive(Clone, Copy)]
struct Verified {
    owner: usize,
    target: usize,
    ty: Ty,
}

pub fn check<A, M>(
    a: &A,
    model: &M,
    compiled: &impl Contracts<A::Contract, M::Id, M::Error>,
    products: &impl Products,
) -> Result<(), Error<M::Error>>
where
    A: Program,
    M: Model<Entry = A::Entry>,
{
    let targets = read_actors(model, products)?;
    // Tag each verified slot with the current contract's ordinal so the
    // table can be reused without clearing every slot for every contract.
    let mut verified = empty_verified(targets.len());
    let mut i = 0;
    while i < targets.len() {
        match check_actor(a, model, compiled, products, &targets, i, &mut verified) {
            Ok(()) => {}
            Err(error) => return Err(error),
        }
        i += 1;
    }
    Ok(())
}

fn read_actors<M: Model>(model: &M, products: &impl Products) -> Result<Vec<Actor<M::Id>>, Error<M::Error>> {
    let count = model.app().actor_count;
    let mut actors = Vec::with_capacity(count);
    let mut i = 0;
    while i < count {
        let Some((id, name)) = model.actor(i) else { return Err(Error::MissingDeclaration) };
        let stem = fixed_stem(model, products.name_bytes(name));
        actors.push(Actor { id, constant: generated(&stem, b"_fixed_spk_const"), local: generated(&stem, b"_fixed_spk") });
        i += 1;
    }
    Ok(actors)
}

fn empty_verified(count: usize) -> Vec<Option<Verified>> {
    let mut verified = Vec::with_capacity(count);
    let mut i = 0;
    while i < count {
        verified.push(None);
        i += 1;
    }
    verified
}

fn check_actor<A, M>(
    a: &A,
    model: &M,
    compiled: &impl Contracts<A::Contract, M::Id, M::Error>,
    products: &impl Products,
    targets: &[Actor<M::Id>],
    owner: usize,
    verified: &mut [Option<Verified>],
) -> Result<(), Error<M::Error>>
where
    A: Program,
    M: Model<Entry = A::Entry>,
{
    let actor = &targets[owner];
    let contract = match compiled.contract(actor.id) {
        Ok(contract) => contract,
        Err(error) => return Err(Error::Lookup(error)),
    };
    check_constants(a, model, products, contract, owner, targets, verified)?;
    check_entries(a, model, contract, owner, targets, verified)
}

fn check_constants<A, M>(
    a: &A,
    model: &M,
    products: &impl Products,
    contract: &A::Contract,
    owner: usize,
    targets: &[Actor<M::Id>],
    verified: &mut [Option<Verified>],
) -> Result<(), Error<M::Error>>
where
    A: Program,
    M: Model,
{
    let count = a.constants_len(contract);
    let mut ordinal = 0;
    while ordinal < count {
        let Some((constant, ty, value)) = a.constant(contract, ordinal) else { return Err(Error::MissingDeclaration) };
        // Check constants used solely for outputs or dispatch as well. Linked
        // scripts have distinct names and are outside this compilation.
        if let Some(target) = by_constant(targets, constant) {
            let actor = &targets[target];
            let Some(slot) = by_id(targets, actor.id) else { return Err(Error::MissingDeclaration) };
            let Some((_, name)) = model.actor(target) else { return Err(Error::MissingDeclaration) };
            if !valid_constant(a, products, name, ty, value) || verified_at(verified, slot, owner).is_some() {
                return Err(Error::Constant { owner, target });
            }
            verified[slot] = Some(Verified { owner, target, ty });
        }
        ordinal += 1;
    }
    Ok(())
}

fn verified_at(verified: &[Option<Verified>], slot: usize, owner: usize) -> Option<Verified> {
    let record = verified[slot];
    let Some(record) = record else { return None };
    if record.owner == owner { Some(record) } else { None }
}

fn check_entries<A, M>(
    a: &A,
    model: &M,
    contract: &A::Contract,
    owner: usize,
    targets: &[Actor<M::Id>],
    verified: &[Option<Verified>],
) -> Result<(), Error<M::Error>>
where
    A: Program,
    M: Model<Entry = A::Entry>,
{
    let entries = match model.entries(targets[owner].id) {
        Ok(entries) => entries,
        Err(error) => return Err(Error::Lookup(error)),
    };
    let mut i = 0;
    while i < entries.len() {
        match check_entry(a, model, contract, owner, targets, verified, (i, &entries[i])) {
            Ok(()) => {}
            Err(error) => return Err(error),
        }
        i += 1;
    }
    Ok(())
}

fn check_entry<A, M>(
    a: &A,
    model: &M,
    contract: &A::Contract,
    owner: usize,
    targets: &[Actor<M::Id>],
    verified: &[Option<Verified>],
    (entry_index, entry): (usize, &A::Entry),
) -> Result<(), Error<M::Error>>
where
    A: Program,
    M: Model<Entry = A::Entry>,
{
    let actor = &targets[owner];
    let entry_name = a.entry_name(entry);
    let mut consume = 0;
    while consume < a.inputs(entry).len() {
        let error = Error::Binding { owner, entry: entry_index, consume };
        let Some(peer) = model.consume_target(actor.id, entry_index, consume) else { return Err(error) };
        let needed = match needs_fixed_script(model, actor.id, peer) {
            Ok(needed) => needed,
            Err(error) => return Err(Error::Lookup(error)),
        };
        if needed {
            let Some(slot) = by_id(targets, peer) else { return Err(error) };
            let Some(binding) = verified_at(verified, slot, owner) else { return Err(error) };
            let target = &targets[binding.target];
            if !valid_binding(a, contract, entry_name, &target.constant, &target.local, binding.ty) {
                return Err(error);
            }
        }
        consume += 1;
    }
    Ok(())
}

// A fixed reference must resolve within this app. Search from the end so
// identical generated names have the same precedence as the compiler map.
fn by_constant<Id>(actors: &[Actor<Id>], name: &[u8]) -> Option<usize> {
    let mut i = actors.len();
    while i > 0 {
        i -= 1;
        if name == &*actors[i].constant {
            return Some(i);
        }
    }
    None
}

fn by_id<Id: Copy + Eq>(actors: &[Actor<Id>], id: Id) -> Option<usize> {
    let mut i = 0;
    while i < actors.len() {
        if actors[i].id == id {
            return Some(i);
        }
        i += 1;
    }
    None
}

fn needs_fixed_script<M: Model>(model: &M, owner: M::Id, peer: M::Id) -> Result<bool, M::Error> {
    // Self-consumes use the active input directly. Stateful peers have no
    // single fixed script.
    if peer == owner {
        return Ok(false);
    }
    Ok(model.physical_fields(peer)? == 0)
}

fn valid_constant<A: Program>(a: &A, products: &impl Products, target: &str, ty: Ty, value: &A::E) -> bool {
    let Some(compiled) = products.artifact_contract(target) else { return false };
    if compiled.runtime_fields != 0 || compiled.state_span_len != 0 {
        return false;
    }
    let expected = products.versioned_p2sh(compiled.bytecode);
    constant_matches(a, ty, value, &expected)
}

fn constant_matches<A: Sil>(a: &A, ty: Ty, value: &A::E, expected: &[u8]) -> bool {
    let Ty::FixedBytes(size) = ty else { return false };
    if size != expected.len() {
        return false;
    }
    let Some(actual) = bytes(a, value) else { return false };
    &*actual == expected
}

fn find_entrypoint<'a, A: Program>(a: &A, contract: &'a A::Contract, name: &[u8]) -> Option<&'a A::Func> {
    let functions = a.funcs(contract);
    let Some(index) = entrypoint_index(a, functions, name) else { return None };
    Some(&functions[index])
}

fn entrypoint_index<A: Program>(a: &A, functions: &[A::Func], name: &[u8]) -> Option<usize> {
    let mut i = 0;
    while i < functions.len() {
        let function = &functions[i];
        if a.entrypoint(function) && a.func_name(function) == name {
            return Some(i);
        }
        i += 1;
    }
    None
}

fn valid_binding<A: Program>(a: &A, contract: &A::Contract, entry_name: &[u8], constant: &[u8], local: &[u8], ty: Ty) -> bool {
    let Some(function) = find_entrypoint(a, contract, entry_name) else { return false };
    let body = a.body(function);
    let Some((position, value)) = binding(a, body, local, ty) else { return false };
    let Some((inputs, _)) = binding(a, body, COV, Ty::FixedBytes(32)) else { return false };
    position < inputs
        && named(a, value, constant)
        && contract_params_unshadowed(a, contract, local, constant)
        && function_params_unshadowed(a, function, local, constant)
        && fields_unshadowed(a, contract, local, constant)
        && body_preserves(a, body, constant)
}

fn unshadowed(name: &[u8], local: &[u8], constant: &[u8]) -> bool {
    name != local && name != constant
}

fn contract_params_unshadowed<A: Program>(a: &A, contract: &A::Contract, local: &[u8], constant: &[u8]) -> bool {
    let len = a.contract_params_len(contract);
    let mut i = 0;
    while i < len {
        let Some(name) = a.contract_param(contract, i) else { return false };
        if !unshadowed(name, local, constant) {
            return false;
        }
        i += 1;
    }
    true
}

fn function_params_unshadowed<A: Program>(a: &A, function: &A::Func, local: &[u8], constant: &[u8]) -> bool {
    let len = a.params_len(function);
    let mut i = 0;
    while i < len {
        let Some((name, _)) = a.param(function, i) else { return false };
        if !unshadowed(name, local, constant) {
            return false;
        }
        i += 1;
    }
    true
}

fn fields_unshadowed<A: Program>(a: &A, contract: &A::Contract, local: &[u8], constant: &[u8]) -> bool {
    let len = a.fields_len(contract);
    let mut i = 0;
    while i < len {
        let Some(name) = a.field(contract, i) else { return false };
        if !unshadowed(name, local, constant) {
            return false;
        }
        i += 1;
    }
    true
}

fn body_preserves<A: Sil>(a: &A, body: &[A::S], constant: &[u8]) -> bool {
    let mut i = 0;
    while i < body.len() {
        if !preserves(a, &body[i], constant) {
            return false;
        }
        i += 1;
    }
    true
}
