//! Validate embedded in-app scripts against the completed bytecode. Derive
//! consume obligations from source declarations and their resolved targets.

use alloc::collections::BTreeMap;
use alloc::vec::Vec;

use super::{Model, fixed_stem};
use crate::ast::{COV, Program, Sil, Ty, binding, bytes, generated, named, preserves};

pub struct ArtifactContract<'a> {
    pub bytecode: &'a [u8],
    pub runtime_fields: usize,
    pub state_span_len: usize,
}

pub trait Products<A: Program, Id, E> {
    fn contract(&self, actor: Id) -> Result<&A::Contract, E>;
    fn artifact_contract(&self, name: &str) -> Option<ArtifactContract<'_>>;

    /// Consensus encoding, including the version bytes observed by the VM.
    fn versioned_p2sh(&self, bytecode: &[u8]) -> Vec<u8>;
}

pub enum Error<'a, E> {
    Lookup(E),
    MissingDeclaration,
    Constant { owner: &'a str, target: &'a str },
    Binding { owner: &'a str, entry: &'a [u8], consume: usize },
}

pub fn check<'a, A, M, P>(a: &A, model: &'a M, products: &P) -> Result<(), Error<'a, M::Error>>
where
    A: Program,
    A::Entry: 'a,
    M: Model<Entry = A::Entry>,
    P: Products<A, M::Id, M::Error>,
{
    let mut targets = BTreeMap::new();
    for index in 0..model.app().actor_count {
        let (id, name) = model.actor(index).ok_or(Error::MissingDeclaration)?;
        let stem = fixed_stem(model, name.as_bytes());
        targets.insert(generated(&stem, b"_fixed_spk_const"), (id, name, generated(&stem, b"_fixed_spk")));
    }

    for index in 0..model.app().actor_count {
        let (owner, name) = model.actor(index).ok_or(Error::MissingDeclaration)?;
        let contract = products.contract(owner).map_err(Error::Lookup)?;
        let mut verified = BTreeMap::new();
        // Check constants used solely for outputs or dispatch as well. Linked
        // scripts have distinct names and are outside this compilation.
        for ordinal in 0..a.constants_len(contract) {
            let (constant, ty, value) = a.constant(contract, ordinal).ok_or(Error::MissingDeclaration)?;
            let Some((id, target, local)) = targets.get(constant) else { continue };
            let error = || Error::Constant { owner: name, target };
            if !valid_constant(a, products, target, ty, value) || verified.insert(*id, (constant, local.as_slice(), ty)).is_some() {
                return Err(error());
            }
        }

        let entries = model.entries(owner).map_err(Error::Lookup)?;
        for (entry_index, entry) in entries.iter().enumerate() {
            let entry_name = a.entry_name(entry);
            for consume in 0..a.inputs(entry).len() {
                let error = || Error::Binding { owner: name, entry: entry_name, consume };
                let peer = model.consume_target(owner, entry_index, consume).ok_or_else(error)?;
                if !needs_fixed_script(model, owner, peer).map_err(Error::Lookup)? {
                    continue;
                }
                let &(constant, local, ty) = verified.get(&peer).ok_or_else(error)?;
                if !valid_binding(a, contract, entry_name, constant, local, ty) {
                    return Err(error());
                }
            }
        }
    }
    Ok(())
}

fn needs_fixed_script<M: Model>(model: &M, owner: M::Id, peer: M::Id) -> Result<bool, M::Error> {
    // Self-consumes use the active input directly. Stateful peers have no
    // single fixed script.
    if peer == owner {
        return Ok(false);
    }
    Ok(model.physical_fields(peer)? == 0)
}

fn valid_constant<A: Program, Id, E, P: Products<A, Id, E>>(a: &A, products: &P, target: &str, ty: Ty, value: &A::E) -> bool {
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
