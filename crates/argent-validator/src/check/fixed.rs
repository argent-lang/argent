//! Validate embedded in-app scripts against the completed bytecode. Derive
//! consume obligations from source declarations and their resolved targets.

use alloc::collections::BTreeMap;
use alloc::vec::Vec;

use super::{Model, fixed_stem};
use crate::ast::{COV, Program, Source, Ty, binding, bytes, generated, named, preserves};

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
    A: Program + Source,
    A::Entry: 'a,
    M: Model<Entry = A::Entry>,
    P: Products<A, M::Id, M::Error>,
{
    let mut targets = BTreeMap::new();
    for index in 0..model.app().actor_count {
        let (id, name) = model.actor(index).ok_or(Error::MissingDeclaration)?;
        let stem = fixed_stem(model, name);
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
            let compiled = products.artifact_contract(target).ok_or_else(error)?;
            if compiled.runtime_fields != 0 || compiled.state_span_len != 0 {
                return Err(error());
            }
            let expected = products.versioned_p2sh(compiled.bytecode);
            if ty != Ty::FixedBytes(expected.len())
                || bytes(a, value) != Some(expected)
                || verified.insert(*id, (constant, local.as_slice(), ty)).is_some()
            {
                return Err(error());
            }
        }

        let entries = model.entries(owner).map_err(Error::Lookup)?;
        for (entry_index, entry) in entries.iter().enumerate() {
            let entry_name = a.entry_name(entry);
            for consume in 0..a.inputs(entry).len() {
                let error = || Error::Binding { owner: name, entry: entry_name, consume };
                let peer = model.consume_target(owner, entry_index, consume).ok_or_else(error)?;
                // Self-consumes use the active input directly. Stateful peers
                // have no single fixed script.
                if peer == owner || model.physical_fields(peer).map_err(Error::Lookup)? != 0 {
                    continue;
                }
                let &(constant, local, ty) = verified.get(&peer).ok_or_else(error)?;
                let function = a.funcs(contract).iter().find(|f| a.entrypoint(f) && a.func_name(f) == entry_name).ok_or_else(error)?;
                if !valid_binding(a, contract, function, constant, local, ty) {
                    return Err(error());
                }
            }
        }
    }
    Ok(())
}

fn valid_binding<A: Program>(a: &A, contract: &A::Contract, function: &A::Func, constant: &[u8], local: &[u8], ty: Ty) -> bool {
    let body = a.body(function);
    let Some((position, value)) = binding(a, body, local, ty) else { return false };
    let Some((inputs, _)) = binding(a, body, COV, Ty::FixedBytes(32)) else { return false };
    let unshadowed = |name: Option<&[u8]>| name.is_some_and(|name| name != local && name != constant);
    position < inputs
        && named(a, value, constant)
        && (0..a.contract_params_len(contract)).all(|i| unshadowed(a.contract_param(contract, i)))
        && (0..a.params_len(function)).all(|i| unshadowed(a.param(function, i).map(|(name, _)| name)))
        && (0..a.fields_len(contract)).all(|i| unshadowed(a.field(contract, i)))
        && body.iter().all(|s| preserves(a, s, constant))
}
