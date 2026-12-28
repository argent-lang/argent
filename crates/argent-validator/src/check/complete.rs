//! Match each selected entry to its retained function and consume its entire body.

use alloc::vec::Vec;

use crate::ast::{Bounds, body_reaches_next};

use super::{
    Contracts, Error, access, bind, body, bus, codec, current, functions, leader, matching, observe, prefix, prelude, spawn,
    transition,
    values::{Names, Scope, Values},
};

pub struct Prelude {
    pub templates: prelude::TemplatePlan,
    pub current: current::Current,
    pub observations: Vec<observe::Group>,
    pub witnesses: Vec<prelude::ExpansionWitness>,
}

pub struct Body<A, V, T, B, C, Q, K> {
    pub readers: body::Readers<A, V, T, B, C, Q>,
    pub key: K,
    pub environment: access::Environment,
}

/// Source declarations, resolved layouts and witness claims. Each lookup is
/// keyed by the actor or entry already selected by the checker.
pub trait Facts<Id, D, E, B> {
    fn families(&self) -> &[prelude::Family];
    fn expansions(&self, id: Id) -> Result<Vec<prelude::Expansion>, E>;
    fn prelude(&self, entry: &D) -> Result<Prelude, E>;
    fn body(&self, entry: &D) -> Result<B, E>;
}

pub struct Readers<A, C, O, S> {
    pub syntax: A,
    pub current: C,
    pub observe: O,
    pub spawn: S,
}

pub fn check<A, C, O, S, M, H, V, T, B, L, Q>(
    readers: &Readers<A, C, O, S>,
    model: &M,
    compiled: &impl Contracts<A::Contract, M::Id, M::Error>,
    facts: &impl Facts<M::Id, M::EntryModel, M::Error, Body<H, V, T, B, L, Q, M::Key>>,
) -> Result<(), Error<M::Id, M::Error>>
where
    A: prelude::Syntax + leader::ForeignOutputs<A::Entry>,
    C: current::Syntax<S = A::S, E = A::E>,
    O: observe::Syntax<S = A::S, E = A::E>,
    S: spawn::Syntax<S = A::S, E = A::E, Entry = A::Entry>,
    M: bus::Dispatch<Entry = A::Entry, Auth = A::Auth> + Names,
    M::EntryModel: Bounds + spawn::Bounds,
    H: functions::Syntax<S = A::S, E = A::E, Func = A::Func>,
    V: Values<S = A::S, E = A::E>,
    T: transition::Syntax<S = A::S, E = A::E>,
    B: bind::Syntax<S = A::S, E = A::E>,
    L: codec::Syntax<S = A::S, E = A::E, Func = A::Func>,
    Q: body::Source<A::S, A::E, Authored = M::Auth>,
{
    let count = model.app().actor_count;
    let mut index = 0;
    while index < count {
        let Some((id, _)) = model.actor(index) else { return Err(Error::App("missing selected actor")) };
        let contract = match compiled.contract(id) {
            Ok(contract) => contract,
            Err(error) => return Err(Error::Lookup(error)),
        };
        match actor(readers, model, id, contract, facts) {
            Ok(()) => index += 1,
            Err(error) => return Err(error),
        }
    }
    Ok(())
}

pub fn actor<A, C, O, S, M, H, V, T, B, L, Q>(
    readers: &Readers<A, C, O, S>,
    model: &M,
    id: M::Id,
    contract: &A::Contract,
    facts: &impl Facts<M::Id, M::EntryModel, M::Error, Body<H, V, T, B, L, Q, M::Key>>,
) -> Result<(), Error<M::Id, M::Error>>
where
    A: prelude::Syntax + leader::ForeignOutputs<A::Entry>,
    C: current::Syntax<S = A::S, E = A::E>,
    O: observe::Syntax<S = A::S, E = A::E>,
    S: spawn::Syntax<S = A::S, E = A::E, Entry = A::Entry>,
    M: bus::Dispatch<Entry = A::Entry, Auth = A::Auth> + Names,
    M::EntryModel: Bounds + spawn::Bounds,
    H: functions::Syntax<S = A::S, E = A::E, Func = A::Func>,
    V: Values<S = A::S, E = A::E>,
    T: transition::Syntax<S = A::S, E = A::E>,
    B: bind::Syntax<S = A::S, E = A::E>,
    L: codec::Syntax<S = A::S, E = A::E, Func = A::Func>,
    Q: body::Source<A::S, A::E, Authored = M::Auth>,
{
    let entries = match model.entries(id) {
        Ok(entries) => entries,
        Err(error) => return Err(Error::Lookup(error)),
    };
    let expansions = match facts.expansions(id) {
        Ok(expansions) => expansions,
        Err(error) => return Err(Error::Lookup(error)),
    };
    let families = facts.families();
    let mut index = 0;
    while index < entries.len() {
        match entry(readers, model, (id, index), &entries[index], contract, facts, families, &expansions) {
            Ok(()) => index += 1,
            Err(error) => return Err(error),
        }
    }
    Ok(())
}

#[allow(clippy::too_many_arguments, reason = "Keep checker inputs independently borrowed for extraction")]
fn entry<A, C, O, S, M, H, V, T, B, L, Q>(
    readers: &Readers<A, C, O, S>,
    model: &M,
    (id, index): (M::Id, usize),
    declaration: &A::Entry,
    contract: &A::Contract,
    facts: &impl Facts<M::Id, M::EntryModel, M::Error, Body<H, V, T, B, L, Q, M::Key>>,
    families: &[prelude::Family],
    expansions: &[prelude::Expansion],
) -> Result<(), Error<M::Id, M::Error>>
where
    A: prelude::Syntax + leader::ForeignOutputs<A::Entry>,
    C: current::Syntax<S = A::S, E = A::E>,
    O: observe::Syntax<S = A::S, E = A::E>,
    S: spawn::Syntax<S = A::S, E = A::E, Entry = A::Entry>,
    M: bus::Dispatch<Entry = A::Entry, Auth = A::Auth> + Names,
    M::EntryModel: Bounds + spawn::Bounds,
    H: functions::Syntax<S = A::S, E = A::E, Func = A::Func>,
    V: Values<S = A::S, E = A::E>,
    T: transition::Syntax<S = A::S, E = A::E>,
    B: bind::Syntax<S = A::S, E = A::E>,
    L: codec::Syntax<S = A::S, E = A::E, Func = A::Func>,
    Q: body::Source<A::S, A::E, Authored = M::Auth>,
{
    let a = &readers.syntax;
    let Some(position) = matching::unique(a, contract, a.entry_name(declaration)) else {
        return Err(Error::Entry(id, index, "expected exactly one matching Sil entry"));
    };
    let target = &a.funcs(contract)[position];
    let resolved = match model.resolved(id, index) {
        Ok(resolved) => resolved,
        Err(error) => return Err(Error::Lookup(error)),
    };
    let (owner, slot) = model.entry_id(resolved);
    if owner != id || slot != index {
        return Err(Error::Entry(id, index, "wrong resolved entry"));
    }
    let Some(source) = model.authored(resolved) else { return Err(Error::Entry(id, index, "missing authored body")) };
    let prelude = match facts.prelude(resolved) {
        Ok(prelude) => prelude,
        Err(error) => return Err(Error::Lookup(error)),
    };
    let plan = prefix::Plan {
        families,
        templates: &prelude.templates,
        current: &prelude.current,
        observations: &prelude.observations,
        expansions,
        witnesses: &prelude.witnesses,
    };
    let start = match prefix::check(a, &readers.current, &readers.observe, &readers.spawn, model, resolved, target, contract, &plan) {
        Ok(start) => start,
        Err(error) => return Err(error),
    };
    let body = match facts.body(resolved) {
        Ok(body) => body,
        Err(error) => return Err(Error::Lookup(error)),
    };
    let mut scope = Scope::entry(body.environment);
    if !body::check(&body.readers, model, body.key, &mut scope, source, target, start) {
        return Err(Error::Entry(id, index, "authored entry body differs from retained Sil"));
    }
    if !body::terminal(&body.readers.source, a.emits(declaration), prelude.current.outputs.len(), source) {
        return Err(Error::Entry(id, index, "terminal become routes do not cover declared current outputs"));
    }
    if !body_reaches_next(a, a.body(target), None) {
        return Err(Error::Entry(id, index, "retained Sil entry body contains a return"));
    }
    Ok(())
}
