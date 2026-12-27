//! Entry point for translation validation. Start with [program] and [actor].
//! The compiler supplies borrowed nodes, resolver lookups and generated spellings.
//! This module decides which obligations apply and which syntax discharges them.

use crate::ast::{Bounds, Kind};
use alloc::{collections::BTreeMap, string::ToString, vec::Vec};

pub mod bus;
pub mod coverage;
pub mod delegate;
pub mod expression;
pub mod fixed;
pub mod frames;
pub mod groups;
mod identity;
pub mod mixed;
pub mod outputs;
pub mod peers;
pub mod routes;
pub mod rule5;
pub mod successor;

#[derive(PartialEq, Eq)]
pub struct App<'a> {
    pub name: &'a [u8],
    pub open_lineage: bool,
    pub actor_count: usize,
}

/// Selected declarations in app order, with their bindings and physical layout.
/// Indices refer to the original declaration order, including all delegates.
pub trait Model {
    type Id: Copy + Ord;
    type Error;
    type Entry;
    type EntryModel;
    fn app(&self) -> App<'_>;
    fn actor(&self, index: usize) -> Option<(Self::Id, &str)>;
    fn actor_name(&self, actor: Self::Id) -> Option<&str>;
    fn display_name(&self, actor: Self::Id) -> Option<&[u8]>;
    /// Source name and number of implemented interfaces, before planning.
    fn declaration(&self, actor: Self::Id) -> Result<(&str, usize), Self::Error>;
    fn entries(&self, actor: Self::Id) -> Result<&[Self::Entry], Self::Error>;
    fn resolved(&self, actor: Self::Id, index: usize) -> Result<&Self::EntryModel, Self::Error>;
    fn entry_id(&self, entry: &Self::EntryModel) -> (Self::Id, usize);
    fn consume_target(&self, owner: Self::Id, entry: usize, consume: usize) -> Option<Self::Id>;
    fn physical_fields(&self, actor: Self::Id) -> Result<usize, Self::Error>;
    fn actor_suffix(&self, name: &str) -> Vec<u8>;

    // Planner outputs. Compare against source bindings before using either.
    fn has_bus(&self) -> bool;
    fn delegate(&self, actor: Self::Id, index: usize) -> Option<(&[u8], &[u8])>;
}

/// All three checks of fixed scripts use the same naming convention. Imported
/// names length-prefix the app component to preserve the namespace boundary.
fn fixed_stem(model: &impl Model, name: &str) -> Vec<u8> {
    let Some((app, actor)) = name.split_once("::") else { return model.actor_suffix(name) };
    let mut stem = app.len().to_string().into_bytes();
    stem.push(b'_');
    stem.extend_from_slice(app.as_bytes());
    stem.push(b'_');
    stem.extend_from_slice(actor.as_bytes());
    stem
}

pub enum Error<'a, E> {
    Lookup(E),
    App(&'static str),
    Actor(&'a str, &'static str),
    Entry(&'a str, &'a [u8], &'static str),
}

/// Reconstruct leader roles and dispatch requirements from declarations, then
/// check the retained contract of every actor in the selected application.
pub fn program<'m, 's, A, M>(
    a: &A,
    model: &'m M,
    contract: impl Fn(M::Id) -> Result<&'s A::Contract, M::Error>,
) -> Result<(), Error<'m, M::Error>>
where
    A: successor::Syntax,
    A::Contract: 's,
    A::Entry: 'm,
    M: bus::Dispatch<Auth = A::Auth, Entry = A::Entry>,
    M::EntryModel: Bounds + successor::ResolvedRoutes<A::Route, Actor = M::Id>,
{
    let mut leaders = BTreeMap::<_, Vec<(&[u8], &[u8])>>::new();
    let mut bus = false;
    let count = model.app().actor_count;
    for i in 0..count {
        let (id, _) = model.actor(i).ok_or(Error::App("missing selected actor"))?;
        let (name, interfaces) = model.declaration(id).map_err(Error::Lookup)?;
        bus |= interfaces != 0;
        for (index, entry) in model.entries(id).map_err(Error::Lookup)?.iter().enumerate() {
            if a.kind(entry) != Kind::Delegate {
                continue;
            }
            let Some(leader) = model.consume_target(id, index, 0).filter(|_| a.inputs(entry).len() == 1) else {
                return Err(Error::Entry(name, a.entry_name(entry), "expected one bound leader"));
            };
            leaders.entry(leader).or_default().push((name.as_bytes(), a.entry_name(entry)));
        }
    }
    if bus != model.has_bus() {
        return Err(Error::App("dispatch bus disagrees with implements clauses"));
    }
    for i in 0..count {
        let (id, name) = model.actor(i).ok_or(Error::App("missing selected actor"))?;
        let expected = leaders.remove(&id).unwrap_or_default();
        if expected.iter().enumerate().any(|(i, entry)| model.delegate(id, i) != Some(*entry))
            || model.delegate(id, expected.len()).is_some()
        {
            return Err(Error::Actor(name, "leader role disagrees with delegate bindings"));
        }
        actor(a, model, id, contract(id).map_err(Error::Lookup)?)?;
    }
    if !leaders.is_empty() {
        return Err(Error::App("delegate leader outside selected app"));
    }
    Ok(())
}

/// Match every entry before running the full set of per-entry checks. The
/// caller of this helper must first check the program-wide roles in [program].
pub fn actor<'m, A, M>(a: &A, model: &'m M, id: M::Id, sil: &A::Contract) -> Result<(), Error<'m, M::Error>>
where
    A: successor::Syntax,
    A::Entry: 'm,
    M: bus::Dispatch<Auth = A::Auth, Entry = A::Entry>,
    M::EntryModel: Bounds + successor::ResolvedRoutes<A::Route, Actor = M::Id>,
{
    let (name, _) = model.declaration(id).map_err(Error::Lookup)?;
    let entries = model.entries(id).map_err(Error::Lookup)?;
    let functions = || a.funcs(sil).iter().filter(|f| a.entrypoint(f));
    if model.display_name(id) != Some(a.contract_name(sil)) || entries.len() != functions().count() {
        return Err(Error::Actor(name, "contract or entry count mismatch"));
    }
    for (index, entry) in entries.iter().enumerate() {
        let error = |why| Error::Entry(name, a.entry_name(entry), why);
        let mut matches = functions().filter(|f| a.func_name(f) == a.entry_name(entry));
        let (Some(target), None) = (matches.next(), matches.next()) else {
            return Err(error("expected exactly one matching Sil entry"));
        };
        let resolved = model.resolved(id, index).map_err(Error::Lookup)?;
        if model.entry_id(resolved) != (id, index) {
            return Err(error("wrong resolved entry"));
        }
        let authored = model.authored(resolved).ok_or_else(|| error("missing authored body"))?;
        if !bus::check(a, model, resolved, authored, target) {
            return Err(error("could not establish the first dispatch push or selector"));
        }
        if successor::check(a, model, resolved, authored, sil, target).is_none() {
            return Err(error("could not establish direct successor script or template check (Rule 4)"));
        }
        if !expression::check(a, entry, authored, target, model.has_bus()) {
            return Err(error("could not preserve parameter slots or leading requirements"));
        }
        if !peers::check(a, model, entry, resolved, target) {
            return Err(error("could not establish peer slots or actor checks (Rules 1, 3)"));
        }
        if !groups::check(a, entry, resolved, entries, model.delegate(id, 0).is_some(), target) {
            return Err(error("could not establish covenant input position or fixed group size (Rules 3 and 6)"));
        }
        if !delegate::check(a, model, entry, resolved, target) {
            return Err(error("could not establish delegate position and output exclusion (Rule 2)"));
        }
        if !outputs::check(a, entry, resolved, target) {
            return Err(error("could not establish authorized output count (Rule 4)"));
        }
        if !rule5::check(a, entry, a.body(target)) {
            return Err(error("could not establish continuation closure (Rule 5)"));
        }
    }
    Ok(())
}
