//! Entry point for translation validation. Start with [program] and [actor].
//! The compiler supplies borrowed nodes, resolver lookups and generated spellings.
//! This module decides which obligations apply and which syntax discharges them.

use crate::ast::Bounds;
use alloc::vec::Vec;

pub mod access;
pub mod backend;
pub mod bind;
pub mod body;
pub mod bus;
pub mod codec;
pub mod complete;
pub mod constants;
pub mod coverage;
pub mod current;
pub mod delegate;
pub mod destinations;
pub mod evidence;
pub mod expression;
pub mod fixed;
pub mod frames;
pub mod functions;
pub mod groups;
pub mod helpers;
mod identity;
pub mod interactions;
pub mod inventory;
pub mod leader;
pub mod linked;
pub mod matching;
pub mod mixed;
pub mod observe;
pub mod outputs;
pub mod peers;
pub mod prefix;
pub mod prelude;
pub mod roles;
pub mod routes;
pub mod rule5;
pub mod schema;
pub mod shell;
pub mod signature;
pub mod spawn;
pub mod structs;
pub mod successor;
pub mod terms;
pub mod transition;
pub mod transport;
pub mod values;
pub mod witness;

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
    fn actor_name(&self, actor: Self::Id) -> Option<&[u8]>;
    fn display_name(&self, actor: Self::Id) -> Option<&[u8]>;
    /// Source name and number of implemented interfaces, before planning.
    fn declaration(&self, actor: Self::Id) -> Result<(&[u8], usize), Self::Error>;
    fn entries(&self, actor: Self::Id) -> Result<&[Self::Entry], Self::Error>;
    fn resolved(&self, actor: Self::Id, index: usize) -> Result<&Self::EntryModel, Self::Error>;
    fn entry_id(&self, entry: &Self::EntryModel) -> (Self::Id, usize);
    fn consume_target(&self, owner: Self::Id, entry: usize, consume: usize) -> Option<Self::Id>;
    fn physical_fields(&self, actor: Self::Id) -> Result<usize, Self::Error>;
    fn actor_suffix(&self, name: &[u8]) -> Vec<u8>;

    // Planner outputs. Compare against source bindings before using either.
    fn has_bus(&self) -> bool;
    fn delegate(&self, actor: Self::Id, index: usize) -> Option<(&[u8], &[u8])>;
}

/// All three checks of fixed scripts use the same naming convention. Imported
/// names length-prefix the app component to preserve the namespace boundary.
fn fixed_stem(model: &impl Model, name: &[u8]) -> Vec<u8> {
    let mut app_len = 0;
    while app_len + 1 < name.len() && (name[app_len] != b':' || name[app_len + 1] != b':') {
        app_len += 1;
    }
    if app_len + 1 >= name.len() {
        return model.actor_suffix(name);
    }

    let mut stem = Vec::new();
    let mut place = 1;
    while app_len / place >= 10 {
        place *= 10;
    }
    while place != 0 {
        stem.push(b'0' + ((app_len / place) % 10) as u8);
        place /= 10;
    }
    stem.push(b'_');
    let mut i = 0;
    while i < app_len {
        stem.push(name[i]);
        i += 1;
    }
    stem.push(b'_');
    let mut i = app_len + 2;
    while i < name.len() {
        stem.push(name[i]);
        i += 1;
    }
    stem
}

pub enum Error<Id, E> {
    Lookup(E),
    App(&'static str),
    Role(roles::Issue<E>),
    Actor(Id, &'static str),
    Entry(Id, usize, &'static str),
}

/// Lookup a retained contract by the declaration ID chosen by the validator.
pub trait Contracts<C, Id, E> {
    fn contract(&self, id: Id) -> Result<&C, E>;
}

/// Reconstruct leader roles and dispatch requirements from declarations, then
/// check the retained contract of every actor in the selected application.
pub fn program<A, M>(a: &A, model: &M, compiled: &impl Contracts<A::Contract, M::Id, M::Error>) -> Result<(), Error<M::Id, M::Error>>
where
    A: successor::Syntax,
    M: bus::Dispatch<Auth = A::Auth, Entry = A::Entry>,
    M::EntryModel: Bounds + successor::ResolvedRoutes<A::Route, Actor = M::Id>,
{
    if let Err(error) = roles::check(a, model) {
        return Err(Error::Role(error));
    }
    let count = model.app().actor_count;
    let mut index = 0;
    while index < count {
        let Some((id, _)) = model.actor(index) else {
            return Err(Error::App("missing selected actor"));
        };
        let sil = match compiled.contract(id) {
            Ok(sil) => sil,
            Err(e) => return Err(Error::Lookup(e)),
        };
        match actor(a, model, id, sil) {
            Ok(()) => index += 1,
            Err(e) => return Err(e),
        }
    }
    Ok(())
}

/// Match every entry before running the full set of per-entry checks. The
/// caller of this helper must first check the program-wide roles in [program].
pub fn actor<A, M>(a: &A, model: &M, id: M::Id, sil: &A::Contract) -> Result<(), Error<M::Id, M::Error>>
where
    A: successor::Syntax,
    M: bus::Dispatch<Auth = A::Auth, Entry = A::Entry>,
    M::EntryModel: Bounds + successor::ResolvedRoutes<A::Route, Actor = M::Id>,
{
    let entries = match model.entries(id) {
        Ok(v) => v,
        Err(e) => return Err(Error::Lookup(e)),
    };
    let Some(display) = model.display_name(id) else {
        return Err(Error::Actor(id, "missing contract name"));
    };
    if display != a.contract_name(sil) || entries.len() != matching::count(a, sil) {
        return Err(Error::Actor(id, "contract or entry count mismatch"));
    }
    let mut i = 0;
    while i < entries.len() {
        match check_entry(a, model, id, entries, i, sil) {
            Ok(()) => i += 1,
            Err(e) => return Err(e),
        }
    }
    Ok(())
}

fn check_entry<A, M>(
    a: &A,
    model: &M,
    id: M::Id,
    entries: &[A::Entry],
    index: usize,
    sil: &A::Contract,
) -> Result<(), Error<M::Id, M::Error>>
where
    A: successor::Syntax,
    M: bus::Dispatch<Auth = A::Auth, Entry = A::Entry>,
    M::EntryModel: Bounds + successor::ResolvedRoutes<A::Route, Actor = M::Id>,
{
    let entry = &entries[index];
    let entry_name = a.entry_name(entry);
    let Some(position) = matching::unique(a, sil, entry_name) else {
        return Err(Error::Entry(id, index, "expected exactly one matching Sil entry"));
    };
    let target = &a.funcs(sil)[position];
    let resolved = match model.resolved(id, index) {
        Ok(r) => r,
        Err(e) => return Err(Error::Lookup(e)),
    };
    let (owner, slot) = model.entry_id(resolved);
    if owner != id || slot != index {
        return Err(Error::Entry(id, index, "wrong resolved entry"));
    }
    let Some(authored) = model.authored(resolved) else {
        return Err(Error::Entry(id, index, "missing authored body"));
    };
    if !bus::check(a, model, resolved, authored, target) {
        return Err(Error::Entry(id, index, "could not establish the first dispatch push or selector"));
    }
    if successor::check(a, model, resolved, authored, sil, target).is_none() {
        return Err(Error::Entry(id, index, "could not establish direct successor script or template check (Rule 4)"));
    }
    if !expression::check(a, entry, authored, target, model.has_bus()) {
        return Err(Error::Entry(id, index, "could not preserve parameter slots or leading requirements"));
    }
    if !peers::check(a, model, entry, resolved, target) {
        return Err(Error::Entry(id, index, "could not establish peer slots or actor checks (Rules 1, 3)"));
    }
    if !groups::check(a, entry, resolved, entries, model.delegate(id, 0).is_some(), target) {
        return Err(Error::Entry(id, index, "could not establish covenant input position or fixed group size (Rules 3 and 6)"));
    }
    if !delegate::check(a, model, entry, resolved, target) {
        return Err(Error::Entry(id, index, "could not establish delegate position and output exclusion (Rule 2)"));
    }
    if !outputs::check(a, entry, resolved, target) {
        return Err(Error::Entry(id, index, "could not establish authorized output count (Rule 4)"));
    }
    if !rule5::check(a, entry, a.body(target)) {
        return Err(Error::Entry(id, index, "could not establish continuation closure (Rule 5)"));
    }
    Ok(())
}
