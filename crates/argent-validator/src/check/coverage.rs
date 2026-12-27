//! Check that the artifact covers the source actors and entries used by the
//! frame check.

use crate::ast::{Kind, Source};

use super::{App, Model};

pub trait Artifact {
    type Actor;

    fn app(&self) -> App<'_>;
    fn actor(&self, name: &str) -> Option<&Self::Actor>;
    fn entries_len(&self, actor: &Self::Actor) -> usize;
    fn entry_kind(&self, actor: &Self::Actor, name: &[u8]) -> Option<Kind>;
    fn delegate<'a>(&self, actor: &'a Self::Actor, index: usize) -> Option<(&'a [u8], &'a [u8])>;
}

pub enum Error<'a, E> {
    Lookup(E),
    App,
    MissingActor(&'a str),
    EntryCount(&'a str),
    DelegateList(&'a str),
    Entry(&'a str, &'a [u8]),
}

pub fn check<'a, A: Source, M: Model<Entry = A::Entry>, T: Artifact>(
    a: &A,
    model: &'a M,
    artifact: &T,
) -> Result<(), Error<'a, M::Error>>
where
    A::Entry: 'a,
{
    if artifact.app() != model.app() {
        return Err(Error::App);
    }
    for index in 0..model.app().actor_count {
        let (id, name) = model.actor(index).ok_or(Error::App)?;
        let source = model.entries(id).map_err(Error::Lookup)?;
        let target = artifact.actor(name).ok_or(Error::MissingActor(name))?;
        if artifact.entries_len(target) != source.len() {
            return Err(Error::EntryCount(name));
        }
        // The AST gate already checked the planner's list against the
        // resolved consumes of every source delegate. Preserve its order.
        let mut ordinal = 0;
        loop {
            let expected = model.delegate(id, ordinal);
            if artifact.delegate(target, ordinal) != expected {
                return Err(Error::DelegateList(name));
            }
            if expected.is_none() {
                break;
            }
            ordinal += 1;
        }
        for entry in source {
            let entry_name = a.entry_name(entry);
            if artifact.entry_kind(target, entry_name) != Some(a.kind(entry)) {
                return Err(Error::Entry(name, entry_name));
            }
        }
    }
    Ok(())
}
