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

fn delegates<A: Model, T: Artifact>(model: &A, id: A::Id, artifact: &T, target: &T::Actor) -> bool {
    // The contract check reconstructed these roles from delegate bindings.
    // Require the artifact to preserve their order and reject extra entries.
    let mut ordinal = 0;
    loop {
        match (model.delegate(id, ordinal), artifact.delegate(target, ordinal)) {
            (None, None) => return true,
            (Some((owner, name)), Some((reported, entry))) if owner == reported && name == entry => ordinal += 1,
            _ => return false,
        }
    }
}

fn mismatch<A: Source, T: Artifact>(a: &A, source: &[A::Entry], artifact: &T, target: &T::Actor) -> Option<usize> {
    let mut j = 0;
    while j < source.len() {
        let entry = &source[j];
        let Some(reported) = artifact.entry_kind(target, a.entry_name(entry)) else {
            return Some(j);
        };
        if reported != a.kind(entry) {
            return Some(j);
        }
        j += 1;
    }
    None
}

pub fn check<'a, A: Source, M: Model<Entry = A::Entry>, T: Artifact>(
    a: &A,
    model: &'a M,
    artifact: &T,
) -> Result<(), Error<'a, M::Error>>
where
    A::Entry: 'a,
{
    let expected = model.app();
    let actual = artifact.app();
    if actual.name != expected.name || actual.open_lineage != expected.open_lineage || actual.actor_count != expected.actor_count {
        return Err(Error::App);
    }
    let mut index = 0;
    while index < expected.actor_count {
        match actor(a, model, artifact, index) {
            Ok(()) => index += 1,
            Err(error) => return Err(error),
        }
    }
    Ok(())
}

fn actor<'a, A: Source, M: Model<Entry = A::Entry>, T: Artifact>(
    a: &A,
    model: &'a M,
    artifact: &T,
    index: usize,
) -> Result<(), Error<'a, M::Error>>
where
    A::Entry: 'a,
{
    let Some((id, name)) = model.actor(index) else {
        return Err(Error::App);
    };
    let source = match model.entries(id) {
        Ok(e) => e,
        Err(e) => return Err(Error::Lookup(e)),
    };
    let Some(target) = artifact.actor(name) else {
        return Err(Error::MissingActor(name));
    };
    if artifact.entries_len(target) != source.len() {
        return Err(Error::EntryCount(name));
    }
    if !delegates(model, id, artifact, target) {
        return Err(Error::DelegateList(name));
    }
    if let Some(bad) = mismatch(a, source, artifact, target) {
        return Err(Error::Entry(name, a.entry_name(&source[bad])));
    }
    Ok(())
}
