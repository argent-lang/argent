//! Exact coverage of direct dependencies and imported actor interfaces.

use alloc::vec::Vec;

/// Dependency rows are read in app-name order from the source and artifact maps.
pub struct Dependency {
    pub app: Vec<u8>,
    pub id: Vec<u8>,
}

pub struct Interface {
    pub id: Vec<u8>,
    pub state: Vec<u8>,
    pub fingerprint: Vec<u8>,
}

/// One distinct linked (app, actor) key and the artifact row at that key.
pub struct Actor {
    pub expected: Interface,
    pub reported: Option<Interface>,
}

/// A resolved app member referenced in a selected declaration.
pub struct Reference {
    pub linked_actor: Option<usize>,
    pub actor_member: bool,
    pub value_position: bool,
}

/// A linked static actor in the resolved domain of a covenant interaction.
pub struct Target {
    pub linked_actor: Option<usize>,
    pub foreign_covenant: bool,
}

pub struct Source<'a> {
    pub dependencies: &'a [Dependency],
    pub actors: &'a [Actor],
    pub references: &'a [Reference],
    pub targets: &'a [Target],
    pub has_contracts: bool,
}

pub struct Artifact<'a> {
    pub dependencies: &'a [Dependency],
    /// One row count for every app key in the imports map, including empty maps.
    pub import_counts: &'a [usize],
}

#[derive(Debug, PartialEq, Eq)]
pub enum Error {
    Dependencies,
    UnlinkedActor,
    Interface(usize),
    ImportCoverage,
}

pub fn check(source: &Source<'_>, artifact: &Artifact<'_>) -> Result<(), Error> {
    if !same_dependencies(source.dependencies, artifact.dependencies) {
        return Err(Error::Dependencies);
    }
    let mut required = flags(source.actors.len());
    if source.has_contracts && !mark_references(source.references, &mut required) {
        return Err(Error::UnlinkedActor);
    }
    if !mark_targets(source.targets, &mut required) {
        return Err(Error::UnlinkedActor);
    }
    let matched = match match_interfaces(source.actors, &required) {
        Ok(count) => count,
        Err(error) => return Err(error),
    };
    if !covers_imports(artifact.import_counts, matched) {
        return Err(Error::ImportCoverage);
    }
    Ok(())
}

fn match_interfaces(actors: &[Actor], required: &[bool]) -> Result<usize, Error> {
    let mut matched = 0;
    let mut index = 0;
    while index < required.len() {
        if required[index] {
            if !same_interface(&actors[index]) {
                return Err(Error::Interface(index));
            }
            matched += 1;
        }
        index += 1;
    }
    Ok(matched)
}

fn covers_imports(counts: &[usize], mut matched: usize) -> bool {
    // Each match covered a distinct key. Equal cardinality rules out all
    // other rows, and empty groups cannot be accounted for by any match.
    let mut index = 0;
    while index < counts.len() {
        let count = counts[index];
        if count == 0 || count > matched {
            return false;
        }
        matched -= count;
        index += 1;
    }
    matched == 0
}

fn same_dependencies(expected: &[Dependency], reported: &[Dependency]) -> bool {
    if expected.len() != reported.len() {
        return false;
    }
    let mut index = 0;
    while index < expected.len() {
        if !same_dependency(&expected[index], &reported[index]) {
            return false;
        }
        index += 1;
    }
    true
}

fn same_dependency(expected: &Dependency, reported: &Dependency) -> bool {
    same_bytes(&expected.app, &reported.app) && same_bytes(&expected.id, &reported.id)
}

fn same_interface(actor: &Actor) -> bool {
    let Some(reported) = &actor.reported else { return false };
    same_bytes(&actor.expected.id, &reported.id)
        && same_bytes(&actor.expected.state, &reported.state)
        && same_bytes(&actor.expected.fingerprint, &reported.fingerprint)
}

fn same_bytes(left: &[u8], right: &[u8]) -> bool {
    left == right
}

fn flags(count: usize) -> Vec<bool> {
    let mut required = Vec::with_capacity(count);
    while required.len() < count {
        required.push(false);
    }
    required
}

fn mark_references(references: &[Reference], required: &mut [bool]) -> bool {
    let mut index = 0;
    while index < references.len() {
        let reference = &references[index];
        if reference.actor_member && reference.value_position && !mark(required, reference.linked_actor) {
            return false;
        }
        index += 1;
    }
    true
}

fn mark_targets(targets: &[Target], required: &mut [bool]) -> bool {
    let mut index = 0;
    while index < targets.len() {
        let target = &targets[index];
        if target.foreign_covenant && !mark(required, target.linked_actor) {
            return false;
        }
        index += 1;
    }
    true
}

fn mark(required: &mut [bool], actor: Option<usize>) -> bool {
    let Some(actor) = actor else { return false };
    if actor >= required.len() {
        return false;
    }
    required[actor] = true;
    true
}
