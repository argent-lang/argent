//! Reconstruct the leader and bus plan from source declarations before
//! relying on those planner outputs to choose the mandatory guards.

use super::Model;
use crate::ast::{Kind, Source};
use alloc::vec::Vec;

fn position<M: Model>(model: &M, leader: M::Id) -> Option<usize> {
    let mut i = 0;
    while i < model.app().actor_count {
        match model.actor(i) {
            Some((id, _)) if id == leader => return Some(i),
            Some(_) => i += 1,
            None => return None,
        }
    }
    None
}

/// Keep failure locations as positions, so the compiler can render names
/// after the check without carrying AST references through every loop.
pub enum Issue<E> {
    Lookup(E),
    MissingActor,
    Leader(usize, usize),
    Outside,
    References(usize),
    Bus,
}

fn counters(count: usize) -> Vec<usize> {
    let mut seen = Vec::new();
    let mut i = 0;
    while i < count {
        seen.push(0);
        i += 1;
    }
    seen
}

// One source delegate must match the next reference on its bound leader.
fn observe<A: Source, M: Model<Entry = A::Entry>>(
    a: &A,
    model: &M,
    actor: usize,
    index: usize,
    entry: &A::Entry,
    seen: &[usize],
) -> Result<Option<usize>, Issue<M::Error>> {
    if a.kind(entry) != Kind::Delegate {
        return Ok(None);
    }
    let Some((id, _)) = model.actor(actor) else {
        return Err(Issue::MissingActor);
    };
    let (name, _) = match model.declaration(id) {
        Ok(v) => v,
        Err(e) => return Err(Issue::Lookup(e)),
    };
    let leader = match model.consume_target(id, index, 0) {
        Some(leader) if a.inputs(entry).len() == 1 => leader,
        _ => return Err(Issue::Leader(actor, index)),
    };
    let Some(slot) = position(model, leader) else {
        return Err(Issue::Outside);
    };
    match model.delegate(leader, seen[slot]) {
        Some((owner, method)) if owner == name && method == a.entry_name(entry) => Ok(Some(slot)),
        _ => Err(Issue::References(slot)),
    }
}

fn actor<A: Source, M: Model<Entry = A::Entry>>(
    a: &A,
    model: &M,
    index: usize,
    mut seen: Vec<usize>,
) -> Result<(bool, Vec<usize>), Issue<M::Error>> {
    let Some((id, _)) = model.actor(index) else {
        return Err(Issue::MissingActor);
    };
    let (_, interfaces) = match model.declaration(id) {
        Ok(v) => v,
        Err(e) => return Err(Issue::Lookup(e)),
    };
    let entries = match model.entries(id) {
        Ok(e) => e,
        Err(e) => return Err(Issue::Lookup(e)),
    };
    let mut i = 0;
    while i < entries.len() {
        match observe(a, model, index, i, &entries[i], &seen) {
            Ok(Some(slot)) => seen[slot] += 1,
            Ok(None) => {}
            Err(e) => return Err(e),
        }
        i += 1;
    }
    Ok((interfaces != 0, seen))
}

// The planner must not add references that have no corresponding source entry.
fn complete<M: Model>(model: &M, seen: &[usize]) -> Result<(), Issue<M::Error>> {
    let mut i = 0;
    while i < seen.len() {
        let Some((id, _)) = model.actor(i) else {
            return Err(Issue::MissingActor);
        };
        if model.delegate(id, seen[i]).is_some() {
            return Err(Issue::References(i));
        }
        i += 1;
    }
    Ok(())
}

pub fn check<A: Source, M: Model<Entry = A::Entry>>(a: &A, model: &M) -> Result<(), Issue<M::Error>> {
    let count = model.app().actor_count;
    let mut seen = counters(count);
    let mut bus = false;
    let mut index = 0;
    while index < count {
        match actor(a, model, index, seen) {
            Ok((implements, next)) => {
                bus |= implements;
                seen = next;
            }
            Err(e) => return Err(e),
        }
        index += 1;
    }
    if bus != model.has_bus() {
        return Err(Issue::Bus);
    }
    complete(model, &seen)
}
