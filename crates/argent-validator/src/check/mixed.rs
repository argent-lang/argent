//! Singleton lookups on either side of the one allowed range.

use alloc::vec::Vec;

use crate::ast::{COV, Expr, Op, Sil, active, named, unary};
use crate::{mixed::ordered, outputs::Slot};

/// Read a singleton's literal ordinal or its distance from the end of the
/// group. Both reads in a suffix lookup must refer to the same active group.
/// `input` selects covenant inputs, otherwise this reads authorized outputs.
pub fn lookup<A: Sil>(a: &A, e: &A::E, from_end: bool, input: bool) -> Option<Slot> {
    let index_op: &[u8] = if input { b"OpCovInputIdx" } else { b"OpAuthOutputIdx" };
    let Expr::Call(name, args) = a.expr(e) else {
        return None;
    };
    if args.len() != 2 || name != index_op {
        return None;
    }
    let index = &args[0];
    let position = &args[1];
    let index_matches = owner(a, index, input);
    if from_end {
        let Expr::Binary(Op::Sub, left, right) = a.expr(position) else {
            return None;
        };
        let Some(count_matches) = count_owner(a, left, input) else { return None };
        read_slot(a, right, index_matches && count_matches)
    } else {
        read_slot(a, position, index_matches)
    }
}

fn owner<A: Sil>(a: &A, e: &A::E, input: bool) -> bool {
    if input { named(a, e, COV) } else { active(a, e) }
}

pub(super) fn count_owner<A: Sil>(a: &A, count: &A::E, input: bool) -> Option<bool> {
    if input {
        let Some(index) = unary(a, count, b"OpCovInputCount") else { return None };
        Some(named(a, index, COV))
    } else {
        let Some(index) = unary(a, count, b"OpAuthOutputCount") else { return None };
        Some(active(a, index))
    }
}

fn read_slot<A: Sil>(a: &A, literal: &A::E, active: bool) -> Option<Slot> {
    let Expr::Int(n) = a.expr(literal) else {
        return None;
    };
    let Some(ordinal) = nonnegative_usize(n) else { return None };
    Some(Slot { active, ordinal })
}

pub(super) fn nonnegative_usize(n: i64) -> Option<usize> {
    let value = n as usize;
    if n >= 0 && value as i64 == n { Some(value) } else { None }
}

pub trait ReadSlot {
    fn slot(&self, index: usize, from_end: bool) -> Option<Slot>;
}

/// Visit singletons in source order before the range and reverse order after
/// it. The range's own loop is a separate obligation.
pub fn check(handles: usize, range: usize, reserve_leader: bool, reader: impl ReadSlot) -> bool {
    if range >= handles {
        return false;
    }
    let first = collect(&reader, handles, range, false);
    if first.len() != range {
        return false;
    }
    let after = handles - range - 1;
    let last = collect(&reader, handles, after, true);
    ordered(range, after, &first, &last, reserve_leader)
}

// A missing slot leaves a short list, which the ordering check rejects.
pub(super) fn collect(reader: &impl ReadSlot, handles: usize, count: usize, from_end: bool) -> Vec<Slot> {
    let mut slots = Vec::new();
    let mut i = 0;
    while i < count {
        let index = if from_end { handles - i - 1 } else { i };
        let Some(slot) = reader.slot(index, from_end) else { break };
        slots.push(slot);
        i += 1;
    }
    slots
}
