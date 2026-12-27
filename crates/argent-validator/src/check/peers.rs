//! Verify ordinary peer selection against the source consumes clause.

use super::{identity::Identity, mixed, outputs::bounded};
use crate::ast::{
    Bounds, COV, Cardinality, Expr, Kind, Op, Program, Sil, Source, Stmt, Ty, active, binding, generated, named, preserves, unary,
};
use crate::outputs::Slot;
use crate::peers::{Traversal, ordered, ranged, traverses};

fn uninitialized<A: Sil>(a: &A, stmt: &A::S) -> bool {
    matches!(a.stmt(stmt), Stmt::Let(_, _, None))
}

// Between the bounds check and the mandatory loop there can be uninitialized
// cache declarations. Its first two statements must select and authenticate
// the same peer. Sil increments the position after executing the body.
fn traversal<A: Sil>(a: &A, after: &[A::S], handle: &[u8], actor: &Identity, optional: bool) -> Option<Traversal> {
    let mut next = 0;
    while next < after.len() && uninitialized(a, &after[next]) {
        next += 1;
    }
    if next == after.len() {
        return None;
    }
    let Stmt::For { ident, start, end, max, body } = a.stmt(&after[next]) else { return None };
    let (Expr::Int(start), Expr::Int(limit)) = (a.expr(start), a.expr(max)) else { return None };
    let position = generated(handle, b"_position");
    let position_name: &[u8] = &position;
    if ident != position_name || !named(a, end, &generated(handle, b"_count")) {
        return None;
    }
    let mut i = 0;
    while i < body.len() && preserves(a, &body[i], ident) {
        i += 1;
    }
    if i != body.len() {
        return None;
    }
    let index = generated(handle, b"_input_idx");
    let Some((0, lookup)) = binding(a, body, &index, Ty::Int) else { return None };
    if body.len() < 2 || !actor.matches(a, &body[1], &index, &generated(handle, b"_state"), optional) {
        return None;
    }
    let Some(offset) = loop_offset(a, lookup, ident) else { return None };
    Some(Traversal { start, limit, offset })
}

fn loop_offset<A: Sil>(a: &A, lookup: &A::E, ident: &[u8]) -> Option<i64> {
    let Expr::Call(name, args) = a.expr(lookup) else { return None };
    if name != (b"OpCovInputIdx" as &[u8]) || args.len() != 2 {
        return None;
    }
    let Expr::Binary(Op::Add, left, right) = a.expr(&args[1]) else { return None };
    let Expr::Int(offset) = a.expr(left) else { return None };
    if named(a, &args[0], COV) && named(a, right, ident) { Some(offset) } else { None }
}

// Require the matching actor check directly after each index binding.
/// Source and body coordinates shared by all singleton peer lookups.
struct PeerSlots<'a, A: Source, M: super::Model> {
    syntax: &'a A,
    model: &'a M,
    entry: &'a M::EntryModel,
    body: &'a [A::S],
    handles: &'a [A::Input],
    bound_at: usize,
}
impl<A: Source, M: super::Model> mixed::ReadSlot for PeerSlots<'_, A, M> {
    fn slot(&self, ordinal: usize, from_end: bool) -> Option<Slot> {
        let a = self.syntax;
        let body = self.body;
        let (handle, _) = a.input(&self.handles[ordinal]);
        let index = generated(handle, b"_input_idx");
        let Some((position, expr)) = binding(a, body, &index, Ty::Int) else { return None };
        let Some(actor) = Identity::expected(self.model, self.entry, ordinal) else { return None };
        if position <= self.bound_at
            || position + 1 >= body.len()
            || !actor.matches(a, &body[position + 1], &index, &generated(handle, b"_state"), false)
        {
            return None;
        }
        mixed::lookup(a, expr, from_end, true)
    }
}

fn is_range<A: Source>(a: &A, input: &A::Input) -> bool {
    a.input(input).1 == Cardinality::Range
}

fn unique_range<A: Source>(a: &A, handles: &[A::Input]) -> Option<usize> {
    let mut range = handles.len();
    let mut i = 0;
    while i < handles.len() {
        if is_range(a, &handles[i]) {
            if range != handles.len() {
                break;
            }
            range = i;
        }
        i += 1;
    }
    if i == handles.len() { Some(range) } else { None }
}

pub fn check<A: Program, M: super::Model>(a: &A, model: &M, source: &A::Entry, entry: &M::EntryModel, target: &A::Func) -> bool
where
    M::EntryModel: Bounds,
{
    let handles = a.inputs(source);
    if a.kind(source) == Kind::Delegate || handles.is_empty() {
        return true;
    }
    let body = a.body(target);
    let Some((bound_at, id)) = binding(a, body, COV, Ty::FixedBytes(32)) else { return false };
    let bound = match unary(a, id, b"OpInputCovenantId") {
        Some(e) => active(a, e),
        None => false,
    };
    let Some(range) = unique_range(a, handles) else { return false };
    let reader = PeerSlots { syntax: a, model, entry, body, handles, bound_at };
    if range < handles.len() {
        if !mixed::check(handles.len(), range, true, reader) {
            return false;
        }

        // Use resolved source bounds, including named constants, and check
        // that the resolved input still corresponds to the declared handle.
        let (handle, _) = a.input(&handles[range]);
        let Some((resolved_handle, minimum, maximum)) = entry.input_bounds(range) else { return false };
        let Some((position, _)) = binding(a, body, &generated(handle, b"_count"), Ty::Int) else { return false };
        if resolved_handle != handle || position <= bound_at {
            return false;
        }
        if body.len() - position < 3 {
            return false;
        }
        let bounds = &body[position..position + 3];
        let after = &body[position + 3..];
        let Some(guard) = bounded(a, bounds, true) else { return false };
        let Some(actor) = Identity::expected(model, entry, range) else { return false };
        let Some(code) = traversal(a, after, handle, &actor, minimum == 0) else { return false };
        if handles.len() as u128 > i64::MAX as u128 {
            return false;
        }
        let total = handles.len() as i64;
        let before = range as i64;
        return ranged(bound, total, minimum, maximum, &guard) && traverses(before, maximum, &code);
    }

    let slots = mixed::collect(&reader, handles.len(), handles.len(), false);
    ordered(handles.len(), bound, &slots)
}
