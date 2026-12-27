//! Verify ordinary peer selection against the source consumes clause.

use alloc::vec::Vec;

use super::{identity::Identity, mixed, outputs::bounded};
use crate::ast::{
    Bounds, COV, Cardinality, Expr, Kind, Op, Program, Sil, Source, Stmt, Ty, active, binding, generated, named, preserves, unary,
};
use crate::peers::{Traversal, ordered, ranged, traverses};

// Between the bounds check and the mandatory loop there can be uninitialized
// cache declarations. Its first two statements must select and authenticate
// the same peer. Sil increments the position after executing the body.
fn traversal<A: Sil>(a: &A, after: &[A::S], handle: &[u8], actor: &Identity, optional: bool) -> Option<Traversal> {
    let next = after.iter().find(|s| !matches!(a.stmt(s), Stmt::Let(_, _, None)))?;
    let Stmt::For { ident, start, end, max, body } = a.stmt(next) else { return None };
    let (Expr::Int(start), Expr::Int(limit)) = (a.expr(start), a.expr(max)) else { return None };
    if ident != generated(handle, b"_position").as_slice()
        || !named(a, end, &generated(handle, b"_count"))
        || !body.iter().all(|s| preserves(a, s, ident))
    {
        return None;
    }
    let index = generated(handle, b"_input_idx");
    let (0, lookup) = binding(a, body, &index, Ty::Int)? else { return None };
    if !actor.matches(a, body.get(1)?, &index, &generated(handle, b"_state"), optional) {
        return None;
    }
    let Expr::Call(b"OpCovInputIdx", [id, slot]) = a.expr(lookup) else { return None };
    let Expr::Binary(Op::Add, left, right) = a.expr(slot) else { return None };
    let Expr::Int(offset) = a.expr(left) else { return None };
    (named(a, id, COV) && named(a, right, ident)).then_some(Traversal { start, limit, offset })
}

pub fn check<A: Source + Program, M: super::Model>(
    a: &A,
    model: &M,
    source: &A::Entry,
    entry: &M::EntryModel,
    target: &A::Func,
) -> bool
where
    M::EntryModel: Bounds,
{
    let handles = a.inputs(source);
    if a.kind(source) == Kind::Delegate || handles.is_empty() {
        return true;
    }
    let body = a.body(target);
    let Some((bound_at, id)) = binding(a, body, COV, Ty::FixedBytes(32)) else { return false };
    let bound = unary(a, id, b"OpInputCovenantId").is_some_and(|e| active(a, e));

    // Require the matching actor check directly after each index binding.
    let slot = |ordinal, from_end| {
        let (handle, _) = a.input(handles.get(ordinal)?);
        let index = generated(handle, b"_input_idx");
        let (position, expr) = binding(a, body, &index, Ty::Int)?;
        let actor = Identity::expected(model, entry, ordinal)?;
        if position <= bound_at || !actor.matches(a, body.get(position + 1)?, &index, &generated(handle, b"_state"), false) {
            return None;
        }
        mixed::lookup(a, expr, from_end, true)
    };

    let mut ranges = handles.iter().enumerate().filter(|(_, h)| a.input(h).1 == Cardinality::Range);
    if let Some((range, input)) = ranges.next() {
        if ranges.next().is_some() || !mixed::check(handles.len(), range, true, slot) {
            return false;
        }

        // Use resolved source bounds, including named constants, and check
        // that the resolved input still corresponds to the declared handle.
        let (handle, _) = a.input(input);
        let Some((resolved_handle, minimum, maximum)) = entry.input_bounds(range) else { return false };
        let Some((position, _)) = binding(a, body, &generated(handle, b"_count"), Ty::Int) else { return false };
        if resolved_handle != handle || position <= bound_at {
            return false;
        }
        let Some((bounds, after)) = body[position..].split_at_checked(3) else { return false };
        let Some(guard) = bounded(a, bounds, true) else { return false };
        let Some(actor) = Identity::expected(model, entry, range) else { return false };
        let Some(code) = traversal(a, after, handle, &actor, minimum == 0) else { return false };
        let (Ok(total), Ok(before)) = (i64::try_from(handles.len()), i64::try_from(range)) else { return false };
        return ranged(bound, total, minimum, maximum, &guard) && traverses(before, maximum, &code);
    }

    let Some(slots) = (0..handles.len()).map(|i| slot(i, false)).collect::<Option<Vec<_>>>() else { return false };
    ordered(handles.len(), bound, &slots)
}
