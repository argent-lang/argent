//! Singleton lookups on either side of the one allowed range.
use argent_validator::{mixed::ordered, outputs::Slot};
use silverscript_lang::ast::{BinaryOp, Expr, ExprKind};

use super::unary_call;

// The index and its optional count must refer to the same active group.
// Exact entries and handles before a range use literal ordinals.
pub(super) fn lookup(expr: &Expr<'_>, from_end: bool, index_op: &str, count_op: &str, owner: fn(&Expr<'_>) -> bool) -> Option<Slot> {
    let ExprKind::Call { name, args, .. } = &expr.kind else { return None };
    let [index, position] = args.as_slice() else { return None };
    if name != index_op {
        return None;
    }
    let (literal, count_matches) = if from_end {
        let ExprKind::Binary { op: BinaryOp::Sub, left, right } = &position.kind else { return None };
        (right.as_ref(), owner(unary_call(left, count_op)?))
    } else {
        (position, true)
    };
    let ExprKind::Int(n) = literal.kind else { return None };
    Some(Slot { active: owner(index) && count_matches, ordinal: n.try_into().ok()? })
}

// Visit every singleton exactly once in source order before the range and
// in reverse order afterwards. The range's own loop is a separate obligation.
pub(super) fn check<T>(handles: &[T], range: usize, reserve_leader: bool, slot: impl Fn(&T, bool) -> Option<Slot>) -> bool {
    let Some((front, [_, back @ ..])) = handles.split_at_checked(range) else { return false };
    let Some(first) = front.iter().map(|h| slot(h, false)).collect::<Option<Vec<_>>>() else { return false };
    let Some(last) = back.iter().rev().map(|h| slot(h, true)).collect::<Option<Vec<_>>>() else { return false };
    ordered(front.len(), back.len(), &first, &last, reserve_leader)
}
