//! Singleton lookups on either side of the one allowed range.

use alloc::vec::Vec;

use crate::ast::{COV, Expr, Op, Sil, active, named, unary};
use crate::{mixed::ordered, outputs::Slot};

/// Read a singleton's literal ordinal or its distance from the end of the
/// group. Both reads in a suffix lookup must refer to the same active group.
/// `input` selects covenant inputs, otherwise this reads authorized outputs.
pub fn lookup<A: Sil>(a: &A, e: &A::E, from_end: bool, input: bool) -> Option<Slot> {
    let (index_op, count_op): (&[u8], &[u8]) =
        if input { (b"OpCovInputIdx", b"OpCovInputCount") } else { (b"OpAuthOutputIdx", b"OpAuthOutputCount") };
    let owner = |e: &A::E| if input { named(a, e, COV) } else { active(a, e) };
    let Expr::Call(name, args) = a.expr(e) else {
        return None;
    };
    if args.len() != 2 || name != index_op {
        return None;
    }
    let index = &args[0];
    let position = &args[1];
    let (literal, count_matches) = if from_end {
        let Expr::Binary(Op::Sub, left, right) = a.expr(position) else {
            return None;
        };
        (right, owner(unary(a, left, count_op)?))
    } else {
        (position, true)
    };
    let Expr::Int(n) = a.expr(literal) else {
        return None;
    };
    Some(Slot { active: owner(index) && count_matches, ordinal: n.try_into().ok()? })
}

/// Visit singletons in source order before the range and reverse order after
/// it. The range's own loop is a separate obligation.
pub fn check(handles: usize, range: usize, reserve_leader: bool, slot: impl Fn(usize, bool) -> Option<Slot>) -> bool {
    if range >= handles {
        return false;
    }
    let Some(first) = (0..range).map(|h| slot(h, false)).collect::<Option<Vec<_>>>() else {
        return false;
    };
    let Some(last) = (range + 1..handles).rev().map(|h| slot(h, true)).collect::<Option<Vec<_>>>() else {
        return false;
    };
    ordered(range, handles - range - 1, &first, &last, reserve_leader)
}
