//! Check a delegate's unconditional position, authentication and output guards.

use alloc::vec::Vec;

use super::identity::Identity;
use crate::ast::{COV, Expr, Kind, Op, Program, Sil, Source, Stmt, Ty, active, binding, generated, named, preserves, unary};
use crate::delegate::{Guard, validate};

fn slot<A: Sil>(a: &A, expr: &A::E) -> Option<i64> {
    let Expr::Call(b"OpCovInputIdx", [id, slot]) = a.expr(expr) else { return None };
    let Expr::Int(i) = a.expr(slot) else { return None };
    named(a, id, COV).then_some(i)
}

// Use only top-level guards. Required opcodes must use the active input
// directly or the tracked local whose binding the validator checks.
fn project<A: Sil>(a: &A, stmt: &A::S, index: &[u8], state: &[u8], actor: &Identity) -> Guard {
    if actor.matches(a, stmt, index, state, false) {
        return Guard::UseLeader;
    }
    match a.stmt(stmt) {
        Stmt::Let(name, ty, Some(expr)) if name == COV => {
            if ty == Ty::FixedBytes(32) && unary(a, expr, b"OpInputCovenantId").is_some_and(|e| active(a, e)) {
                Guard::BindActiveCovenant
            } else {
                Guard::Unsupported
            }
        }
        Stmt::Let(name, Ty::Int, Some(expr)) if name == index => slot(a, expr).map_or(Guard::Unsupported, Guard::BindLeaderSlot),
        Stmt::Require(expr) => {
            let Expr::Binary(op, left, right) = a.expr(expr) else { return Guard::Unrelated };
            match (op, a.expr(right)) {
                (Op::Ge, Expr::Int(n)) if unary(a, left, b"OpCovInputCount").is_some_and(|e| named(a, e, COV)) => Guard::MinInputs(n),
                (Op::Eq, Expr::Int(n)) if unary(a, left, b"OpAuthOutputCount").is_some_and(|e| active(a, e)) => {
                    Guard::AuthorizedCount(n)
                }
                (Op::Ne, _) if active(a, right) => slot(a, left).map_or(Guard::Unrelated, Guard::ActiveDiffersFromSlot),
                _ => Guard::Unrelated,
            }
        }
        _ if preserves(a, stmt, COV) && preserves(a, stmt, index) && preserves(a, stmt, state) => Guard::Unrelated,
        _ => Guard::Unsupported,
    }
}

pub fn check<A: Source + Program, M: super::Model>(
    a: &A,
    model: &M,
    source: &A::Entry,
    entry: &M::EntryModel,
    target: &A::Func,
) -> bool {
    if a.kind(source) != Kind::Delegate {
        return true;
    }
    let [leader] = a.inputs(source) else { return false };
    let Some(actor) = Identity::expected(model, entry, 0) else { return false };
    let (handle, _) = a.input(leader);
    let index = generated(handle, b"_input_idx");
    let state = generated(handle, b"_state");
    let body = a.body(target);
    // The guard scan can stop at the zero-output check. Later authored
    // requirements can still read leader.value through this same index.
    binding(a, body, &index, Ty::Int).is_some()
        && validate(&body.iter().map(|s| project(a, s, &index, &state, &actor)).collect::<Vec<_>>())
}
