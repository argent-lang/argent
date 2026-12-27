//! Check a delegate's unconditional position, authentication and output guards.

use alloc::vec::Vec;

use super::identity::Identity;
use crate::ast::{COV, Expr, Kind, Op, Program, Sil, Stmt, Ty, active, binding, generated, named, preserves, unary};
use crate::delegate::{Guard, validate};

fn slot<A: Sil>(a: &A, expr: &A::E) -> Option<i64> {
    let Expr::Call(name, args) = a.expr(expr) else { return None };
    if name != (b"OpCovInputIdx" as &[u8]) || args.len() != 2 || !named(a, &args[0], COV) {
        return None;
    }
    let Expr::Int(i) = a.expr(&args[1]) else { return None };
    Some(i)
}

fn active_call<A: Sil>(a: &A, expr: &A::E, op: &[u8]) -> bool {
    match unary(a, expr, op) {
        Some(e) => active(a, e),
        None => false,
    }
}

fn requirement<A: Sil>(a: &A, expr: &A::E) -> Guard {
    let Expr::Binary(op, left, right) = a.expr(expr) else { return Guard::Unrelated };
    match (op, a.expr(right)) {
        (Op::Ge, Expr::Int(n)) => match unary(a, left, b"OpCovInputCount") {
            Some(e) if named(a, e, COV) => Guard::MinInputs(n),
            _ => Guard::Unrelated,
        },
        (Op::Eq, Expr::Int(n)) if active_call(a, left, b"OpAuthOutputCount") => Guard::AuthorizedCount(n),
        (Op::Ne, _) if active(a, right) => match slot(a, left) {
            Some(n) => Guard::ActiveDiffersFromSlot(n),
            None => Guard::Unrelated,
        },
        _ => Guard::Unrelated,
    }
}

// Use only top-level guards. Required opcodes must use the active input
// directly or the tracked local whose binding the validator checks.
fn project<A: Sil>(a: &A, stmt: &A::S, index: &[u8], state: &[u8], actor: &Identity) -> Guard {
    if actor.matches(a, stmt, index, state, false) {
        return Guard::UseLeader;
    }
    match a.stmt(stmt) {
        Stmt::Let(name, ty, Some(expr)) if name == COV => {
            if matches!(ty, Ty::FixedBytes(32)) && active_call(a, expr, b"OpInputCovenantId") {
                Guard::BindActiveCovenant
            } else {
                Guard::Unsupported
            }
        }
        Stmt::Let(name, Ty::Int, Some(expr)) if name == index => match slot(a, expr) {
            Some(n) => Guard::BindLeaderSlot(n),
            None => Guard::Unsupported,
        },
        Stmt::Require(expr) => requirement(a, expr),
        _ if preserves(a, stmt, COV) && preserves(a, stmt, index) && preserves(a, stmt, state) => Guard::Unrelated,
        _ => Guard::Unsupported,
    }
}

fn prelude<A: Sil>(a: &A, body: &[A::S], index: &[u8], state: &[u8], actor: &Identity) -> bool {
    let mut guards = Vec::new();
    let mut i = 0;
    while i < body.len() {
        guards.push(project(a, &body[i], index, state, actor));
        i += 1;
    }
    validate(&guards)
}

pub fn check<A: Program, M: super::Model>(a: &A, model: &M, source: &A::Entry, entry: &M::EntryModel, target: &A::Func) -> bool {
    if a.kind(source) != Kind::Delegate {
        return true;
    }
    let inputs = a.inputs(source);
    if inputs.len() != 1 {
        return false;
    }
    let Some(actor) = Identity::expected(model, entry, 0) else { return false };
    let (handle, _) = a.input(&inputs[0]);
    let index = generated(handle, b"_input_idx");
    let state = generated(handle, b"_state");
    let body = a.body(target);
    // The guard scan can stop at the zero-output check. Later authored
    // requirements can still read leader.value through this same index.
    if binding(a, body, &index, Ty::Int).is_none() {
        return false;
    }
    prelude(a, body, &index, &state, &actor)
}
