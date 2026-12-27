//! Continuation closure (Rule 5). Read the obligation from the declaration
//! and the operands from the actual syntax of each top-level Sil statement.

use alloc::vec::Vec;

use crate::ast::{COV, Expr, Kind, Op, Sil, Source, Stmt, Ty, active, named, preserves, unary};
use crate::rule5::{Count, Entry, Statement, validate};

pub fn source<A: Source>(a: &A, entry: &A::Entry) -> Entry {
    match a.kind(entry) {
        Kind::Leader => Entry::Ordinary { consumes: !a.inputs(entry).is_empty() },
        Kind::Delegate => Entry::Delegate,
    }
}

fn count<A: Sil>(a: &A, expr: &A::E) -> Count {
    if let Some(id) = unary(a, expr, b"OpCovOutputCount")
        && named(a, id, COV)
    {
        return Count::Covenant;
    }
    if let Some(input) = unary(a, expr, b"OpAuthOutputCount")
        && active(a, input)
    {
        return Count::Authorized;
    }
    Count::Unknown
}

pub fn project<A: Sil>(a: &A, stmt: &A::S) -> Statement {
    match a.stmt(stmt) {
        Stmt::Let(name, ty, expr) if name == COV => {
            let mut bound = false;
            if let (Ty::FixedBytes(32), Some(value)) = (ty, expr)
                && let Some(input) = unary(a, value, b"OpInputCovenantId")
            {
                bound = active(a, input);
            }
            Statement::BindCovenant { active_input: bound }
        }
        Stmt::Require(expr) => match a.expr(expr) {
            Expr::Binary(Op::Eq, left, right) => Statement::RequireEq(count(a, left), count(a, right)),
            _ => Statement::Unrelated,
        },
        _ if preserves(a, stmt, COV) => Statement::Unrelated,
        _ => Statement::Unsupported,
    }
}

pub fn check<A: Source>(a: &A, entry: &A::Entry, body: &[A::S]) -> bool {
    let mut projected = Vec::new();
    let mut i = 0;
    while i < body.len() {
        projected.push(project(a, &body[i]));
        i += 1;
    }
    validate(source(a, entry), &projected)
}
