//! Check the output count and singleton positions against the authored declaration.

use alloc::{vec, vec::Vec};

use crate::ast::{
    Bounds, COV, Cardinality, Emits as SourceEmits, Expr, Kind, Op, Program, Sil, Source, Stmt, Ty, active, binding, falls_through,
    generated, named, unary,
};
use crate::outputs::{Emits, Guard, Slot, enforces, ordered};

use super::mixed;

/// Read one statement. The caller checks that execution reaches the guard
/// and compares it with the source declaration.
pub fn exact<A: Sil>(a: &A, s: &A::S) -> Option<Guard> {
    let Stmt::Require(condition) = a.stmt(s) else {
        return None;
    };
    let Expr::Binary(Op::Eq, left, right) = a.expr(condition) else {
        return None;
    };
    let Expr::Call(name, args) = a.expr(left) else {
        return None;
    };
    if args.len() != 1 || !equal(name, b"OpAuthOutputCount") {
        return None;
    }
    let Expr::Int(literal) = a.expr(right) else {
        return None;
    };
    let active = matches!(a.expr(&args[0]), Expr::ActiveInputIndex);
    Some(Guard::Equal { active, literal })
}

fn equal(a: &[u8], b: &[u8]) -> bool {
    a == b
}

/// Read the resolved bounds for the single range, including named constants.
/// Derive its number of singleton handles from the source declaration.
pub fn declared<A: Source, B: Bounds>(a: &A, entry: &A::Entry, bounds: &B) -> Option<Emits> {
    let handles = match a.emits(entry) {
        SourceEmits::None => return Some(Emits::Exact(0)),
        SourceEmits::Dynamic(_) => return Some(Emits::Exact(1)),
        SourceEmits::Outputs(handles) => handles,
    };
    let count = i64::try_from(handles.len()).ok()?;
    let mut ranges = handles.iter().map(|handle| a.output(handle)).enumerate().filter(|(_, (_, card))| *card == Cardinality::Range);
    let Some((i, (handle, _))) = ranges.next() else {
        return Some(Emits::Exact(count));
    };
    let (resolved, minimum, maximum) = bounds.output_bounds(i)?;
    if ranges.next().is_some() || resolved != handle {
        return None;
    }
    Some(Emits::Range { fixed: count - 1, minimum, maximum })
}

fn bound<A: Sil>(a: &A, s: &A::S, local: &[u8], expected: Op) -> Option<i64> {
    let Stmt::Require(e) = a.stmt(s) else {
        return None;
    };
    let Expr::Binary(op, left, right) = a.expr(e) else {
        return None;
    };
    let Expr::Int(literal) = a.expr(right) else {
        return None;
    };
    (op == expected && named(a, left, local)).then_some(literal)
}

/// Read a count binding and its two contiguous guards. The caller establishes
/// that the binding is reached and that no other statement can write the local.
/// `input` selects covenant inputs, otherwise this reads authorized outputs.
pub fn bounded<A: Sil>(a: &A, code: &[A::S], input: bool) -> Option<Guard> {
    if code.len() != 3 {
        return None;
    }
    let Stmt::Let(local, Ty::Int, Some(value)) = a.stmt(&code[0]) else {
        return None;
    };
    let (count, subtract) = match a.expr(value) {
        Expr::Binary(Op::Sub, left, right) => {
            let Expr::Int(n) = a.expr(right) else {
                return None;
            };
            (left, n)
        }
        _ => (value, 0),
    };
    let opcode: &[u8] = if input { b"OpCovInputCount" } else { b"OpAuthOutputCount" };
    let index = unary(a, count, opcode)?;
    let active = if input { named(a, index, COV) } else { active(a, index) };
    Some(Guard::Bounded { active, subtract, lower: bound(a, &code[1], local, Op::Ge)?, upper: bound(a, &code[2], local, Op::Le)? })
}

// Recover the single stable top-level binding for this handle. A nested
// definition cannot establish it, and a nested write can invalidate it.
fn slot<A: Sil>(a: &A, body: &[A::S], handle: &[u8], from_end: bool) -> Option<Slot> {
    let local = generated(handle, b"_output_idx");
    let (_, expr) = binding(a, body, &local, Ty::Int)?;
    mixed::lookup(a, expr, from_end, false)
}

fn slots<A: Source>(a: &A, entry: &A::Entry, body: &[A::S]) -> Option<Vec<Slot>> {
    match a.emits(entry) {
        SourceEmits::None => Some(Vec::new()),
        SourceEmits::Dynamic(handle) => Some(vec![slot(a, body, handle, false)?]),
        SourceEmits::Outputs(handles) => handles.iter().map(|h| slot(a, body, a.output(h).0, false)).collect(),
    }
}

pub fn check<A: Source + Program, B: Bounds>(a: &A, entry: &A::Entry, bounds: &B, target: &A::Func) -> bool {
    if a.kind(entry) == Kind::Delegate {
        return true; // Rule 2 governs delegates.
    }
    let Some(source) = declared(a, entry, bounds) else {
        return false;
    };
    let body = a.body(target);
    match source {
        Emits::Exact(count) => {
            let Ok(count) = usize::try_from(count) else {
                return false;
            };
            let Some(bindings) = slots(a, entry, body) else {
                return false;
            };
            // With zero outputs there is no handle binding to rule out an
            // early return. Count guards only before a possible exit.
            ordered(count, &bindings)
                && body.iter().take_while(|s| falls_through(a, s)).filter_map(|s| exact(a, s)).any(|guard| enforces(&source, &guard))
        }
        Emits::Range { .. } => {
            let SourceEmits::Outputs(handles) = a.emits(entry) else {
                return false;
            };
            let Some(range) = handles.iter().position(|h| a.output(h).1 == Cardinality::Range) else {
                return false;
            };
            let local = generated(a.output(&handles[range]).0, b"_output_count");
            let Some((position, _)) = binding(a, body, &local, Ty::Int) else {
                return false;
            };
            let Some(code) = body[position..].get(..3) else {
                return false;
            };
            bounded(a, code, false).is_some_and(|guard| enforces(&source, &guard))
                && mixed::check(handles.len(), range, false, |i, from_end| slot(a, body, a.output(&handles[i]).0, from_end))
        }
    }
}
