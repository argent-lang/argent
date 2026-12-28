//! Check the output count and singleton positions against the authored declaration.

use alloc::vec::Vec;

use crate::ast::{
    Bounds, Cardinality, Emits as SourceEmits, Expr, Kind, Op, Program, Sil, Source, Stmt, Ty, binding, falls_through, generated,
    named,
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
    let count = handles.len() as i64;
    if count < 0 || count as usize != handles.len() {
        return None;
    }
    let Some(range) = range_position(a, handles) else { return None };
    if range == handles.len() {
        return Some(Emits::Exact(count));
    }
    let (handle, _) = a.output(&handles[range]);
    let Some((resolved, minimum, maximum)) = bounds.output_bounds(range) else { return None };
    if !equal(resolved, handle) {
        return None;
    }
    Some(Emits::Range { fixed: count - 1, minimum, maximum })
}

// The length denotes an all-singleton declaration.
fn range_position<A: Source>(a: &A, handles: &[A::Output]) -> Option<usize> {
    let mut range = handles.len();
    let mut i = 0;
    while i < handles.len() {
        let (_, cardinality) = a.output(&handles[i]);
        if cardinality == Cardinality::Range {
            if range != handles.len() {
                return None;
            }
            range = i;
        }
        i += 1;
    }
    Some(range)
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
    if op == expected && named(a, left, local) { Some(literal) } else { None }
}

/// Read a count binding and its two contiguous guards. The caller establishes
/// that the binding is reached and that no other statement can write the local.
/// `input` selects covenant inputs, otherwise this reads authorized outputs.
pub fn bounded<A: Sil>(a: &A, code: &[A::S], input: bool) -> Option<Guard> {
    if code.len() != 3 {
        return None;
    }
    bounded_at(a, code, 0, input)
}

fn bounded_at<A: Sil>(a: &A, code: &[A::S], position: usize, input: bool) -> Option<Guard> {
    if position >= code.len() || code.len() - position < 3 {
        return None;
    }
    let binding = &code[position];
    let Stmt::Let(local, Ty::Int, Some(value)) = a.stmt(binding) else {
        return None;
    };
    let Some((active, subtract)) = count_binding(a, value, input) else { return None };
    let lower_stmt = &code[position + 1];
    let Some(lower) = bound(a, lower_stmt, local, Op::Ge) else { return None };
    let upper_stmt = &code[position + 2];
    let Some(upper) = bound(a, upper_stmt, local, Op::Le) else { return None };
    Some(Guard::Bounded { active, subtract, lower, upper })
}

fn count_binding<A: Sil>(a: &A, value: &A::E, input: bool) -> Option<(bool, i64)> {
    if let Expr::Binary(Op::Sub, left, right) = a.expr(value) {
        let Expr::Int(subtract) = a.expr(right) else { return None };
        let Some(active) = mixed::count_owner(a, left, input) else { return None };
        Some((active, subtract))
    } else {
        let Some(active) = mixed::count_owner(a, value, input) else { return None };
        Some((active, 0))
    }
}

// Recover the single stable top-level binding for this handle. A nested
// definition cannot establish it, and a nested write can invalidate it.
fn slot<A: Sil>(a: &A, body: &[A::S], handle: &[u8], from_end: bool) -> Option<Slot> {
    let local = generated(handle, b"_output_idx");
    let Some((_, expr)) = binding(a, body, &local, Ty::Int) else { return None };
    mixed::lookup(a, expr, from_end, false)
}

fn slots<A: Source>(a: &A, entry: &A::Entry, body: &[A::S]) -> Option<Vec<Slot>> {
    let mut slots = Vec::new();
    match a.emits(entry) {
        SourceEmits::None => {}
        SourceEmits::Dynamic(handle) => {
            let Some(slot) = slot(a, body, handle, false) else { return None };
            slots.push(slot);
        }
        SourceEmits::Outputs(handles) => {
            let reader = OutputSlots { a, body, handles };
            let slots = mixed::collect(&reader, handles.len(), handles.len(), false);
            if slots.len() != handles.len() {
                return None;
            }
            return Some(slots);
        }
    }
    Some(slots)
}

struct OutputSlots<'a, A: Source> {
    a: &'a A,
    body: &'a [A::S],
    handles: &'a [A::Output],
}

impl<A: Source> mixed::ReadSlot for OutputSlots<'_, A> {
    fn slot(&self, index: usize, from_end: bool) -> Option<Slot> {
        let (handle, _) = self.a.output(&self.handles[index]);
        slot(self.a, self.body, handle, from_end)
    }
}

pub fn check<A: Program, B: Bounds>(a: &A, entry: &A::Entry, bounds: &B, target: &A::Func) -> bool {
    check_body(a, entry, bounds, a.body(target))
}

fn check_body<A: Source, B: Bounds>(a: &A, entry: &A::Entry, bounds: &B, body: &[A::S]) -> bool {
    if a.kind(entry) == Kind::Delegate {
        return true; // Rule 2 governs delegates.
    }
    let Some(source) = declared(a, entry, bounds) else {
        return false;
    };
    match source {
        Emits::Exact(count) => {
            let Some(count) = mixed::nonnegative_usize(count) else {
                return false;
            };
            let Some(bindings) = slots(a, entry, body) else {
                return false;
            };
            // With zero outputs there is no handle binding to rule out an
            // early return. Count guards only before a possible exit.
            ordered(count, &bindings) && exact_guard(a, body, &source)
        }
        Emits::Range { .. } => {
            let SourceEmits::Outputs(handles) = a.emits(entry) else {
                return false;
            };
            let Some(range) = range_position(a, handles) else {
                return false;
            };
            if range == handles.len() {
                return false;
            }
            let (handle, _) = a.output(&handles[range]);
            let local = generated(handle, b"_output_count");
            let Some((position, _)) = binding(a, body, &local, Ty::Int) else {
                return false;
            };
            let Some(guard) = bounded_at(a, body, position, false) else {
                return false;
            };
            enforces(&source, &guard) && mixed::check(handles.len(), range, false, OutputSlots { a, body, handles })
        }
    }
}

fn exact_guard<A: Sil>(a: &A, body: &[A::S], source: &Emits) -> bool {
    let mut i = 0;
    while i < body.len() {
        let stmt = &body[i];
        if !falls_through(a, stmt) {
            return false;
        }
        if let Some(guard) = exact(a, stmt)
            && enforces(source, &guard)
        {
            return true;
        }
        i += 1;
    }
    false
}
