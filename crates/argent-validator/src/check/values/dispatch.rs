//! Resolve a source call at the point of use. Both reader names come from
//! the same interface declaration. The receiver's binding chooses one.
use crate::ast;
use crate::check::{
    terms::Kind,
    values::{Names, Scope, Terms, term::equivalent},
};
use alloc::vec::Vec;

pub struct Method {
    pub covenant: Vec<u8>,
    pub input: Vec<u8>,
    pub widths: Vec<Option<usize>>,
}

pub enum Receiver {
    Covenant,
    BoundInput,
    Consumed,
}

/// Only calls on the right of a boolean operator make evaluation conditional.
fn contains<A: Terms, M: Names>(a: &A, model: &M, key: M::Key, expr: &A::E) -> bool {
    let h = a.head(expr);
    if matches!(h.kind, Kind::Call) && model.method(key, a.term_site(expr)).is_some() {
        return true;
    }
    let mut i = 0;
    while i < h.arity {
        let Some((_, e)) = a.child(expr, i) else { return false };
        if contains(a, model, key, e) {
            return true;
        }
        i += 1;
    }
    false
}

pub(super) fn logical<A: Terms, M: Names>(a: &A, model: &M, key: M::Key, scope: &Scope, source: &A::E, target: &A::E) -> bool {
    let Some((_, left)) = a.child(source, 0) else { return false };
    let Some((_, right)) = a.child(source, 1) else { return false };
    let Some((_, first)) = a.child(target, 0) else { return false };
    if !equivalent(a, model, key, scope, left, first) {
        return false;
    }
    let op = a.head(source).kind;
    let Some(index) = branch(a, target, op, contains(a, model, key, right)) else { return false };
    let Some((_, second)) = a.child(target, index) else { return false };
    equivalent(a, model, key, scope, right, second)
}

fn branch<A: Terms>(a: &A, target: &A::E, op: Kind, lazy: bool) -> Option<usize> {
    let actual = a.head(target).kind;
    if !lazy {
        return if actual as u8 == op as u8 { Some(1) } else { None };
    }
    if !matches!(actual, Kind::Ternary) {
        return None;
    }
    if matches!(op, Kind::And) {
        if literal(a, target, 2, false) { Some(1) } else { None }
    } else if literal(a, target, 1, true) {
        Some(2)
    } else {
        None
    }
}

fn literal<A: Terms>(a: &A, target: &A::E, index: usize, value: bool) -> bool {
    let Some((_, child)) = a.child(target, index) else { return false };
    matches!(a.expr(child), ast::Expr::Bool(x) if x==value)
}

/// A fixed byte string argument is emitted as literal bytes, never as a
/// string with a different spelling or an implicit padding operation.
pub(in crate::check) fn argument<A: Terms, M: Names>(
    a: &A,
    model: &M,
    key: M::Key,
    scope: &Scope,
    x: &A::E,
    y: &A::E,
    width: Option<usize>,
) -> bool {
    if let Some(n) = width {
        let h = a.head(x);
        if matches!(h.kind, Kind::String) {
            let Some(bytes) = ast::bytes(a, y) else { return false };
            return h.name.len() == n && h.name == &bytes[..];
        }
    }
    equivalent(a, model, key, scope, x, y)
}

fn receiver<A: Terms, M: Names>(a: &A, model: &M, key: M::Key, source: &A::E) -> Receiver {
    let h = a.head(source);
    if matches!(h.kind, Kind::Index) {
        if let Some((_, base)) = a.child(source, 0)
            && matches!(model.receiver(key, a.term_site(base)), Receiver::Consumed)
        {
            return Receiver::Consumed;
        }
        return Receiver::Covenant;
    }
    if matches!(h.kind, Kind::Ident) { model.receiver(key, a.term_site(source)) } else { Receiver::Covenant }
}

pub(super) fn call<A: Terms, M: Names>(
    a: &A,
    model: &M,
    key: M::Key,
    scope: &Scope,
    source: &A::E,
    target: &A::E,
    method: &Method,
) -> bool {
    let h = a.head(target);
    if !matches!(h.kind, Kind::Call) || h.arity != method.widths.len() + 1 || a.head(source).arity != h.arity {
        return false;
    }
    if !receiver_matches(a, model, key, scope, source, target, method) {
        return false;
    }
    let mut i = 1;
    while i < h.arity && argument_at(a, model, key, scope, source, target, method, i) {
        i += 1;
    }
    i == h.arity
}

fn receiver_matches<A: Terms, M: Names>(
    a: &A,
    model: &M,
    key: M::Key,
    scope: &Scope,
    source: &A::E,
    target: &A::E,
    method: &Method,
) -> bool {
    let h = a.head(target);
    let Some((_, x)) = a.child(source, 0) else { return false };
    let Some((_, y)) = a.child(target, 0) else { return false };
    match receiver(a, model, key, x) {
        Receiver::Consumed => h.name == &method.input[..] && super::term::consumed(a, model, key, scope, x, y),
        Receiver::BoundInput => h.name == &method.input[..] && equivalent(a, model, key, scope, x, y),
        Receiver::Covenant => h.name == &method.covenant[..] && equivalent(a, model, key, scope, x, y),
    }
}

#[allow(clippy::too_many_arguments, reason = "Pass the operand position separately from the two AST readers")]
fn argument_at<A: Terms, M: Names>(
    a: &A,
    model: &M,
    key: M::Key,
    scope: &Scope,
    source: &A::E,
    target: &A::E,
    method: &Method,
    i: usize,
) -> bool {
    let Some((_, arg)) = a.child(source, i) else { return false };
    let Some((_, actual)) = a.child(target, i) else { return false };
    argument(a, model, key, scope, arg, actual, method.widths[i - 1])
}
