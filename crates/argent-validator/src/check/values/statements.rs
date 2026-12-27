use super::{BYTE32, Binding, Command, Names, Role, Scope, Syntax, Values, declare, same_reference, term, types};
use crate::check::terms::Kind;

/// Check an exact pair of statement slices in nested lexical scopes.
pub fn block<A: Syntax, V: Values<S = A::S, E = A::E>, M: Names>(
    a: &A,
    v: &V,
    model: &M,
    key: M::Key,
    scope: &mut Scope,
    source: &[A::S],
    target: &[A::S],
) -> bool {
    if source.len() != target.len() {
        return false;
    }
    let saved = scope.used;
    let mut i = 0;
    while i < source.len() && statement(a, v, model, key, scope, &source[i], &target[i]) {
        i += 1;
    }
    scope.used = saved;
    i == source.len()
}

#[derive(Clone, Copy)]
enum KindOfStatement {
    Let,
    Pair,
    Call,
    Bind,
    StateCall,
    Destructure,
    Assign,
    Require,
    Age,
    Daa,
    Time,
    Block,
    If,
    For,
    Return,
    Console,
}

fn shape<S>(command: Command<'_, S>) -> (KindOfStatement, usize, usize) {
    use KindOfStatement as K;
    match command {
        Command::Let(false) => (K::Let, 0, 1),
        Command::Let(true) => (K::Let, 1, 1),
        Command::Pair => (K::Pair, 1, 2),
        Command::Call(_, args) => (K::Call, args, 0),
        Command::Bind(_, binds, args) => (K::Bind, args, binds),
        Command::StateCall(binds, args) => (K::StateCall, args, binds),
        Command::Destructure(binds) => (K::Destructure, 1, binds),
        Command::Assign => (K::Assign, 1, 0),
        Command::Require => (K::Require, 1, 0),
        Command::Age => (K::Age, 1, 0),
        Command::Daa => (K::Daa, 1, 0),
        Command::Time => (K::Time, 1, 0),
        Command::Block(_) => (K::Block, 0, 0),
        Command::If(..) => (K::If, 1, 0),
        Command::For(_) => (K::For, 3, 1),
        Command::Return(args) => (K::Return, args, 0),
        Command::Console(args) => (K::Console, args, 0),
    }
}

pub fn statement<A: Syntax, V: Values<S = A::S, E = A::E>, M: Names>(
    a: &A,
    v: &V,
    model: &M,
    key: M::Key,
    scope: &mut Scope,
    source: &A::S,
    target: &A::S,
) -> bool {
    let saved = scope.used;
    let (kind, _, _) = shape(a.command(source));
    if !statement_head(a, v, model, key, scope, source, target) {
        return false;
    }
    let valid = branches(a, v, model, key, scope, source, target);
    if matches!(kind, KindOfStatement::For) {
        scope.used = saved;
    }
    valid
}

/// Check the immediate operands and binders. The caller checks child bodies
/// and removes the loop binder when leaving a loop.
pub(crate) fn statement_head<A: Syntax, V: Values<S = A::S, E = A::E>, M: Names>(
    a: &A,
    v: &V,
    model: &M,
    key: M::Key,
    scope: &mut Scope,
    source: &A::S,
    target: &A::S,
) -> bool {
    let (l, args, binders) = shape(a.command(source));
    let (r, target_args, target_binders) = shape(a.command(target));

    if matches!(l, KindOfStatement::Bind) && args == 1 && binders == 1 && nominal_binding(v, model, key, source) {
        return matches!(r, KindOfStatement::Let) && target_args == 1 && cast_binding(v, model, key, scope, source, target);
    }
    if l as u8 != r as u8 || args != target_args || binders != target_binders {
        return false;
    }
    if !same_modifiers(v, source, target) || !names(v, model, key, source, target) {
        return false;
    }
    if !assignment(v, model, key, scope, source, target) {
        return false;
    }
    if !operands(v, model, key, scope, source, target, args) {
        return false;
    }

    let mut i = 0;
    while i < binders && bind(v, model, key, scope, source, target, i) {
        i += 1;
    }
    i == binders
}

fn branches<A: Syntax, V: Values<S = A::S, E = A::E>, M: Names>(
    a: &A,
    v: &V,
    model: &M,
    key: M::Key,
    scope: &mut Scope,
    source: &A::S,
    target: &A::S,
) -> bool {
    match (a.command(source), a.command(target)) {
        (Command::Block(l), Command::Block(r)) | (Command::For(l), Command::For(r)) => block(a, v, model, key, scope, l, r),
        (Command::If(l, le), Command::If(r, re)) => {
            if !block(a, v, model, key, scope, l, r) {
                return false;
            }
            match (le, re) {
                (None, None) => true,
                (Some(lb), Some(rb)) => block(a, v, model, key, scope, lb, rb),
                _ => false,
            }
        }
        _ => true,
    }
}

fn assignment<A: Values, M: Names>(a: &A, model: &M, key: M::Key, scope: &Scope, source: &A::S, target: &A::S) -> bool {
    let Some((name, site)) = a.assignment(source) else { return a.assignment(target).is_none() };
    let Some((actual, _)) = a.assignment(target) else { return false };
    same_reference(model.binding(key, site, Role::Write), name, actual, scope)
}

fn names<A: Values, M: Names>(a: &A, model: &M, key: M::Key, source: &A::S, target: &A::S) -> bool {
    if let Some((l, site)) = a.call(source) {
        let Some((r, _)) = a.call(target) else { return false };
        if !term::call(model, key, site, l, r) {
            return false;
        }
    } else if a.call(target).is_some() {
        return false;
    }
    if let Some((l, site)) = a.structure(source) {
        let Some((r, _)) = a.structure(target) else { return false };
        term::structure(model, key, site, l, r)
    } else {
        a.structure(target).is_none()
    }
}

fn same_modifier<A: Values>(a: &A, source: &A::S, target: &A::S, i: usize) -> bool {
    let Some(l) = a.modifier(source, i) else { return false };
    let Some(r) = a.modifier(target, i) else { return false };
    l == r
}

fn same_modifiers<A: Values>(a: &A, source: &A::S, target: &A::S) -> bool {
    let mut i = 0;
    while same_modifier(a, source, target, i) {
        i += 1;
    }
    a.modifier(source, i).is_none() && a.modifier(target, i).is_none()
}

fn operand<A: Values, M: Names>(a: &A, model: &M, key: M::Key, scope: &Scope, source: &A::S, target: &A::S, i: usize) -> bool {
    let Some(l) = a.operand(source, i) else { return false };
    let Some(r) = a.operand(target, i) else { return false };
    term::equivalent(a, model, key, scope, l, r)
}

fn operands<A: Values, M: Names>(a: &A, model: &M, key: M::Key, scope: &Scope, source: &A::S, target: &A::S, count: usize) -> bool {
    let mut i = 0;
    while i < count && operand(a, model, key, scope, source, target, i) {
        i += 1;
    }
    i == count && a.operand(source, count).is_none() && a.operand(target, count).is_none()
}

fn bind<A: Values, M: Names>(a: &A, model: &M, key: M::Key, scope: &mut Scope, source: &A::S, target: &A::S, index: usize) -> bool {
    let Some(l) = a.binder(source, index) else { return false };
    let Some(r) = a.binder(target, index) else { return false };
    let binding = model.binding(key, l.site, Role::Binder);
    if l.field != r.field {
        return false;
    }
    let valid = if let Some((l, site)) = a.binder_type(source, index) {
        let Some((r, _)) = a.binder_type(target, index) else { return false };
        types::equivalent(a, model, key, l, site, r)
    } else {
        a.binder_type(target, index).is_none()
    };
    valid && binder_name(model, key, scope, binding, l.name, r.name)
}

pub(crate) fn binder_name<M: Names>(
    model: &M,
    key: M::Key,
    scope: &mut Scope,
    binding: Binding<'_>,
    left: &[u8],
    right: &[u8],
) -> bool {
    match binding {
        Binding::Local(id) => declare(model, key, scope, id, right),
        Binding::Entry(name) => name == left && name == right,
        _ => false,
    }
}

fn nominal_binding<A: Values, M: Names>(a: &A, model: &M, key: M::Key, source: &A::S) -> bool {
    let Some((name, site)) = a.call(source) else { return false };
    term::nominal_call(model, key, site, name)
}

fn cast_binding<A: Values, M: Names>(a: &A, model: &M, key: M::Key, scope: &mut Scope, source: &A::S, target: &A::S) -> bool {
    let Some(l) = a.operand(source, 0) else { return false };
    let Some(r) = a.operand(target, 0) else { return false };
    let head = a.head(r);
    if !matches!(head.kind, Kind::Call) || head.name != BYTE32 || head.arity != 1 || a.modifier(target, 0).is_some() {
        return false;
    }
    let Some((_, actual)) = a.child(r, 0) else { return false };
    term::equivalent(a, model, key, scope, l, actual) && bind(a, model, key, scope, source, target, 0)
}
