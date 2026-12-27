//! Recursive comparison of regular authored terms and their retained Sil.
use super::super::terms::{Head, Kind};
use super::{BYTE32, Binding, COV_ID, Names, Role, Scope, Site, Terms, nominal, same_name, same_reference, types};
use crate::check::access;

const SELF: &[u8] = b"self";
const CO_SPENT: &[u8] = b"co_spent";
const COV_INPUT_COUNT: &[u8] = b"OpCovInputCount";

pub(super) fn structure<M: Names>(model: &M, key: M::Key, site: Site, source: &[u8], target: &[u8]) -> bool {
    match model.state_type(key, site) {
        Some(bound) => bound == target,
        None => source == target,
    }
}

pub(super) fn call<M: Names>(model: &M, key: M::Key, site: Site, source: &[u8], target: &[u8]) -> bool {
    match model.binding(key, site, Role::Call) {
        Binding::Named(name) => name == target,
        Binding::Builtin => source == target,
        _ => false,
    }
}

pub(super) fn nominal_call<M: Names>(model: &M, key: M::Key, site: Site, name: &[u8]) -> bool {
    nominal(name) && matches!(model.binding(key, site, Role::Call), Binding::Builtin)
}

pub fn equivalent<A: Terms, M: Names>(a: &A, model: &M, key: M::Key, scope: &Scope, source: &A::E, target: &A::E) -> bool {
    if let Some(env) = &scope.environment {
        match access::check(a, env, source, target) {
            Ok(None) => {}
            Ok(Some(hit)) => return access_children(a, model, key, scope, source, target, hit),
            Err(_) => return false,
        }
    }
    let l = a.head(source);
    let r = a.head(target);
    let site = a.term_site(source);

    // In a selection such as Move[i], Move names the domain. Only the
    // ordinal expression remains at runtime. Ordinary arrays keep both children.
    if matches!(l.kind, Kind::Index) && enum_domain(a, model, key, source) {
        let Some((_, ordinal)) = a.child(source, 1) else { return false };
        return equivalent(a, model, key, scope, ordinal, target);
    }
    match l.kind {
        Kind::And | Kind::Or => return super::dispatch::logical(a, model, key, scope, source, target),
        Kind::Ident => {
            let binding = model.binding(key, site, Role::Value);
            return match binding {
                Binding::EnumVariant(ordinal) => matches!(r.kind, Kind::Int) && r.number == ordinal && r.arity == 0,
                _ => matches!(r.kind, Kind::Ident) && r.arity == 0 && same_reference(binding, l.name, r.name, scope),
            };
        }
        Kind::Field if model.actor_field(key, site) => {
            return matches!(r.kind, Kind::Ident)
                && r.arity == 0
                && self_field(a, source)
                && same_reference(Binding::Named(l.name), l.name, r.name, scope);
        }
        Kind::Call if l.name == CO_SPENT => {
            return l.arity == 1 && approved_co_spent(model, key, site) && co_spent(a, model, key, scope, source, target);
        }
        _ => {}
    }
    if matches!(l.kind, Kind::Call)
        && let Some(method) = model.method(key, site)
    {
        return super::dispatch::call(a, model, key, scope, source, target, &method);
    }
    if l.kind as u8 != r.kind as u8 || l.arity != r.arity || l.number != r.number {
        return false;
    }
    if !head_matches(a, model, key, l, r, source, target) {
        return false;
    }
    children(a, model, key, scope, source, target)
}

fn enum_domain<A: Terms, M: Names>(a: &A, model: &M, key: M::Key, source: &A::E) -> bool {
    let Some((_, base)) = a.child(source, 0) else { return false };
    let head = a.head(base);
    if head.kind as u8 != Kind::Ident as u8 {
        return false;
    }
    model.enum_domain(key, a.term_site(base))
}

fn self_field<A: Terms>(a: &A, expression: &A::E) -> bool {
    let Some((_, receiver)) = a.child(expression, 0) else { return false };
    is_self(a, receiver)
}

fn is_self<A: Terms>(a: &A, receiver: &A::E) -> bool {
    let head = a.head(receiver);
    matches!(head.kind, Kind::Ident) && head.arity == 0 && head.name == SELF
}

fn approved_co_spent<M: Names>(model: &M, key: M::Key, site: Site) -> bool {
    if !model.co_spent(key, site) {
        return false;
    }
    matches!(model.binding(key, site, Role::Call), Binding::Builtin)
}

fn children<A: Terms, M: Names>(a: &A, model: &M, key: M::Key, scope: &Scope, source: &A::E, target: &A::E) -> bool {
    let arity = a.head(source).arity;
    let mut i = 0;
    while i < arity && child(a, model, key, scope, source, target, i) {
        i += 1;
    }
    i == arity
}

fn head_matches<A: Terms, M: Names>(a: &A, model: &M, key: M::Key, l: Head<'_>, r: Head<'_>, source: &A::E, target: &A::E) -> bool {
    let site = a.term_site(source);
    match l.kind {
        Kind::Call => expression_call(model, key, site, l.name, r.name, l.arity),
        Kind::New | Kind::Struct => structure(model, key, site, l.name, r.name),
        Kind::Array => {
            let Some(st) = a.array_type(source) else { return false };
            let Some(tt) = a.array_type(target) else { return false };
            types::equivalent(a, model, key, st, site, tt)
        }
        _ => l.name == r.name,
    }
}

fn expression_call<M: Names>(model: &M, key: M::Key, site: Site, source: &[u8], target: &[u8], arity: usize) -> bool {
    if arity == 1 {
        if nominal_call(model, key, site, source) {
            return target == BYTE32;
        }
        if let Some(name) = model.cast_name(key, site) {
            if model.p2sh_cast(key, site) {
                return target == BYTE32;
            }
            return same_name(&name, target);
        }
    }
    call(model, key, site, source, target)
}

fn child<A: Terms, M: Names>(a: &A, model: &M, key: M::Key, scope: &Scope, source: &A::E, target: &A::E, i: usize) -> bool {
    let Some((lf, lv)) = a.child(source, i) else { return false };
    let Some((rf, rv)) = a.child(target, i) else { return false };
    lf == rf && equivalent(a, model, key, scope, lv, rv)
}

fn co_spent<A: Terms, M: Names>(a: &A, model: &M, key: M::Key, scope: &Scope, source: &A::E, target: &A::E) -> bool {
    let root = a.head(target);
    if !matches!(root.kind, Kind::Gt) || root.arity != 2 {
        return false;
    }
    let Some((_, count)) = a.child(target, 0) else { return false };
    let Some((_, zero)) = a.child(target, 1) else { return false };
    if !cov_input_count(a, count) || !int_zero(a, zero) {
        return false;
    }
    let Some((_, receiver)) = a.child(source, 0) else { return false };
    let Some((_, actual)) = a.child(count, 0) else { return false };
    let Some(raw) = cov_receiver(a, model, key, receiver) else { return false };
    equivalent(a, model, key, scope, raw, actual)
}

fn cov_receiver<'a, A: Terms, M: Names>(a: &A, model: &M, key: M::Key, receiver: &'a A::E) -> Option<&'a A::E> {
    if !is_cov_cast(a, receiver) {
        return Some(receiver);
    }
    if !nominal_call(model, key, a.term_site(receiver), COV_ID) {
        return None;
    }
    let Some((_, raw)) = a.child(receiver, 0) else { return None };
    Some(raw)
}

fn is_cov_cast<A: Terms>(a: &A, expression: &A::E) -> bool {
    let head = a.head(expression);
    matches!(head.kind, Kind::Call) && head.arity == 1 && head.name == COV_ID
}

fn cov_input_count<A: Terms>(a: &A, expression: &A::E) -> bool {
    let head = a.head(expression);
    matches!(head.kind, Kind::Call) && head.arity == 1 && head.name == COV_INPUT_COUNT
}

fn int_zero<A: Terms>(a: &A, expression: &A::E) -> bool {
    let head = a.head(expression);
    matches!(head.kind, Kind::Int) && head.arity == 0 && head.number == 0
}

pub(super) fn consumed<A: Terms, M: Names>(a: &A, model: &M, key: M::Key, scope: &Scope, source: &A::E, target: &A::E) -> bool {
    let Some(env) = &scope.environment else { return false };
    let Ok(Some(hit)) = access::check_dispatch_input(a, env, source, target) else { return false };
    access_children(a, model, key, scope, source, target, hit)
}

fn access_children<A: Terms, M: Names>(
    a: &A,
    model: &M,
    key: M::Key,
    scope: &Scope,
    source: &A::E,
    target: &A::E,
    hit: access::Matched<'_, A::E>,
) -> bool {
    if let Some((x, y)) = hit.pair
        && !equivalent(a, model, key, scope, x, y)
    {
        return false;
    }
    let mut i = 0;
    while i < hit.child_pairs.len() {
        let Some((x, y)) = access::child_pair(a, source, target, hit.child_pairs[i]) else { return false };
        if !equivalent(a, model, key, scope, x, y) {
            return false;
        }
        i += 1;
    }
    true
}
