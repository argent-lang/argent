//! Validate the first dispatch argument and its unconditional frame and selector checks.

use alloc::vec::Vec;
use core::cmp::Ordering;

use crate::ast::{self, Authored, Expr, Op, Program, Sil, Source, Stmt, Ty};
use crate::bus;
use crate::generated_names::{DISPATCH_BUS, fixed_bytes};

use super::leader;

/// Read resolved source facts for one entry. Statement positions are the
/// authored body's indices. A method lookup reports the interface binding
/// at that site and the layout obtained from its declared codec schema.
pub trait Dispatch: super::Model {
    type Auth;

    fn authored(&self, entry: &Self::EntryModel) -> Option<&[Self::Auth]>;
    fn method_at(&self, entry: &Self::EntryModel, position: usize) -> Option<Method>;

    /// Schema-derived IDs of all declared methods in the ABI table's domain,
    /// sorted lexicographically. Aliases can repeat an ID, and `None` reports an invalid schema.
    fn method_ids(&self) -> Vec<Option<[u8; 32]>>;
}

/// Layout derived by the codec from a resolved method's schema.
pub struct Method {
    pub method_id: [u8; 32],
    pub push_header: Vec<u8>,
    pub statement_len: usize,
}

fn equality<'a, A: Sil>(a: &A, stmt: &'a A::S) -> Option<(&'a A::E, &'a A::E)> {
    let Stmt::Require(expr) = a.stmt(stmt) else { return None };
    let Expr::Binary(Op::Eq, left, right) = a.expr(expr) else { return None };
    let Some(left) = ast::unary(a, left, b"byte[]") else { return None };
    let Some(right) = ast::unary(a, right, b"byte[]") else { return None };
    Some((left, right))
}

// A serving parameter appends the canonical decimal ordinal to the bus name.
// Compare the digits from the end so no formatted name needs to be allocated.
fn bus_name(name: &[u8], base: &[u8], ordinal: Option<usize>) -> bool {
    let Some(mut ordinal) = ordinal else { return name == base };
    let prefix = base.len();
    if prefix >= name.len() || &name[..prefix] != base || name[prefix] != b'_' {
        return false;
    }
    let digits_start = prefix + 1;
    let mut end = name.len();
    let mut matched = false;
    while end > digits_start {
        end -= 1;
        if name[end] != b'0' + (ordinal % 10) as u8 {
            break;
        }
        ordinal /= 10;
        if ordinal == 0 {
            matched = end == digits_start;
            break;
        }
    }
    matched
}

fn unique_parameter<A: Program>(a: &A, target: &A::Func, name: &[u8]) -> bool {
    let count = a.params_len(target);
    let mut i = 1;
    while i < count {
        let Some((other, _)) = a.param(target, i) else { return false };
        if other == name {
            return false;
        }
        i += 1;
    }
    true
}

fn frame_read<A: Sil>(a: &A, expr: &A::E) -> Option<(bool, i64, i64)> {
    let Expr::Call(name, args) = a.expr(expr) else { return None };
    let reader: &[u8] = b"OpTxInputScriptSigSubstr";
    if name != reader || args.len() != 3 {
        return None;
    }
    let Expr::Int(start) = a.expr(&args[1]) else { return None };
    let Expr::Int(end) = a.expr(&args[2]) else { return None };
    Some((ast::active(a, &args[0]), start, end))
}

fn check_frame<'a, A: Program>(a: &A, target: &'a A::Func, method: Option<(&Method, usize)>, base: &[u8]) -> Option<&'a [u8]> {
    let body = a.body(target);
    if body.is_empty() {
        return None;
    }
    let Some((read, push)) = equality(a, &body[0]) else { return None };
    let Some((active, start, end)) = frame_read(a, read) else { return None };
    let Expr::Binary(Op::Add, left, right) = a.expr(push) else { return None };
    let Some(literal) = ast::bytes(a, left) else { return None };
    let Some((first, Ty::Bytes)) = a.param(target, 0) else { return None };
    let (header, width, ordinal): (&[u8], u32, _) = match method {
        Some((method, ordinal)) => {
            if method.statement_len > u32::MAX as usize {
                return None;
            }
            (&method.push_header, method.statement_len as u32, Some(ordinal))
        }
        None => (&[0], 0, None),
    };
    let bound = bus_name(first, base, ordinal) && unique_parameter(a, target, first) && ast::named(a, right, first);
    if bus::frame(header, width, &literal, active, bound, start, end) { Some(first) } else { None }
}

// The selector immediately follows the frame check or the service's two
// leader-guard statements. Neither may write the bus before its slice is read.
fn selector_position<A: Sil>(a: &A, body: &[A::S], parameter: &[u8]) -> Option<usize> {
    if body.len() < 2 {
        return None;
    }
    match a.stmt(&body[1]) {
        Stmt::Require(_) => Some(1),
        Stmt::Let(name, _, _) => {
            if name == parameter || body.len() < 4 {
                return None;
            }
            let Stmt::Require(_) = a.stmt(&body[2]) else { return None };
            Some(3)
        }
        _ => None,
    }
}

// Keep the selector test expanded in the standalone proof root.
macro_rules! selector_matches {
    ($a:expr, $stmt:expr, $method:expr, $parameter:expr) => {{
        let Some((slice, expected)) = equality($a, $stmt) else { return false };
        let Expr::Slice(buffer, start, end) = $a.expr(slice) else { return false };
        let Expr::Int(start) = $a.expr(start) else { return false };
        let Expr::Int(end) = $a.expr(end) else { return false };
        let first = ast::named($a, buffer, $parameter);
        let Some(expected) = ast::bytes($a, expected) else { return false };
        bus::selector(&$method.method_id, &expected, first, start, end)
    }};
}

fn check_selector<A: Program>(a: &A, target: &A::Func, method: &Method, parameter: &[u8]) -> bool {
    let body = a.body(target);
    let Some(position) = selector_position(a, body, parameter) else { return false };
    selector_matches!(a, &body[position], method, parameter)
}

fn selector_at<A: Sil>(a: &A, stmt: &A::S, method: &Method, parameter: &[u8]) -> bool {
    selector_matches!(a, stmt, method, parameter)
}

fn compare_ids(left: &[u8; 32], right: &[u8; 32]) -> Ordering {
    let mut i = 0;
    while i < 32 {
        if left[i] < right[i] {
            return Ordering::Less;
        }
        if left[i] > right[i] {
            return Ordering::Greater;
        }
        i += 1;
    }
    Ordering::Equal
}

// In sorted order, every distinct ID precedes its aliases.
fn ordinal(ids: &[Option<[u8; 32]>], method_id: &[u8; 32]) -> Option<usize> {
    let mut preceding = 0;
    let mut previous = None;
    let mut i = 0;
    while i < ids.len() {
        let candidate = ids[i];
        let Some(id) = candidate else { return None };
        let distinct = match previous {
            Some(prev) => match compare_ids(&prev, &id) {
                Ordering::Greater => return None,
                Ordering::Equal => false,
                Ordering::Less => true,
            },
            None => true,
        };
        if distinct && matches!(compare_ids(&id, method_id), Ordering::Less) {
            preceding += 1;
        }
        previous = Some(id);
        i += 1;
    }
    Some(preceding)
}

fn is_serve<A: Source>(a: &A, statement: &A::Auth) -> bool {
    let Authored::Serve = a.authored(statement) else { return false };
    true
}

// Only a unique top-level serve statement supplies a method layout.
fn serve_position<A: Source>(a: &A, body: &[A::Auth]) -> Option<Option<usize>> {
    let mut serve = None;
    let mut i = 0;
    while i < body.len() {
        if is_serve(a, &body[i]) {
            if serve.is_some() {
                return None;
            }
            serve = Some(i);
        }
        i += 1;
    }
    Some(serve)
}

pub fn check<A: Program, M: Dispatch<Auth = A::Auth>>(
    a: &A,
    dispatch: &M,
    entry: &M::EntryModel,
    body: &[A::Auth],
    target: &A::Func,
) -> bool {
    if !dispatch.has_bus() {
        return true;
    }
    let base = fixed_bytes!(DISPATCH_BUS);
    let Some(serve) = serve_position(a, body) else { return false };
    match serve {
        Some(position) => {
            let Some(method) = dispatch.method_at(entry, position) else { return false };
            let Some(ordinal) = ordinal(&dispatch.method_ids(), &method.method_id) else { return false };
            let Some(parameter) = check_frame(a, target, Some((&method, ordinal)), base) else { return false };
            // The selector and the service must read the payload checked by the first guard.
            if !ast::body_reaches_next(a, a.body(target), Some(parameter)) {
                return false;
            }
            check_selector(a, target, &method, parameter)
        }
        None => check_frame(a, target, None, base).is_some(),
    }
}

/// Consume the frame, source-required leader guard and selector in order.
pub(super) fn prefix<A: Program, M: Dispatch<Auth = A::Auth>>(
    a: &A,
    dispatch: &M,
    entry: &M::EntryModel,
    authored: &[A::Auth],
    target: &A::Func,
    policy: leader::Prelude,
) -> Option<usize> {
    let body = a.body(target);
    if !dispatch.has_bus() {
        return if matches!(policy, leader::Prelude::NoSelector) { leader::check(a, body, 0, policy) } else { None };
    }
    let base = fixed_bytes!(DISPATCH_BUS);
    let Some(serve) = serve_position(a, authored) else { return None };
    match (serve, &policy) {
        (None, leader::Prelude::NoSelector) => {
            let Some(_) = check_frame(a, target, None, base) else { return None };
            leader::check(a, body, 1, policy)
        }
        (Some(position), leader::Prelude::Selector | leader::Prelude::GuardedSelector) => {
            let Some(method) = dispatch.method_at(entry, position) else { return None };
            let Some(ordinal) = ordinal(&dispatch.method_ids(), &method.method_id) else { return None };
            let Some(parameter) = check_frame(a, target, Some((&method, ordinal)), base) else { return None };
            let Some(selector) = leader::check(a, body, 1, policy) else { return None };
            if selector_at(a, &body[selector], &method, parameter) { Some(selector + 1) } else { None }
        }
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::ordinal;

    #[test]
    fn dispatch_ordinal_validates_the_sorted_table_and_counts_aliases_once() {
        let low = [0; 32];
        let mut high = low;
        high[31] = 1;
        let ids = [Some(low), Some(low), Some(high), Some(high)];
        assert_eq!(ordinal(&ids, &low), Some(0));
        assert_eq!(ordinal(&ids, &high), Some(1));
        assert_eq!(ordinal(&[Some(high), Some(low)], &high), None);
        assert_eq!(ordinal(&[Some(low), Some(high), None], &high), None);
    }
}
