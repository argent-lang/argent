//! Validate the first dispatch argument and its unconditional frame and selector checks.

use alloc::{collections::BTreeSet, vec::Vec};

use crate::ast::{self, Authored, Expr, Op, Program, Sil, Source, Stmt, Ty};
use crate::bus;

/// Read resolved source facts for one entry. Statement positions are the
/// authored body's indices. A method lookup reports the interface binding
/// at that site and the layout obtained from its declared codec schema.
pub trait Dispatch: super::Model {
    type Auth;

    fn authored(&self, entry: &Self::EntryModel) -> Option<&[Self::Auth]>;
    fn method_at(&self, entry: &Self::EntryModel, position: usize) -> Option<Method>;

    /// Schema-derived IDs of all declared methods in the ABI table's domain.
    /// Order is immaterial, aliases can repeat an ID, and `None` reports an invalid schema.
    fn method_ids(&self) -> impl Iterator<Item = Option<[u8; 32]>>;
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
    Some((ast::unary(a, left, b"byte[]")?, ast::unary(a, right, b"byte[]")?))
}

// A serving parameter appends the canonical decimal ordinal to the bus name.
// Compare the digits from the end so no formatted name needs to be allocated.
fn bus_name(name: &[u8], base: &[u8], ordinal: Option<usize>) -> bool {
    let Some(mut ordinal) = ordinal else { return name == base };
    let Some(mut digits) = name.strip_prefix(base).and_then(|suffix| suffix.strip_prefix(b"_")) else { return false };
    loop {
        let Some((&digit, rest)) = digits.split_last() else { return false };
        if digit != b'0' + (ordinal % 10) as u8 {
            return false;
        }
        ordinal /= 10;
        if ordinal == 0 {
            return rest.is_empty();
        }
        digits = rest;
    }
}

fn frame<'a, A: Program>(a: &A, target: &'a A::Func, method: Option<(&Method, usize)>, base: &[u8]) -> Option<&'a [u8]> {
    let (read, push) = equality(a, a.body(target).first()?)?;
    let Expr::Call(name, [input, start, end]) = a.expr(read) else { return None };
    if name != b"OpTxInputScriptSigSubstr" {
        return None;
    }
    let (Expr::Int(start), Expr::Int(end)) = (a.expr(start), a.expr(end)) else { return None };
    let Expr::Binary(Op::Add, left, right) = a.expr(push) else { return None };
    let literal = ast::bytes(a, left)?;
    let (first, ty) = a.param(target, 0)?;
    let bound = ty == Ty::Bytes
        && bus_name(first, base, method.map(|(_, ordinal)| ordinal))
        && (1..a.params_len(target)).all(|i| a.param(target, i).is_some_and(|(name, _)| name != first))
        && ast::named(a, right, first);
    let (header, width) = match method {
        Some((method, _)) => (method.push_header.as_slice(), method.statement_len.try_into().ok()?),
        None => (&[0][..], 0),
    };
    bus::frame(header, width, &literal, ast::active(a, input), bound, start, end).then_some(first)
}

// The selector immediately follows the frame check or the service's two
// leader-guard statements. Neither may write the bus before its slice is read.
fn selector<A: Program>(a: &A, target: &A::Func, method: &Method, parameter: &[u8]) -> Option<bool> {
    let guard = match a.body(target) {
        [_, stmt, ..] if matches!(a.stmt(stmt), Stmt::Require(_)) => stmt,
        [_, local, guard, stmt, ..]
            if matches!(a.stmt(local), Stmt::Let(name, _, _) if name != parameter) && matches!(a.stmt(guard), Stmt::Require(_)) =>
        {
            stmt
        }
        _ => return None,
    };
    let (slice, expected) = equality(a, guard)?;
    let Expr::Slice(bus, start, end) = a.expr(slice) else { return None };
    let (Expr::Int(start), Expr::Int(end)) = (a.expr(start), a.expr(end)) else { return None };
    let first = ast::named(a, bus, parameter);
    Some(bus::selector(&method.method_id, &ast::bytes(a, expected)?, first, start, end))
}

// The ABI table sorts full method IDs and gives aliases of an ID the same slot.
fn ordinal(dispatch: &impl Dispatch, method_id: &[u8; 32]) -> Option<usize> {
    let mut preceding = BTreeSet::new();
    for id in dispatch.method_ids() {
        let id = id?;
        if &id < method_id {
            preceding.insert(id);
        }
    }
    Some(preceding.len())
}

fn validate<A: Source + Program, M: Dispatch<Auth = A::Auth>>(
    a: &A,
    dispatch: &M,
    entry: &M::EntryModel,
    body: &[A::Auth],
    target: &A::Func,
) -> Option<bool> {
    let base = b"gen__dispatch_bus";
    // Only a unique top-level serve statement supplies a method layout.
    let mut serves = body.iter().enumerate().filter(|(_, s)| matches!(a.authored(s), Authored::Serve));
    let method = match (serves.next(), serves.next()) {
        (None, _) => None,
        (Some((position, _)), None) => Some(dispatch.method_at(entry, position)?),
        _ => return None,
    };

    match method {
        Some(method) => {
            let ordinal = ordinal(dispatch, &method.method_id)?;
            let parameter = frame(a, target, Some((&method, ordinal)), base)?;
            selector(a, target, &method, parameter)
        }
        None => Some(frame(a, target, None, base).is_some()),
    }
}

pub fn check<A: Source + Program, M: Dispatch<Auth = A::Auth>>(
    a: &A,
    dispatch: &M,
    entry: &M::EntryModel,
    body: &[A::Auth],
    target: &A::Func,
) -> bool {
    !dispatch.has_bus() || validate(a, dispatch, entry, body, target) == Some(true)
}
