//! Entry template and authenticated expansion checks over retained Sil.
//!
//! # Assumptions
//!
//! Readers faithfully expose retained nodes, resolved names and types, the
//! entry's template uses, and linked template hashes. Sil primitive behavior
//! is assumed. The chosen route cuts, family membership and slot order, and
//! transition edges are certificate inputs. Their global consistency with
//! the source route graph and the emitted artifact is a separate obligation.
//! Locally, the checker relates the physical prefix and witness claims to
//! those inputs, including opening widths, providers and exact offsets.

use crate::ast::{Expr, Op, Program, Sil, Stmt, Ty, bytes, named, unary};
use crate::generated_names::RESERVED_GENERATED_PREFIX;

mod expansion;
mod layout;
mod templates;

pub use expansion::{Expansion, ExpansionWitness, PackedField, PackedType, expansion};
pub use layout::{RouteActor, RouteLeaf, RouteName};
pub use templates::{Alias, Family, Imported, Opening, Slot, Target, Template, TemplatePlan, templates};
pub(super) use templates::{local_aliases, template_bindings};

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum LocalType {
    Int,
    Temporal,
    Boolean,
    Byte,
    Pubkey,
    Sig,
    Datasig,
    FixedBytes(usize),
    Other,
}

/// Additional one-node views used by these checks.
pub trait Syntax: Program {
    fn local_type(&self, stmt: &Self::S) -> LocalType;
    fn index<'a>(&self, expr: &'a Self::E) -> Option<(&'a Self::E, &'a Self::E)>;
    fn field_type(&self, contract: &Self::Contract, at: usize) -> Ty;
    fn field_value<'a>(&self, contract: &'a Self::Contract, at: usize) -> Option<&'a Self::E>;
    fn constructor_type(&self, contract: &Self::Contract, at: usize) -> Ty;
}

pub fn route_prefix<A: Syntax>(a: &A, contract: &A::Contract, owner: &[u8], cut: &[RouteLeaf], families: &[Family]) -> bool {
    let Some(end) = layout::route_fields(a, contract, owner, cut, families) else { return false };
    authored_fields(a, contract, end) && authored_params(a, contract, end)
}

fn initialized_field<A: Syntax>(a: &A, contract: &A::Contract, at: usize, initializer: &[u8], width: usize) -> bool {
    let Some(init) = a.field_value(contract, at) else { return false };
    let Some(parameter) = a.contract_param(contract, at) else { return false };
    parameter == initializer
        && fixed_width(a.field_type(contract, at), width)
        && fixed_width(a.constructor_type(contract, at), width)
        && named(a, init, parameter)
}

fn fixed_width(ty: Ty, width: usize) -> bool {
    match ty {
        Ty::FixedBytes(len) => len == width,
        _ => false,
    }
}

// Generated route fields must be a prefix of both declarations.
fn authored_fields<A: Program>(a: &A, contract: &A::Contract, mut i: usize) -> bool {
    while i < a.fields_len(contract) {
        let Some(name) = a.field(contract, i) else { return false };
        if reserved(name) {
            return false;
        }
        i += 1;
    }
    true
}

fn authored_params<A: Program>(a: &A, contract: &A::Contract, mut i: usize) -> bool {
    while i < a.contract_params_len(contract) {
        let Some(name) = a.contract_param(contract, i) else { return false };
        if reserved(name) {
            return false;
        }
        i += 1;
    }
    true
}

fn reserved(name: &[u8]) -> bool {
    let prefix = const { RESERVED_GENERATED_PREFIX.as_bytes() };
    name.len() >= prefix.len() && &name[..prefix.len()] == prefix
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Error {
    Templates,
    Expansion,
}

pub fn dispatch_end(has_bus: bool, serves: bool, leader_guard: bool) -> usize {
    if !has_bus {
        0
    } else if !serves {
        1
    } else if leader_guard {
        4
    } else {
        2
    }
}

/// Standalone gate for the two prelude segments. The caller establishes the
/// dispatch cursor. For expansion the standalone gate locates the first
/// unconditional authentication after templates and checks the full contiguous
/// segment. A complete entry cursor should call [expansion] at its own position
/// after consuming the input and observation segments.
#[allow(clippy::too_many_arguments, reason = "Keep the independently borrowed inputs explicit for extraction")]
pub fn check<A: Syntax>(
    a: &A,
    contract: &A::Contract,
    func: &A::Func,
    start: usize,
    families: &[Family],
    plan: &TemplatePlan,
    expansions: &[Expansion],
    witnesses: &[ExpansionWitness],
) -> Result<(), Error> {
    let Some(after_templates) = templates(a, contract, func, start, families, plan) else { return Err(Error::Templates) };
    let Some(at) = expansion::start(a, a.body(func), after_templates, expansions) else { return Err(Error::Expansion) };
    if expansion(a, contract, func, at, expansions, witnesses).is_none() {
        return Err(Error::Expansion);
    }
    Ok(())
}

fn local<'a, A: Sil>(a: &A, body: &'a [A::S], at: usize, name: &[u8]) -> Option<&'a A::E> {
    if at >= body.len() {
        return None;
    }
    let Stmt::Let(actual, _, Some(value)) = a.stmt(&body[at]) else { return None };
    if actual == name { Some(value) } else { None }
}

fn digest<A: Sil>(a: &A, body: &[A::S], at: usize, preimage: &[u8], commitment: &[u8]) -> bool {
    if at >= body.len() {
        return false;
    }
    let Stmt::Require(expr) = a.stmt(&body[at]) else { return false };
    let Expr::Binary(Op::Eq, left, right) = a.expr(expr) else { return false };
    let Some(cast) = unary(a, left, b"blake3") else { return false };
    let Some(buffer) = unary(a, cast, b"byte[]") else { return false };
    named(a, buffer, preimage) && named(a, right, commitment)
}

fn int<A: Sil>(a: &A, e: &A::E, value: usize) -> bool {
    value <= i64::MAX as usize && matches!(a.expr(e), Expr::Int(n) if n == value as i64)
}

fn slice<A: Sil>(a: &A, expr: &A::E, name: &[u8], start: usize, end: usize) -> bool {
    let Expr::Slice(source, lo, hi) = a.expr(expr) else { return false };
    named(a, source, name) && int(a, lo, start) && int(a, hi, end)
}

fn parameter<A: Program>(a: &A, func: &A::Func, name: &[u8], width: Option<usize>) -> bool {
    let mut seen = false;
    let mut i = 0;
    while i < a.params_len(func) {
        let Some((actual, ty)) = a.param(func, i) else { return false };
        if actual == name {
            let Some(width) = width else { return false };
            if seen || !fixed_width(ty, width) {
                return false;
            }
            seen = true;
        }
        i += 1;
    }
    seen == width.is_some()
}

fn state_field<A: Syntax>(a: &A, contract: &A::Contract, name: &[u8], width: Option<usize>) -> bool {
    let mut seen = false;
    let mut i = 0;
    while i < a.fields_len(contract) {
        let Some(actual) = a.field(contract, i) else { return false };
        if actual == name {
            let Some(width) = width else { return false };
            if seen || !fixed_width(a.field_type(contract, i), width) {
                return false;
            }
            seen = true;
        }
        i += 1;
    }
    seen == width.is_some()
}

fn constant<A: Program>(a: &A, contract: &A::Contract, name: &[u8], width: Option<usize>, expected: Option<&[u8]>) -> bool {
    let mut seen = false;
    let mut i = 0;
    while i < a.constants_len(contract) {
        let Some((actual, ty, value)) = a.constant(contract, i) else { return false };
        if actual == name {
            let Some(width) = width else { return false };
            if seen || !fixed_width(ty, width) {
                return false;
            }
            let Some(literal) = bytes(a, value) else { return false };
            if literal.len() != width {
                return false;
            }
            if let Some(expected) = expected
                && &*literal != expected
            {
                return false;
            }
            seen = true;
        }
        i += 1;
    }
    seen == width.is_some()
}

/// Keep the retained entry's argument and state bindings intact before the
/// first authored statement, including compiler-generated incoming names.
pub fn incoming<A: Program>(a: &A, contract: &A::Contract, func: &A::Func, body: &[A::S], end: usize) -> bool {
    end <= body.len() && incoming_params(a, func, body, end) && incoming_fields(a, contract, body, end)
}

fn incoming_params<A: Program>(a: &A, func: &A::Func, body: &[A::S], end: usize) -> bool {
    let mut i = 0;
    while i < a.params_len(func) {
        let Some((name, _)) = a.param(func, i) else { return false };
        if !unchanged(a, body, end, name) {
            return false;
        }
        i += 1;
    }
    true
}

fn incoming_fields<A: Program>(a: &A, contract: &A::Contract, body: &[A::S], end: usize) -> bool {
    let mut i = 0;
    while i < a.fields_len(contract) {
        let Some(name) = a.field(contract, i) else { return false };
        if !unchanged(a, body, end, name) {
            return false;
        }
        i += 1;
    }
    true
}

fn unchanged<A: Sil>(a: &A, body: &[A::S], end: usize, name: &[u8]) -> bool {
    let mut i = 0;
    while i < end {
        if !crate::ast::preserves(a, &body[i], name) {
            return false;
        }
        i += 1;
    }
    true
}

fn unique_local<A: Syntax>(a: &A, contract: &A::Contract, func: &A::Func, at: usize, name: &[u8]) -> bool {
    parameter(a, func, name, None)
        && state_field(a, contract, name, None)
        && constant(a, contract, name, None, None)
        && no_other_write(a, a.body(func), at, name)
}

fn no_other_write<A: Sil>(a: &A, body: &[A::S], at: usize, name: &[u8]) -> bool {
    let mut i = 0;
    while i < body.len() {
        if i != at && !preserves_value(a, &body[i], name) {
            return false;
        }
        i += 1;
    }
    true
}

// After the local is initialized, exiting the entry does not overwrite it.
fn preserves_value<A: Sil>(a: &A, stmt: &A::S, name: &[u8]) -> bool {
    match a.stmt(stmt) {
        Stmt::Return => true,
        Stmt::Block(body) | Stmt::If(body, None) => no_other_write(a, body, body.len(), name),
        Stmt::If(yes, Some(no)) => no_other_write(a, yes, yes.len(), name) && no_other_write(a, no, no.len(), name),
        Stmt::For { ident, body, .. } => ident != name && no_other_write(a, body, body.len(), name),
        _ => crate::ast::preserves(a, stmt, name),
    }
}
