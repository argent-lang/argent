//! Check the four statements emitted for one `p2sh_input` declaration.

use alloc::vec::Vec;

use crate::ast::{Expr, Op, Read, Sil, Stmt, Ty, active, named, unary};

pub enum Identity {
    Dynamic,
    Fixed(Vec<u8>),
}

pub trait Syntax: Sil {
    /// The custom type name of a scalar variable declaration.
    fn custom_type<'a>(&self, stmt: &'a Self::S) -> Option<&'a [u8]>;
    /// The name and immediate arguments of a `new` expression.
    fn constructor<'a>(&self, expr: &'a Self::E) -> Option<(&'a [u8], &'a [Self::E])>;
    /// Resolve an authored hash operand. For a fixed actor, report the Sil
    /// name of its script binding. An unresolved fixed actor must fail.
    fn identity(&self, expr: &Self::E) -> Option<Identity>;
}

pub struct Checked<'a, E> {
    pub next: usize,
    pub index: (&'a E, &'a E),
    pub hash: Option<(&'a E, &'a E)>,
}

pub(super) fn is_binding<A: Syntax>(a: &A, source: &A::S) -> bool {
    let Some(ty) = a.custom_type(source) else { return false };
    let source_ty: &[u8] = b"p2sh_input";
    ty == source_ty
}

fn not_active<A: Sil>(a: &A, stmt: &A::S, name: &[u8]) -> bool {
    let Stmt::Require(expr) = a.stmt(stmt) else { return false };
    let Expr::Binary(Op::Ne, left, right) = a.expr(expr) else { return false };
    named(a, left, name) && active(a, right)
}

fn script_length<A: Sil>(a: &A, stmt: &A::S, name: &[u8]) -> bool {
    let Stmt::Require(expr) = a.stmt(stmt) else { return false };
    let Expr::Binary(Op::Eq, left, right) = a.expr(expr) else { return false };
    let Some(index) = unary(a, left, b"OpTxInputSpkLen") else { return false };
    // 2 version bytes plus the 35-byte P2SH script. The opcode also checks
    // that the index is in range.
    named(a, index, name) && matches!(a.expr(right), Expr::Int(37))
}

fn expected_script<'a, A: Sil>(a: &A, stmt: &'a A::S, name: &[u8]) -> Option<&'a A::E> {
    let Stmt::Require(expr) = a.stmt(stmt) else { return None };
    let Expr::Binary(Op::Eq, left, right) = a.expr(expr) else { return None };
    let Some(spk) = unary(a, left, b"byte[]") else { return None };
    let Expr::Indexed(Read::InputScriptPubKey, index) = a.expr(spk) else { return None };
    if !named(a, index, name) {
        return None;
    }
    unary(a, right, b"byte[]")
}

/// Consume one initialized `int` declaration and the three adjacent guards
/// at `offset`. The caller must compare both returned operand pairs in the
/// enclosing expression context and validate any referenced fixed script.
pub fn check<'a, A: Syntax>(a: &A, source: &'a A::S, target: &'a [A::S], offset: usize) -> Option<Checked<'a, A::E>> {
    if !is_binding(a, source) || offset > target.len() || target.len() - offset < 4 {
        return None;
    }
    let Stmt::Let(name, _, Some(init)) = a.stmt(source) else { return None };
    let Expr::Call(callee, args) = a.expr(init) else { return None };
    let bind_input: &[u8] = b"bind_input";
    if callee != bind_input || args.len() != 2 {
        return None;
    }
    let Stmt::Let(target_name, Ty::Int, Some(index)) = a.stmt(&target[offset]) else { return None };
    if name != target_name || !not_active(a, &target[offset + 1], name) || !script_length(a, &target[offset + 2], name) {
        return None;
    }
    let Some(script) = expected_script(a, &target[offset + 3], name) else { return None };
    let Some(identity) = a.identity(&args[0]) else { return None };
    let hash = match identity {
        Identity::Dynamic => {
            let Some((constructor, operands)) = a.constructor(script) else { return None };
            let p2sh: &[u8] = b"ScriptPubKeyP2SH";
            if constructor != p2sh || operands.len() != 1 {
                return None;
            }
            Some((&args[0], &operands[0]))
        }
        Identity::Fixed(fixed_spk) => {
            if !named(a, script, &fixed_spk) {
                return None;
            }
            None
        }
    };
    Some(Checked { next: offset + 4, index: (&args[1], index), hash })
}
