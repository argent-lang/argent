//! Borrowed one-node views. Readers report syntax, including order and names.
//! All interpretation of that syntax belongs in this crate.
pub use crate::expression::Op;
use alloc::vec::Vec;

use crate::generated_names;

pub const COV: &[u8] = const { generated_names::COV_ID.as_bytes() };

/// Type syntax used by the checks. `Other` carries no type identity.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Ty {
    Int,
    Bool,
    CovId,
    P2sh,
    Bytes,
    FixedBytes(usize),
    Other,
}

// Keep the comparison outside `Ty`'s namespace, where extraction would
// resolve Lean's `Bool` result type to the `Ty::Bool` constructor.
fn same_type(left: Ty, right: Ty) -> bool {
    match left {
        Ty::Int => matches!(right, Ty::Int),
        Ty::Bool => matches!(right, Ty::Bool),
        Ty::CovId => matches!(right, Ty::CovId),
        Ty::P2sh => matches!(right, Ty::P2sh),
        Ty::Bytes => matches!(right, Ty::Bytes),
        Ty::FixedBytes(left) => matches!(right, Ty::FixedBytes(right) if left == right),
        Ty::Other => matches!(right, Ty::Other),
    }
}

pub enum Read {
    InputValue,
    OutputValue,
    InputScriptPubKey,
    OutputScriptPubKey,
    Other,
}
pub enum Expr<'a, E> {
    Int(i64),
    Bool(bool),
    Byte(u8),
    Ident(&'a [u8]),
    Field(&'a E, &'a [u8]),
    Binary(Op, &'a E, &'a E),
    Not(&'a E),
    Call(&'a [u8], &'a [E]),
    ActiveInputIndex,
    Indexed(Read, &'a E),
    Length(&'a E),
    Slice(&'a E, &'a E, &'a E),
    Array(Ty, &'a [E]),
    Other,
}
pub enum Stmt<'a, S, E> {
    Let(&'a [u8], Ty, Option<&'a E>),
    Require(&'a E),
    Assign(&'a [u8]),
    Tuple(&'a [u8], &'a [u8]),
    MultiAssign(usize),
    Call(&'a [u8], &'a [E]),
    Block(&'a [S]),
    If(&'a [S], Option<&'a [S]>),
    For { ident: &'a [u8], start: &'a E, end: &'a E, max: &'a E, body: &'a [S] },
    Return,
    Console,
    RequireAgeDaa,
    RequireTxDaa,
    RequireTxTime,
}

/// Read one node at a time. Child references and slices borrow the original
/// nodes, and repeated reads of a node must give the same view.
pub trait Sil {
    type S;
    type E;
    fn stmt<'a>(&self, s: &'a Self::S) -> Stmt<'a, Self::S, Self::E>;
    fn expr<'a>(&self, e: &'a Self::E) -> Expr<'a, Self::E>;
    /// Binding names in syntax order. Called only for
    /// `Stmt::MultiAssign(n)`, indices `0..n` must all yield a name.
    fn write_name<'a>(&self, s: &'a Self::S, index: usize) -> Option<&'a [u8]>;
}

/// The paired program reader adds generated declarations to the source reader.
/// Both sides share one Sil node type, including authored inline expressions.
pub trait Program: Source {
    type Func;
    type Contract;
    fn body<'a>(&self, f: &'a Self::Func) -> &'a [Self::S];
    fn params_len(&self, f: &Self::Func) -> usize;
    fn param<'a>(&self, f: &'a Self::Func, i: usize) -> Option<(&'a [u8], Ty)>;
    fn constants_len(&self, c: &Self::Contract) -> usize;
    fn constant<'a>(&self, c: &'a Self::Contract, i: usize) -> Option<(&'a [u8], Ty, &'a Self::E)>;
    fn funcs<'a>(&self, c: &'a Self::Contract) -> &'a [Self::Func];
    fn func_name<'a>(&self, f: &'a Self::Func) -> &'a [u8];
    fn entrypoint(&self, f: &Self::Func) -> bool;
    fn contract_name<'a>(&self, c: &'a Self::Contract) -> &'a [u8];
    fn fields_len(&self, c: &Self::Contract) -> usize;
    fn field<'a>(&self, c: &'a Self::Contract, i: usize) -> Option<&'a [u8]>;
    fn contract_params_len(&self, c: &Self::Contract) -> usize;
    fn contract_param<'a>(&self, c: &'a Self::Contract, i: usize) -> Option<&'a [u8]>;
}
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Kind {
    Leader,
    Delegate,
}
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Cardinality {
    One,
    Range,
}
pub enum Emits<'a, O> {
    None,
    Dynamic(&'a [u8]),
    Outputs(&'a [O]),
}
pub enum Authored<'a, A, S, R> {
    Sil(&'a S),
    Serve,
    Become(&'a [R]),
    If(&'a A, Option<&'a A>),
    Block(&'a [A]),
    ForeignBecome,
    UnsafeBecome,
}

/// Authored entry syntax and its declared handles and parameters.
pub trait Source: Sil {
    type Entry;
    type Input;
    type Output;
    type Auth;
    type Route;
    fn kind(&self, entry: &Self::Entry) -> Kind;
    fn entry_name<'a>(&self, entry: &'a Self::Entry) -> &'a [u8];
    fn inputs<'a>(&self, entry: &'a Self::Entry) -> &'a [Self::Input];
    fn input<'a>(&self, input: &'a Self::Input) -> (&'a [u8], Cardinality);
    fn emits<'a>(&self, entry: &'a Self::Entry) -> Emits<'a, Self::Output>;
    fn output<'a>(&self, output: &'a Self::Output) -> (&'a [u8], Cardinality);
    fn source_params_len(&self, entry: &Self::Entry) -> usize;
    fn source_param<'a>(&self, entry: &'a Self::Entry, i: usize) -> Option<(&'a [u8], Ty)>;
    fn authored<'a>(&self, s: &'a Self::Auth) -> Authored<'a, Self::Auth, Self::S, Self::Route>;
}
/// Resolved range bounds, including named constants, indexed by declaration
/// position. The accompanying name lets callers check the source handle.
pub trait Bounds {
    fn input_bounds(&self, i: usize) -> Option<(&[u8], i64, i64)>;
    fn output_bounds(&self, i: usize) -> Option<(&[u8], i64, i64)>;
}

pub fn generated(stem: &[u8], suffix: &[u8]) -> Vec<u8> {
    let mut bytes = const { generated_names::RESERVED_GENERATED_PREFIX.as_bytes() }.to_vec();
    bytes.extend_from_slice(stem);
    bytes.extend_from_slice(suffix);
    bytes
}

pub fn active<A: Sil>(a: &A, e: &A::E) -> bool {
    matches!(a.expr(e), Expr::ActiveInputIndex)
}

pub fn named<A: Sil>(a: &A, e: &A::E, id: &[u8]) -> bool {
    matches!(a.expr(e), Expr::Ident(name) if name == id)
}

pub fn unary<'a, A: Sil>(a: &A, e: &'a A::E, op: &[u8]) -> Option<&'a A::E> {
    let Expr::Call(name, args) = a.expr(e) else { return None };
    if name == op && args.len() == 1 { Some(&args[0]) } else { None }
}

/// Read a fixed-size byte literal whose declared size matches its elements.
pub fn bytes<A: Sil>(a: &A, e: &A::E) -> Option<Vec<u8>> {
    let Expr::Array(Ty::FixedBytes(size), values) = a.expr(e) else { return None };
    if size != values.len() {
        return None;
    }
    let mut result = Vec::with_capacity(size);
    let mut i = 0;
    while i < values.len() {
        let Expr::Byte(byte) = a.expr(&values[i]) else { return None };
        result.push(byte);
        i += 1;
    }
    Some(result)
}

/// A successful execution reaches the next statement with this local untouched.
pub fn preserves<A: Sil>(a: &A, s: &A::S, id: &[u8]) -> bool {
    reaches_next(a, s, Some(id))
}

/// A successful execution reaches the next statement. Sil calls pass values,
/// and a failing call or requirement cannot skip a check and still succeed.
pub fn falls_through<A: Sil>(a: &A, s: &A::S) -> bool {
    reaches_next(a, s, None)
}

// Compare slices directly so the extracted checker uses the byte equality model.
fn writes(name: &[u8], protected: Option<&[u8]>) -> bool {
    match protected {
        None => false,
        Some(id) => name == id,
    }
}

fn reaches_next<A: Sil>(a: &A, s: &A::S, protected: Option<&[u8]>) -> bool {
    match a.stmt(s) {
        Stmt::Let(name, _, _) | Stmt::Assign(name) => !writes(name, protected),
        Stmt::Tuple(left, right) => !writes(left, protected) && !writes(right, protected),
        Stmt::MultiAssign(count) => {
            let mut i = 0;
            while i < count {
                let Some(name) = a.write_name(s, i) else { return false };
                if writes(name, protected) {
                    return false;
                }
                i += 1;
            }
            true
        }
        Stmt::Block(body) => body_reaches_next(a, body, protected),
        Stmt::If(then_branch, else_branch) => {
            body_reaches_next(a, then_branch, protected)
                && match else_branch {
                    Some(body) => body_reaches_next(a, body, protected),
                    None => true,
                }
        }
        Stmt::For { ident, body, .. } => !writes(ident, protected) && body_reaches_next(a, body, protected),
        Stmt::Return => false,
        Stmt::Require(_) | Stmt::Call(_, _) | Stmt::Console | Stmt::RequireAgeDaa | Stmt::RequireTxDaa | Stmt::RequireTxTime => true,
    }
}

pub(crate) fn body_reaches_next<A: Sil>(a: &A, body: &[A::S], protected: Option<&[u8]>) -> bool {
    let mut i = 0;
    while i < body.len() {
        if !reaches_next(a, &body[i], protected) {
            return false;
        }
        i += 1;
    }
    true
}

/// Require one top-level initialized definition. A nested write or a return
/// anywhere in the body invalidates the binding.
#[expect(clippy::question_mark, reason = "The pinned Aeneas model has no implementation for Option's Try::branch")]
pub fn binding<'a, A: Sil>(a: &A, body: &'a [A::S], id: &[u8], ty: Ty) -> Option<(usize, &'a A::E)> {
    let Some(position) = binding_position(a, body, id, ty) else { return None };
    // Keep only the position in the scan and borrow the initializer from its stable view afterward.
    let Stmt::Let(_, _, Some(expr)) = a.stmt(&body[position]) else { return None };
    Some((position, expr))
}

fn binding_position<A: Sil>(a: &A, body: &[A::S], id: &[u8], ty: Ty) -> Option<usize> {
    let mut found = None;
    let mut i = 0;
    while i < body.len() {
        let stmt = &body[i];
        if !preserves(a, stmt, id) {
            let Stmt::Let(name, actual, Some(_)) = a.stmt(stmt) else { return None };
            if !(name == id && same_type(actual, ty)) || found.is_some() {
                return None;
            }
            found = Some(i);
        }
        i += 1;
    }
    found
}
