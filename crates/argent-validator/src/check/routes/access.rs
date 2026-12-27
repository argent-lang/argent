//! Recognize the emitted guard and table slice and follow selector uses to
//! their output checks. Names refer to resolved bindings and reserved locals.

use alloc::vec::Vec;
use core::slice;

use super::Selector;
use crate::ast::{Authored, Expr, Op, Sil, Source, Stmt, Ty, generated, named, preserves, unary};
use crate::check::successor::{ResolvedRoutes, Target};
use crate::routes::{Access, slot_access};

fn natural<A: Sil>(a: &A, e: &A::E) -> Option<usize> {
    let Expr::Int(value) = a.expr(e) else { return None };
    value.try_into().ok()
}

// Read `index op literal`, keeping the five literals for the slot checker.
fn operand<A: Sil>(a: &A, e: &A::E, expected: Op, index: &[u8]) -> Option<usize> {
    let Expr::Binary(op, left, right) = a.expr(e) else { return None };
    if op != expected || !named(a, left, index) {
        return None;
    }
    natural(a, right)
}

fn access<A: Sil>(a: &A, stmts: &[A::S], selector: &Selector<'_, impl AsRef<[u8]>>, field: &[u8]) -> Option<Access> {
    let [binding, lower, upper, result] = stmts else { return None };
    let Stmt::Let(index, Ty::Int, Some(value)) = a.stmt(binding) else { return None };
    let Stmt::Require(lower) = a.stmt(lower) else { return None };
    let Stmt::Require(upper) = a.stmt(upper) else { return None };
    let Stmt::Let(_, Ty::FixedBytes(32), Some(cast)) = a.stmt(result) else { return None };
    match selector.fixed_actor {
        Some(actor) if selector.variants.get(natural(a, value)?).map(AsRef::as_ref) != Some(actor) => return None,
        None if !named(a, value, selector.name) => return None,
        _ => {}
    }
    let Expr::Slice(source, start, end) = a.expr(unary(a, cast, b"byte[32]")?) else { return None };
    if !named(a, source, field) {
        return None;
    }
    let Expr::Binary(Op::Add, left, right) = a.expr(end) else { return None };
    Some(Access {
        lower: operand(a, lower, Op::Ge, index)?,
        upper: operand(a, upper, Op::Lt, index)?,
        start_stride: operand(a, start, Op::Mul, index)?,
        end_stride: operand(a, left, Op::Mul, index)?,
        width: natural(a, right)?,
    })
}

// Keep both arms of a branch that uses the selector, including an empty arm.
// This distinguishes a mandatory check from one hidden behind an if.
// Equivalence of branch conditions is a separate obligation.
#[derive(PartialEq, Eq)]
enum Use {
    Output(Vec<u8>),
    Branch(Vec<Use>, Vec<Use>),
}

fn branch(uses: &mut Vec<Use>, yes: Vec<Use>, no: Vec<Use>) {
    if !yes.is_empty() || !no.is_empty() {
        uses.push(Use::Branch(yes, no));
    }
}

fn authored<A: Source, R: ResolvedRoutes<A::Route>>(
    a: &A,
    entry: &R,
    binding: Option<R::Binding>,
    body: &[A::Auth],
) -> Option<Vec<Use>> {
    let mut uses = Vec::new();
    for stmt in body {
        match a.authored(stmt) {
            Authored::Block(statements) => uses.extend(authored(a, entry, binding, statements)?),
            Authored::If(then_branch, else_branch) => {
                let yes = authored(a, entry, binding, slice::from_ref(then_branch))?;
                let no = match else_branch {
                    Some(other) => authored(a, entry, binding, slice::from_ref(other))?,
                    None => Vec::new(),
                };
                branch(&mut uses, yes, no);
            }
            Authored::Become(routes) => {
                for route in routes {
                    let resolved = entry.resolved(route)?;
                    if let Some(Target::Local(local)) = resolved.target
                        && binding == Some(local)
                    {
                        uses.push(Use::Output(generated(resolved.output, b"_output_idx")));
                    }
                }
            }
            _ => {}
        }
    }
    Some(uses)
}

pub(super) fn check<A: Source, R: ResolvedRoutes<A::Route>>(
    a: &A,
    entry: &R,
    selector: &Selector<'_, impl AsRef<[u8]>>,
    binding: Option<R::Binding>,
    field: &[u8],
    source: &[A::Auth],
    body: &[A::S],
) -> bool {
    let Some(expected) = authored(a, entry, binding, source) else { return false };
    let template = generated(selector.name, b"_template");
    block(a, body, selector, field, &template, false).is_some_and(|uses| uses == expected)
}

// A selector can be materialized once and used by several outputs. A binding
// made inside an arm is only available to that arm and its nested scopes.
fn block<A: Sil>(
    a: &A,
    body: &[A::S],
    selector: &Selector<'_, impl AsRef<[u8]>>,
    field: &[u8],
    template: &[u8],
    mut bound: bool,
) -> Option<Vec<Use>> {
    let mut uses = Vec::new();
    for (i, stmt) in body.iter().enumerate() {
        match a.stmt(stmt) {
            Stmt::Let(name, _, _) if name == template => {
                let start = i.checked_sub(3)?;
                let code = access(a, &body[start..=i], selector, field)?;
                if !slot_access(&code, selector.variants.len()) {
                    return None;
                }
                bound = true;
            }
            Stmt::Call(name, args) if args.last().is_some_and(|arg| named(a, arg, template)) => {
                let [out, _, prefix, suffix, _] = args else { return None };
                if !bound
                    || name != b"validateOutputStateWithTemplate"
                    || !named(a, prefix, &generated(selector.name, b"_prefix"))
                    || !named(a, suffix, &generated(selector.name, b"_suffix"))
                {
                    return None;
                }
                let Expr::Ident(output) = a.expr(out) else { return None };
                uses.push(Use::Output(output.to_vec()));
            }
            Stmt::Block(body) => uses.extend(block(a, body, selector, field, template, bound)?),
            Stmt::For { body, .. } => {
                // An enum selects a single successor. A zero-iteration loop
                // cannot establish that its output is checked.
                let loop_uses = block(a, body, selector, field, template, bound)?;
                if !loop_uses.is_empty() {
                    return None;
                }
            }
            Stmt::If(then_branch, else_branch) => {
                let yes = block(a, then_branch, selector, field, template, bound)?;
                let no = block(a, else_branch.unwrap_or_default(), selector, field, template, bound)?;
                branch(&mut uses, yes, no);
            }
            _ if !preserves(a, stmt, template) => return None,
            _ => {}
        }
    }
    Some(uses)
}
