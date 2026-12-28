//! Recognize the emitted guard and table slice and follow selector uses to
//! their output checks. Names refer to resolved bindings and reserved locals.

// The pinned extractor cannot compile Option's Try machinery.
#![allow(clippy::question_mark)]

use alloc::vec::Vec;

use super::Selector;
use crate::ast::{Authored, Expr, Op, Sil, Source, Stmt, Ty, generated, named, preserves, unary};
use crate::check::successor::{ResolvedRoutes, Target};
use crate::routes::{Access, slot_access};

fn natural<A: Sil>(a: &A, e: &A::E) -> Option<usize> {
    let Expr::Int(value) = a.expr(e) else { return None };
    if value < 0 || value as u64 > usize::MAX as u64 {
        return None;
    }
    Some(value as usize)
}

// Read `index op literal`, keeping the five literals for the slot checker.
fn operand<A: Sil>(a: &A, e: &A::E, expected: Op, index: &[u8]) -> Option<usize> {
    let Expr::Binary(op, left, right) = a.expr(e) else { return None };
    if op != expected || !named(a, left, index) {
        return None;
    }
    natural(a, right)
}

fn access<A: Sil>(
    a: &A,
    body: &[A::S],
    at: usize,
    name: &[u8],
    variants: &[impl AsRef<[u8]>],
    fixed_actor: Option<&[u8]>,
    field: &[u8],
) -> Option<Access> {
    let binding = &body[at - 3];
    let lower = &body[at - 2];
    let upper = &body[at - 1];
    let result = &body[at];
    let Stmt::Let(index, Ty::Int, Some(value)) = a.stmt(binding) else { return None };
    let Stmt::Require(lower) = a.stmt(lower) else { return None };
    let Stmt::Require(upper) = a.stmt(upper) else { return None };
    let Stmt::Let(_, Ty::FixedBytes(32), Some(cast)) = a.stmt(result) else { return None };
    match fixed_actor {
        Some(actor) => {
            let Some(i) = natural(a, value) else { return None };
            if i >= variants.len() || !same_bytes(variants[i].as_ref(), actor) {
                return None;
            }
        }
        None => {
            if !named(a, value, name) {
                return None;
            }
        }
    }
    let Some(slice) = unary(a, cast, b"byte[32]") else { return None };
    let Expr::Slice(source, start, end) = a.expr(slice) else { return None };
    if !named(a, source, field) {
        return None;
    }
    let Expr::Binary(Op::Add, left, right) = a.expr(end) else { return None };
    let Some(lower) = operand(a, lower, Op::Ge, index) else { return None };
    let Some(upper) = operand(a, upper, Op::Lt, index) else { return None };
    let Some(start_stride) = operand(a, start, Op::Mul, index) else { return None };
    let Some(end_stride) = operand(a, left, Op::Mul, index) else { return None };
    let Some(width) = natural(a, right) else { return None };
    Some(Access { lower, upper, start_stride, end_stride, width })
}

// Keep both arms of a branch that uses the selector, including an empty arm.
// This distinguishes a mandatory check from one hidden behind an if.
// Equivalence of branch conditions is a separate obligation.
enum Use {
    Output(Vec<u8>),
    Branch(Vec<Use>, Vec<Use>),
}

fn branch(uses: &mut Vec<Use>, yes: Vec<Use>, no: Vec<Use>) {
    if !yes.is_empty() || !no.is_empty() {
        uses.push(Use::Branch(yes, no));
    }
}

fn same_bytes(left: &[u8], right: &[u8]) -> bool {
    left == right
}

fn same_uses(source: &[Use], emitted: &[Use]) -> bool {
    if source.len() != emitted.len() {
        return false;
    }
    let mut i = 0;
    while i < source.len() {
        match (&source[i], &emitted[i]) {
            (Use::Output(left), Use::Output(right)) if same_bytes(left, right) => {}
            (Use::Branch(left_yes, left_no), Use::Branch(right_yes, right_no))
                if same_uses(left_yes, right_yes) && same_uses(left_no, right_no) => {}
            _ => return false,
        }
        i += 1;
    }
    true
}

fn authored<A: Source, R: ResolvedRoutes<A::Route>>(
    a: &A,
    entry: &R,
    binding: Option<R::Binding>,
    body: &[A::Auth],
    uses: &mut Vec<Use>,
) -> Option<()> {
    let mut i = 0;
    while i < body.len() {
        if authored_stmt(a, entry, binding, &body[i], uses).is_none() {
            return None;
        }
        i += 1;
    }
    Some(())
}

fn authored_stmt<A: Source, R: ResolvedRoutes<A::Route>>(
    a: &A,
    entry: &R,
    binding: Option<R::Binding>,
    stmt: &A::Auth,
    uses: &mut Vec<Use>,
) -> Option<()> {
    match a.authored(stmt) {
        Authored::Block(statements) => return authored(a, entry, binding, statements, uses),
        Authored::If(then_branch, else_branch) => {
            let mut yes = Vec::new();
            if authored_stmt(a, entry, binding, then_branch, &mut yes).is_none() {
                return None;
            }
            let mut no = Vec::new();
            if let Some(other) = else_branch
                && authored_stmt(a, entry, binding, other, &mut no).is_none()
            {
                return None;
            }
            branch(uses, yes, no);
        }
        Authored::Become(routes) => return authored_routes(entry, binding, routes, uses),
        _ => {}
    }
    Some(())
}

fn authored_routes<Route, R: ResolvedRoutes<Route>>(
    entry: &R,
    binding: Option<R::Binding>,
    routes: &[Route],
    uses: &mut Vec<Use>,
) -> Option<()> {
    let mut i = 0;
    while i < routes.len() {
        let Some(resolved) = entry.resolved(&routes[i]) else { return None };
        if let (Some(Target::Local(local)), Some(binding)) = (resolved.target, binding)
            && binding == local
        {
            uses.push(Use::Output(generated(resolved.output, b"_output_idx")));
        }
        i += 1;
    }
    Some(())
}

pub(super) fn check<A: Source, R: ResolvedRoutes<A::Route>>(
    a: &A,
    entry: &R,
    selector: Selector<'_, impl AsRef<[u8]>>,
    binding: Option<R::Binding>,
    field: &[u8],
    source: &[A::Auth],
    body: &[A::S],
) -> bool {
    let mut expected = Vec::new();
    if authored(a, entry, binding, source, &mut expected).is_none() {
        return false;
    }
    let template = generated(selector.name, b"_template");
    let mut uses = Vec::new();
    block(a, body, selector.name, selector.variants, selector.fixed_actor, field, &template, false, &mut uses).is_some()
        && same_uses(&expected, &uses)
}

// A selector can be materialized once and used by several outputs. A binding
// made inside an arm is only available to that arm and its nested scopes.
// Keep independently borrowed selector data as separate arguments across the loop.
#[allow(clippy::too_many_arguments)]
fn block<A: Sil>(
    a: &A,
    body: &[A::S],
    selector: &[u8],
    variants: &[impl AsRef<[u8]>],
    fixed_actor: Option<&[u8]>,
    field: &[u8],
    template: &[u8],
    mut bound: bool,
    uses: &mut Vec<Use>,
) -> Option<()> {
    let mut i = 0;
    while i < body.len() {
        let Some(next_bound) = block_stmt(a, body, i, selector, variants, fixed_actor, field, template, bound, uses) else {
            return None;
        };
        bound = next_bound;
        i += 1;
    }
    Some(())
}

// The block arm handles both success and failure before the preservation guard.
#[allow(clippy::too_many_arguments, clippy::collapsible_match)]
fn block_stmt<A: Sil>(
    a: &A,
    body: &[A::S],
    i: usize,
    selector: &[u8],
    variants: &[impl AsRef<[u8]>],
    fixed_actor: Option<&[u8]>,
    field: &[u8],
    template: &[u8],
    bound: bool,
    uses: &mut Vec<Use>,
) -> Option<bool> {
    let stmt = &body[i];
    match a.stmt(stmt) {
        Stmt::Let(name, _, _) if name == template => {
            if i < 3 {
                return None;
            }
            let Some(code) = access(a, body, i, selector, variants, fixed_actor, field) else { return None };
            if !slot_access(&code, variants.len()) {
                return None;
            }
            return Some(true);
        }
        Stmt::Call(name, args) if !args.is_empty() && named(a, &args[args.len() - 1], template) => {
            if args.len() != 5
                || !bound
                || !same_bytes(name, b"validateOutputStateWithTemplate")
                || !named(a, &args[2], &generated(selector, b"_prefix"))
                || !named(a, &args[3], &generated(selector, b"_suffix"))
            {
                return None;
            }
            let Expr::Ident(output) = a.expr(&args[0]) else { return None };
            uses.push(Use::Output(output.to_vec()));
        }
        Stmt::Block(body) => {
            if block(a, body, selector, variants, fixed_actor, field, template, bound, uses).is_none() {
                return None;
            }
        }
        Stmt::For { body, .. } => {
            // An enum selects a single successor. A zero-iteration loop
            // cannot establish that its output is checked.
            let mut loop_uses = Vec::new();
            if block(a, body, selector, variants, fixed_actor, field, template, bound, &mut loop_uses).is_none() {
                return None;
            }
            if !loop_uses.is_empty() {
                return None;
            }
        }
        Stmt::If(then_branch, else_branch) => {
            let mut yes = Vec::new();
            if block(a, then_branch, selector, variants, fixed_actor, field, template, bound, &mut yes).is_none() {
                return None;
            }
            let mut no = Vec::new();
            if let Some(other) = else_branch
                && block(a, other, selector, variants, fixed_actor, field, template, bound, &mut no).is_none()
            {
                return None;
            }
            branch(uses, yes, no);
        }
        _ if !preserves(a, stmt, template) => return None,
        _ => {}
    }
    Some(bound)
}
