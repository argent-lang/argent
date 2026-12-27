//! Preserve leading, pure requirements on parameters and handle values.

use alloc::boxed::Box;

use crate::ast::{self, Authored, Cardinality, Emits, Expr, Program, Read, Source, Stmt, Ty};
use crate::expression::{Expr as Tree, equivalent};

fn scalar_target_type(ty: Ty) -> Option<Ty> {
    match ty {
        Ty::Int | Ty::Bool => Some(ty),
        Ty::CovId | Ty::P2sh => Some(Ty::FixedBytes(32)),
        _ => None,
    }
}

// Use declaration slots even after a range. The peers and outputs checks
// establish where these handles point, independently of the expression.
fn amount<A: Source>(a: &A, entry: &A::Entry, name: &[u8], read: Option<Read>, self_name: &[u8]) -> Option<Tree> {
    let matches = |handle: &[u8], input| match (&read, input) {
        (None, _) => name == handle,
        (Some(Read::InputValue), true) => name == ast::generated(handle, b"_input_idx").as_slice(),
        (Some(Read::OutputValue), false) => name == ast::generated(handle, b"_output_idx").as_slice(),
        _ => false,
    };
    if read.is_none() && name == self_name {
        return Some(Tree::InputValue(0));
    }
    if let Some(i) = a.inputs(entry).iter().position(|h| {
        let (handle, cardinality) = a.input(h);
        cardinality == Cardinality::One && matches(handle, true)
    }) {
        return Some(Tree::InputValue((i + 1).try_into().ok()?));
    }
    let i = match a.emits(entry) {
        Emits::Dynamic(handle) if matches(handle, false) => 0,
        Emits::Outputs(outputs) => outputs.iter().position(|h| {
            let (handle, cardinality) = a.output(h);
            cardinality == Cardinality::One && matches(handle, false)
        })?,
        _ => return None,
    };
    Some(Tree::OutputValue(i.try_into().ok()?))
}

// Read the supported expression subset into the existing equivalence check.
// An unsupported source expression is skipped. An unsupported target
// expression cannot discharge a source requirement.
fn project<A: Source>(a: &A, entry: &A::Entry, expr: &A::E, source: bool) -> Option<Tree> {
    let child = |e| project(a, entry, e, source).map(Box::new);
    Some(match a.expr(expr) {
        Expr::Ident(name) => {
            let i = (0..a.source_params_len(entry))
                .find(|&i| a.source_param(entry, i).is_some_and(|(p, ty)| p == name && scalar_target_type(ty).is_some()))?;
            Tree::Param(i.try_into().ok()?)
        }
        Expr::Field(object, field) if source && field == b"value" => {
            let Expr::Ident(name) = a.expr(object) else { return None };
            amount(a, entry, name, None, b"self")?
        }
        Expr::Indexed(kind, index) if !source => {
            if matches!(kind, Read::InputValue) && ast::active(a, index) {
                Tree::InputValue(0)
            } else {
                let Expr::Ident(name) = a.expr(index) else { return None };
                amount(a, entry, name, Some(kind), b"self")?
            }
        }
        Expr::Int(n) => Tree::Int(n),
        Expr::Bool(b) => Tree::Bool(b),
        Expr::Not(expr) => Tree::Not(child(expr)?),
        Expr::Binary(op, left, right) => Tree::Binary(op, child(left)?, child(right)?),
        Expr::Call(name, args) => match (name, args) {
            (b"co_spent", [id]) if source => Tree::CoSpent(child(id)?),
            (b"OpCovInputCount", [id]) if !source => Tree::CovInputCount(child(id)?),
            _ => return None,
        },
        _ => return None,
    })
}

pub fn check<A: Source + Program>(a: &A, entry: &A::Entry, authored: &[A::Auth], target: &A::Func, has_bus: bool) -> bool {
    // Authored parameters follow the optional dispatch bus. Other witnesses
    // follow all authored slots. Complex types are outside this check.
    for i in 0..a.source_params_len(entry) {
        let Some((name, ty)) = a.source_param(entry, i) else { return false };
        let Some(ty) = scalar_target_type(ty) else { continue };
        let Some((target_name, target_ty)) = a.param(target, usize::from(has_bus) + i) else { return false };
        if name != target_name || ty != target_ty {
            return false;
        }
    }

    // Match a subsequence of unconditional target requirements. Every
    // preceding statement must let a successful run reach the match with its
    // original parameters intact, even across generated guards.
    let mut statements = a.body(target).iter();
    for source in authored {
        let Authored::Sil(stmt) = a.authored(source) else { break };
        let Stmt::Require(expr) = a.stmt(stmt) else { break };
        let Some(lhs) = project(a, entry, expr, true) else { continue };
        loop {
            let Some(stmt) = statements.next() else { return false };
            if !ast::falls_through(a, stmt)
                || !(0..a.source_params_len(entry))
                    .all(|i| a.source_param(entry, i).is_some_and(|(name, _)| ast::preserves(a, stmt, name)))
            {
                return false;
            }
            if let Stmt::Require(expr) = a.stmt(stmt)
                && let Some(rhs) = project(a, entry, expr, false)
                && equivalent(&lhs, &rhs)
            {
                break;
            }
        }
    }
    true
}
