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

fn matches_handle(name: &[u8], handle: &[u8], read: &Option<Read>, input: bool) -> bool {
    match (read, input) {
        (None, _) => name == handle,
        (Some(Read::InputValue), true) => {
            let generated: &[u8] = &ast::generated(handle, b"_input_idx");
            name == generated
        }
        (Some(Read::OutputValue), false) => {
            let generated: &[u8] = &ast::generated(handle, b"_output_idx");
            name == generated
        }
        _ => false,
    }
}

fn checked_slot(index: usize) -> Option<u32> {
    if index <= u32::MAX as usize { Some(index as u32) } else { None }
}

// Use declaration slots even after a range. The peers and outputs checks
// establish where these handles point, independently of the expression.
fn amount<A: Source>(a: &A, entry: &A::Entry, name: &[u8], read: Option<Read>) -> Option<Tree> {
    let self_name: &[u8] = b"self";
    if read.is_none() && name == self_name {
        return Some(Tree::InputValue(0));
    }
    if let Some(i) = input_index(a, a.inputs(entry), name, &read) {
        let Some(slot) = checked_slot(i + 1) else { return None };
        return Some(Tree::InputValue(slot));
    }
    match a.emits(entry) {
        Emits::Dynamic(handle) if matches_handle(name, handle, &read, false) => Some(Tree::OutputValue(0)),
        Emits::Outputs(outputs) => output_amount(a, outputs, name, &read),
        _ => None,
    }
}

fn input_index<A: Source>(a: &A, inputs: &[A::Input], name: &[u8], read: &Option<Read>) -> Option<usize> {
    let mut i = 0;
    while i < inputs.len() {
        let (handle, cardinality) = a.input(&inputs[i]);
        if cardinality == Cardinality::One && matches_handle(name, handle, read, true) {
            return Some(i);
        }
        i += 1;
    }
    None
}

fn output_amount<A: Source>(a: &A, outputs: &[A::Output], name: &[u8], read: &Option<Read>) -> Option<Tree> {
    let mut i = 0;
    while i < outputs.len() {
        let (handle, cardinality) = a.output(&outputs[i]);
        if cardinality == Cardinality::One && matches_handle(name, handle, read, false) {
            let Some(slot) = checked_slot(i) else { return None };
            return Some(Tree::OutputValue(slot));
        }
        i += 1;
    }
    None
}

fn param_slot<A: Source>(a: &A, entry: &A::Entry, name: &[u8]) -> Option<u32> {
    let len = a.source_params_len(entry);
    let mut i = 0;
    while i < len {
        if let Some((param, ty)) = a.source_param(entry, i)
            && param == name
            && scalar_target_type(ty).is_some()
        {
            return checked_slot(i);
        }
        i += 1;
    }
    None
}

// Read the supported expression subset into the existing equivalence check.
// An unsupported source expression is skipped. An unsupported target
// expression cannot discharge a source requirement.
fn project<A: Source>(a: &A, entry: &A::Entry, expr: &A::E, source: bool) -> Option<Tree> {
    let value: &[u8] = b"value";
    Some(match a.expr(expr) {
        Expr::Ident(name) => {
            let Some(slot) = param_slot(a, entry, name) else { return None };
            Tree::Param(slot)
        }
        Expr::Field(object, field) if source && field == value => {
            let Expr::Ident(name) = a.expr(object) else { return None };
            return amount(a, entry, name, None);
        }
        Expr::Indexed(kind, index) if !source => {
            if matches!(kind, Read::InputValue) && ast::active(a, index) {
                Tree::InputValue(0)
            } else {
                let Expr::Ident(name) = a.expr(index) else { return None };
                return amount(a, entry, name, Some(kind));
            }
        }
        Expr::Int(n) => Tree::Int(n),
        Expr::Bool(b) => Tree::Bool(b),
        Expr::Not(expr) => {
            let Some(child) = project(a, entry, expr, source) else { return None };
            Tree::Not(Box::new(child))
        }
        Expr::Binary(op, left, right) => {
            let Some(left) = project(a, entry, left, source) else { return None };
            let left = Box::new(left);
            let Some(right) = project(a, entry, right, source) else { return None };
            Tree::Binary(op, left, Box::new(right))
        }
        Expr::Call(name, args) if args.len() == 1 => {
            let co_spent: &[u8] = b"co_spent";
            let input_count: &[u8] = b"OpCovInputCount";
            if source && name == co_spent {
                let Some(child) = project(a, entry, &args[0], source) else { return None };
                Tree::CoSpent(Box::new(child))
            } else if !source && name == input_count {
                let Some(child) = project(a, entry, &args[0], source) else { return None };
                Tree::CovInputCount(Box::new(child))
            } else {
                return None;
            }
        }
        _ => return None,
    })
}

fn preserves_params<A: Source>(a: &A, entry: &A::Entry, stmt: &A::S) -> bool {
    let len = a.source_params_len(entry);
    let mut i = 0;
    while i < len {
        let Some((name, _)) = a.source_param(entry, i) else { return false };
        if !ast::preserves(a, stmt, name) {
            return false;
        }
        i += 1;
    }
    true
}

// Every preceding statement must let a successful run reach the match with
// its original parameters intact, even across generated guards.
fn find_requirement<A: Source>(a: &A, entry: &A::Entry, body: &[A::S], mut index: usize, lhs: &Tree) -> Option<usize> {
    while index < body.len() {
        let stmt = &body[index];
        if !ast::falls_through(a, stmt) || !preserves_params(a, entry, stmt) {
            return None;
        }
        index += 1;
        if let Stmt::Require(expr) = a.stmt(stmt)
            && let Some(rhs) = project(a, entry, expr, false)
            && equivalent(lhs, &rhs)
        {
            return Some(index);
        }
    }
    None
}

fn check_params<A: Program>(a: &A, entry: &A::Entry, target: &A::Func, has_bus: bool) -> bool {
    // Authored parameters follow the optional dispatch bus. Other witnesses
    // follow all authored slots. Complex types are outside this check.
    let offset = if has_bus { 1 } else { 0 };
    let len = a.source_params_len(entry);
    let mut i = 0;
    while i < len {
        let Some((name, ty)) = a.source_param(entry, i) else { return false };
        if let Some(ty) = scalar_target_type(ty) {
            let Some((target_name, target_ty)) = a.param(target, offset + i) else { return false };
            let type_matches = match (ty, target_ty) {
                (Ty::Int, Ty::Int) | (Ty::Bool, Ty::Bool) => true,
                (Ty::FixedBytes(size), Ty::FixedBytes(target_size)) => size == target_size,
                _ => false,
            };
            if !(name == target_name && type_matches) {
                return false;
            }
        }
        i += 1;
    }
    true
}

pub fn check<A: Program>(a: &A, entry: &A::Entry, authored: &[A::Auth], target: &A::Func, has_bus: bool) -> bool {
    // Pass the borrowed body into the checker so Aeneas can use Source's Sil statement type.
    check_body(a, entry, authored, target, a.body(target), has_bus)
}

fn check_body<A: Program>(a: &A, entry: &A::Entry, authored: &[A::Auth], target: &A::Func, body: &[A::S], has_bus: bool) -> bool {
    if !check_params(a, entry, target, has_bus) {
        return false;
    }
    // Match a subsequence of unconditional target requirements.
    let mut index = 0;
    let mut i = 0;
    while i < authored.len() {
        let Authored::Sil(stmt) = a.authored(&authored[i]) else { return true };
        let Stmt::Require(expr) = a.stmt(stmt) else { return true };
        if let Some(lhs) = project(a, entry, expr, true) {
            let Some(next) = find_requirement(a, entry, body, index, &lhs) else { return false };
            index = next;
        }
        i += 1;
    }
    true
}
