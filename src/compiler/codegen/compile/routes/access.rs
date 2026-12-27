//! Recognize the emitted selector guard and the slice that feeds a become.
//! Names here refer to resolved entry bindings and reserved compiler locals.

use super::super::validator::preserves;
use crate::compiler::syntax::AuthoredEntryStatement;
use argent_validator::routes::{Access, slot_access};
use silverscript_lang::ast::{BinaryOp, Expr, ExprKind, Statement};

use crate::compiler::codegen::sil::{
    hidden_output_idx_name, hidden_template_selector_prefix_name, hidden_template_selector_suffix_name,
    hidden_template_selector_template_name,
};
use crate::compiler::model::{BoundRouteActor, EntryModel, ResolvedSuccessor, TemplateSelector};

fn ident(e: &Expr<'_>, expected: &str) -> bool {
    matches!(&e.kind, ExprKind::Identifier(name) if name == expected)
}

fn natural(e: &Expr<'_>) -> Option<usize> {
    let ExprKind::Int(value) = e.kind else { return None };
    value.try_into().ok()
}

// Read `index op literal`, keeping all five literals for the extracted checker.
fn operand(e: &Expr<'_>, expected: BinaryOp, index: &str) -> Option<usize> {
    let ExprKind::Binary { op, left, right } = &e.kind else { return None };
    if *op != expected || !ident(left, index) {
        return None;
    }
    natural(right)
}

fn access(stmts: &[Statement<'_>], selector: &TemplateSelector, field: &str) -> Option<Access> {
    let [
        Statement::VariableDefinition { name: index, type_ref, expr: Some(value), .. },
        Statement::Require { expr: lower, .. },
        Statement::Require { expr: upper, .. },
        Statement::VariableDefinition { expr: Some(cast), type_ref: result, .. },
    ] = stmts
    else {
        return None;
    };
    if type_ref.type_name() != "int" || result.type_name() != "byte[32]" {
        return None;
    }
    match &selector.fixed_actor {
        Some(actor) if selector.variants.get(natural(value)?) != Some(actor) => return None,
        None if !ident(value, &selector.name) => return None,
        _ => {}
    }
    let ExprKind::Call { name, args, .. } = &cast.kind else { return None };
    let [slice] = args.as_slice() else { return None };
    let ExprKind::Slice { source, start, end, .. } = &slice.kind else { return None };
    if name != "byte[32]" || !ident(source, field) {
        return None;
    }
    let ExprKind::Binary { op: BinaryOp::Add, left, right } = &end.kind else { return None };
    Some(Access {
        lower: operand(lower, BinaryOp::Ge, index)?,
        upper: operand(upper, BinaryOp::Lt, index)?,
        start_stride: operand(start, BinaryOp::Mul, index)?,
        end_stride: operand(left, BinaryOp::Mul, index)?,
        width: natural(right)?,
    })
}

// Compare only the control flow that contains a use of this selector.
// Keep both arms, including an empty arm. This distinguishes one mandatory
// check from one hidden behind an if, even when both mention the same output.
// Equivalence of branch conditions is a separate obligation.
#[derive(PartialEq, Eq)]
enum Use {
    Output(String),
    Branch(Vec<Use>, Vec<Use>),
}

fn branch(uses: &mut Vec<Use>, yes: Vec<Use>, no: Vec<Use>) {
    if !yes.is_empty() || !no.is_empty() {
        uses.push(Use::Branch(yes, no));
    }
}

fn authored(entry: &EntryModel<'_>, selector: &TemplateSelector, body: &[AuthoredEntryStatement<'_>]) -> Option<Vec<Use>> {
    let mut uses = Vec::new();
    for stmt in body {
        match stmt {
            AuthoredEntryStatement::Block { statements, .. } => uses.extend(authored(entry, selector, statements)?),
            AuthoredEntryStatement::If { then_branch, else_branch, .. } => {
                let yes = authored(entry, selector, std::slice::from_ref(then_branch.as_ref()))?;
                let no = match else_branch {
                    Some(other) => authored(entry, selector, std::slice::from_ref(other.as_ref()))?,
                    None => Vec::new(),
                };
                branch(&mut uses, yes, no);
            }
            AuthoredEntryStatement::Become { routes, .. } => {
                for route in routes {
                    let resolved = entry.route(route.id)?;
                    let ResolvedSuccessor::Constructed { bound: Some(bound), .. } = &resolved.successor else { continue };
                    if let BoundRouteActor::Local(local) = bound.actor_target
                        && selector.binding == Some(local)
                    {
                        uses.push(Use::Output(hidden_output_idx_name(&resolved.output)));
                    }
                }
            }
            _ => {}
        }
    }
    Some(uses)
}

pub(super) fn check(
    entry: &EntryModel<'_>,
    selector: &TemplateSelector,
    field: &str,
    source: &[AuthoredEntryStatement<'_>],
    body: &[Statement<'_>],
) -> bool {
    let Some(expected) = authored(entry, selector, source) else { return false };
    let template = hidden_template_selector_template_name(&selector.name);
    block(body, selector, field, &template, false).is_some_and(|uses| uses == expected)
}

// A selector can be materialized once and used by several outputs. A binding
// made inside an arm is only available to that arm and its nested scopes.
fn block(body: &[Statement<'_>], selector: &TemplateSelector, field: &str, template: &str, mut bound: bool) -> Option<Vec<Use>> {
    let mut uses = Vec::new();
    for (i, stmt) in body.iter().enumerate() {
        match stmt {
            Statement::VariableDefinition { name, .. } if name == template => {
                let start = i.checked_sub(3)?;
                let code = access(&body[start..=i], selector, field)?;
                if !slot_access(&code, selector.variants.len()) {
                    return None;
                }
                bound = true;
            }
            Statement::FunctionCall { name, args, .. } if args.last().is_some_and(|arg| ident(arg, template)) => {
                let [out, _, prefix, suffix, _] = args.as_slice() else { return None };
                if !bound
                    || name != "validateOutputStateWithTemplate"
                    || !ident(prefix, &hidden_template_selector_prefix_name(&selector.name))
                    || !ident(suffix, &hidden_template_selector_suffix_name(&selector.name))
                {
                    return None;
                }
                let ExprKind::Identifier(output) = &out.kind else { return None };
                uses.push(Use::Output(output.clone()));
            }
            Statement::Block { body, .. } => uses.extend(block(body, selector, field, template, bound)?),
            Statement::For { body, .. } => {
                // An enum selects a single successor. A zero-iteration loop
                // cannot establish that its output is checked.
                let loop_uses = block(body, selector, field, template, bound)?;
                if !loop_uses.is_empty() {
                    return None;
                }
            }
            Statement::If { then_branch, else_branch, .. } => {
                let yes = block(then_branch, selector, field, template, bound)?;
                let no = block(else_branch.as_deref().unwrap_or_default(), selector, field, template, bound)?;
                branch(&mut uses, yes, no);
            }
            _ if !preserves(stmt, template) => return None,
            _ => {}
        }
    }
    Some(uses)
}
