//! Trusted projection from the authored program and retained Sil AST.
use argent_validator::{Count, Entry, Statement, validate};
use silverscript_lang::ast::{ArrayDim, BinaryOp, ContractAst, Expr, ExprKind, IntrospectionKind, Statement as Sil, TypeBase};

use super::CompiledActors;
use crate::compiler::model::AppCompilationContext;
use crate::compiler::syntax::{
    EntryKind,
    node::{DeclId, EntryId},
};
use crate::error::{ArgentError, Result};

#[cfg(test)]
use {
    crate::compiler::{loader::SourceSet, model::default_route_planner},
    silverscript_lang::ast::parse_contract_ast,
    std::path::PathBuf,
};

mod bus;
mod delegate;
mod expression;
mod groups;
mod identity;
mod mixed;
mod outputs;
mod peers;
mod successor;

pub(super) const COV: &str = "gen__cov_id";

pub(super) fn bytes(expr: &Expr<'_>) -> Option<Vec<u8>> {
    let ExprKind::Array { type_ref, values, .. } = &expr.kind else { return None };
    if type_ref.base != TypeBase::Byte || type_ref.array_dims.as_slice() != [ArrayDim::Fixed(values.len())] {
        return None;
    }
    values
        .iter()
        .map(|value| match value.kind {
            ExprKind::Byte(byte) => Some(byte),
            _ => None,
        })
        .collect()
}

// Require exactly one write, a top-level definition. In particular an
// assignment in a branch cannot substitute for or invalidate the binding.
pub(super) fn binding<'a, 'i>(body: &'a [Sil<'i>], local: &str, ty: &str) -> Option<(usize, &'a Expr<'i>)> {
    let mut writes = body.iter().enumerate().filter(|(_, stmt)| !preserves(stmt, local));
    let (position, Sil::VariableDefinition { name, type_ref, expr: Some(expr), .. }) = writes.next()? else { return None };
    (name == local && type_ref.type_name() == ty && writes.next().is_none()).then_some((position, expr))
}

fn unary_call<'a, 'i>(expr: &'a Expr<'i>, op: &str) -> Option<&'a Expr<'i>> {
    let ExprKind::Call { name, args, .. } = &expr.kind else { return None };
    let [arg] = args.as_slice() else { return None };
    (name == op).then_some(arg)
}

fn active(expr: &Expr<'_>) -> bool {
    matches!(expr.kind, ExprKind::Introspection(IntrospectionKind::ActiveInputIndex))
}

fn covenant(expr: &Expr<'_>) -> bool {
    matches!(&expr.kind, ExprKind::Identifier(name) if name == COV)
}

fn count(expr: &Expr<'_>) -> Count {
    if unary_call(expr, "OpCovOutputCount").is_some_and(covenant) {
        Count::Covenant
    } else if unary_call(expr, "OpAuthOutputCount").is_some_and(active) {
        Count::Authorized
    } else {
        Count::Unknown
    }
}

fn project(stmt: &Sil<'_>) -> Statement {
    match stmt {
        Sil::VariableDefinition { name, type_ref, expr, .. } if name == COV => Statement::BindCovenant {
            active_input: type_ref.type_name() == "byte[32]"
                && expr.as_ref().and_then(|e| unary_call(e, "OpInputCovenantId")).is_some_and(active),
        },

        Sil::Require { expr, .. } => match &expr.kind {
            ExprKind::Binary { op: BinaryOp::Eq, left, right } => Statement::RequireEq(count(left), count(right)),
            _ => Statement::Unrelated,
        },
        _ if preserves(stmt, COV) => Statement::Unrelated,
        _ => Statement::Unsupported,
    }
}

// A successful execution reaches the following statement with this local
// untouched. Never use a conditional or loop body as evidence of a guard.
// Sil calls pass values. A failing call cannot skip a check and still succeed.
pub(super) fn preserves(stmt: &Sil<'_>, local: &str) -> bool {
    falls_through(stmt, &|name| name != local)
}

// On a successful entry, the next statement must be reached. A write may
// additionally invalidate facts that we need when we reach it.
fn falls_through(stmt: &Sil<'_>, can_write: &impl Fn(&str) -> bool) -> bool {
    let all = |body: &[Sil<'_>]| body.iter().all(|s| falls_through(s, can_write));
    match stmt {
        Sil::VariableDefinition { name, .. } | Sil::Assign { name, .. } => can_write(name),
        Sil::TupleAssignment { left_name, right_name, .. } => can_write(left_name) && can_write(right_name),
        Sil::FunctionCallAssign { bindings, .. } => bindings.iter().all(|b| can_write(&b.name)),
        Sil::StateFunctionCallAssign { bindings, .. } | Sil::StructDestructure { bindings, .. } => {
            bindings.iter().all(|b| can_write(&b.name))
        }
        Sil::Block { body, .. } => all(body),
        Sil::If { then_branch, else_branch, .. } => all(then_branch) && else_branch.as_deref().is_none_or(all),
        Sil::For { ident, body, .. } => can_write(ident) && all(body),
        Sil::Return { .. } => false,
        Sil::Require { .. }
        | Sil::FunctionCall { .. }
        | Sil::Console { .. }
        | Sil::RequireAgeDaa { .. }
        | Sil::RequireTxDaa { .. }
        | Sil::RequireTxTime { .. } => true,
    }
}

/// Check the final retained Sil tree before it can be returned for compilation
/// or formatting. Obligations come from the declarations, never the emitter.
pub(super) fn check(model: &AppCompilationContext<'_>, actors: &CompiledActors<'_>) -> Result<()> {
    // Two planner decisions change the guards required of other entries.
    // Reconstruct both from declarations and binding IDs before using them.
    let mut leaders = std::collections::BTreeMap::<_, Vec<crate::artifact::EntryRefArtifact>>::new();
    let mut bus = false;
    for (id, _) in model.app_actors.iter_with_ids() {
        let actor = model.actor_by_decl(id)?;
        bus |= !actor.implements.is_empty();
        for (index, entry) in actor.entries.iter().enumerate() {
            if entry.kind != EntryKind::Delegate {
                continue;
            }
            let bindings = model.resolution.bindings(id);
            let Some(leader) = bindings.entry_consume_targets.get(&(index, 0)).filter(|_| entry.consumes.len() == 1) else {
                return Err(ArgentError::new(format!(
                    "translation validation failed for `{}::{}`: expected one bound leader",
                    actor.name, entry.name
                )));
            };
            leaders
                .entry(*leader)
                .or_default()
                .push(crate::artifact::EntryRefArtifact { actor: actor.name.clone(), entry: entry.name.clone() });
        }
    }
    if bus != model.dispatch.has_bus {
        return Err(ArgentError::new("translation validation failed: dispatch bus disagrees with implements clauses"));
    }
    for (id, name) in model.app_actors.iter_with_ids() {
        if leaders.remove(&id).unwrap_or_default() != model.leader_for(id) {
            return Err(ArgentError::new(format!(
                "translation validation failed for `{name}`: leader role disagrees with delegate bindings"
            )));
        }
        check_actor(model, id, actors.contract(id)?)?;
    }
    if !leaders.is_empty() {
        return Err(ArgentError::new("delegate leader outside selected app"));
    }
    Ok(())
}

fn check_actor(model: &AppCompilationContext<'_>, id: DeclId, sil: &ContractAst<'_>) -> Result<()> {
    let actor = model.actor_by_decl(id)?;
    let entries = || sil.functions.iter().filter(|f| f.entrypoint);
    if model.types.display_names.get(&id) != Some(&sil.name) || actor.entries.len() != entries().count() {
        return Err(ArgentError::new(format!(
            "translation validation failed for actor `{}`: contract or entry count mismatch",
            actor.name
        )));
    }
    for (index, entry) in actor.entries.iter().enumerate() {
        let error = |why: &str| ArgentError::new(format!("translation validation failed for `{}::{}`: {why}", actor.name, entry.name));
        let mut matches = entries().filter(|f| f.name == entry.name);
        let (Some(target), None) = (matches.next(), matches.next()) else {
            return Err(error("expected exactly one matching Sil entry"));
        };
        let resolved = model.entry_model_by_id(EntryId { actor: id, index })?;
        if !bus::check(model, resolved, target) {
            return Err(error("could not establish the first dispatch push or selector"));
        }
        let authored = model.resolution.entry_body(resolved.id)?;
        if successor::check(model, resolved, authored, sil, target).is_none() {
            return Err(error("could not establish direct successor script or template check (Rule 4)"));
        }
        if !expression::check(entry, authored, target, model.dispatch.has_bus) {
            return Err(error("could not preserve parameter slots or leading requirements"));
        }
        if !peers::check(model, resolved, target) {
            return Err(error("could not establish peer slots or actor checks (Rules 1, 3)"));
        }
        if !groups::check(model, actor, resolved, target) {
            return Err(error("could not establish covenant input position or fixed group size (Rules 3 and 6)"));
        }
        if !delegate::check(model, resolved, target) {
            return Err(error("could not establish delegate position and output exclusion (Rule 2)"));
        }
        if !outputs::check(resolved, target) {
            return Err(error("could not establish authorized output count (Rule 4)"));
        }
        let source = match entry.kind {
            EntryKind::Leader => Entry::Ordinary { consumes: !entry.consumes.is_empty() },
            EntryKind::Delegate => Entry::Delegate,
        };
        let body = target.body.iter().map(project).collect::<Vec<_>>();
        if !validate(source, &body) {
            return Err(error("could not establish continuation closure (Rule 5)"));
        }
    }
    Ok(())
}

#[test]
fn rule_5_translation() {
    let source = include_str!("../../../../tests/fixtures/emit/single_actor_self_consume/app.ag");
    let sources = SourceSet::discover_inline(PathBuf::from("app.ag"), source.to_string()).unwrap();
    sources
        .with_resolved(|program| {
            let model = AppCompilationContext::from_resolved(&program, None, &Default::default(), &default_route_planner)?;
            let compiled = CompiledActors::from_model(&model)?;
            let id = model.types.names["Counter"];
            // Check the exact AST handed to SilverScript, including the independent hold entry.
            check_actor(&model, id, compiled.contract(id)?)?;
            let original = compiled.format_actor(id)?;
            check_actor(&model, id, &parse_contract_ast(&original).unwrap())?;
            println!("accepted Counter (merge and hold), both retained and reparsed Sil");
            let guard = "require(OpCovOutputCount(gen__cov_id) == OpAuthOutputCount(this.activeInputIndex));";
            for (label, from, to) in [
                ("missing", guard, ""),
                ("reassigned", guard, "if (true) { gen__cov_id = OpInputCovenantId(0); } require(OpCovOutputCount(gen__cov_id) == OpAuthOutputCount(this.activeInputIndex));"),
                ("missing entry", "entry hold", "function hold"),
                ("wrong binding", "OpInputCovenantId(this.activeInputIndex)", "OpInputCovenantId(0)"),
                ("wrong authorizer", guard, "require(OpCovOutputCount(gen__cov_id) == OpAuthOutputCount(0));"),
                (
                    "conditional",
                    guard,
                    "if (false) { require(OpCovOutputCount(gen__cov_id) == OpAuthOutputCount(this.activeInputIndex)); }",
                ),
                ("wrong entry", "entry merge()", "entry renamed()"),
            ] {
                let changed = original.replacen(from, to, 1);
                assert_ne!(original, changed);
                let target = parse_contract_ast(&changed).unwrap();
                assert!(check_actor(&model, id, &target).is_err(), "accepted {label}");
                println!("rejected {label}");
            }
            Ok(())
        })
        .unwrap();
}
