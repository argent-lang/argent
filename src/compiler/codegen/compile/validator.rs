//! Test-only adapter. The Lean proof starts at the projected entry and statements.
use std::path::PathBuf;

use argent_validator::{Count, Entry, Statement, validate};
use silverscript_lang::ast::{BinaryOp, ContractAst, Expr, ExprKind, IntrospectionKind, Statement as Sil, parse_contract_ast};

use super::CompiledActors;
use crate::compiler::loader::SourceSet;
use crate::compiler::model::{AppCompilationContext, default_route_planner};
use crate::compiler::syntax::{ActorDecl, EntryKind};

mod expression;

// This first projection tracks one generated local. Only top-level, straight-line
// statements are admissible before the guard. Never search inside a branch.
const COV: &str = "gen__cov_id";

fn unary_call<'a, 'i>(expr: &'a Expr<'i>, op: &str) -> Option<&'a Expr<'i>> {
    let ExprKind::Call { name, args, .. } = &expr.kind else { return None };
    let [arg] = args.as_slice() else { return None };
    (name == op).then_some(arg)
}

fn active(expr: &Expr<'_>) -> bool {
    matches!(expr.kind, ExprKind::Introspection(IntrospectionKind::ActiveInputIndex))
}

fn count(expr: &Expr<'_>) -> Count {
    if unary_call(expr, "OpCovOutputCount").is_some_and(|e| matches!(&e.kind, ExprKind::Identifier(name) if name == COV)) {
        Count::Covenant
    } else if unary_call(expr, "OpAuthOutputCount").is_some_and(active) {
        Count::Authorized
    } else {
        Count::Unknown
    }
}

fn project(stmt: &Sil<'_>) -> Statement {
    match stmt {
        Sil::VariableDefinition { name, expr, .. } if name == COV => Statement::BindCovenant {
            active_input: expr.as_ref().and_then(|e| unary_call(e, "OpInputCovenantId")).is_some_and(active),
        },
        Sil::VariableDefinition { .. } => Statement::Unrelated,
        Sil::Require { expr, .. } => match &expr.kind {
            ExprKind::Binary { op: BinaryOp::Eq, left, right } => Statement::RequireEq(count(left), count(right)),
            _ => Statement::Unrelated,
        },
        _ => Statement::Unsupported,
    }
}

fn check(actor: &ActorDecl, sil: &ContractAst<'_>) -> bool {
    let entries = || sil.functions.iter().filter(|f| f.entrypoint);
    if actor.name != sil.name || actor.entries.len() != entries().count() {
        return false;
    }
    actor.entries.iter().all(|entry| {
        let source = match entry.kind {
            EntryKind::Leader => Entry::Ordinary { consumes: !entry.consumes.is_empty() },
            EntryKind::Delegate => Entry::Delegate,
        };
        let mut matches = entries().filter(|f| f.name == entry.name);
        let (Some(target), None) = (matches.next(), matches.next()) else { return false };
        let body = target.body.iter().map(project).collect::<Vec<_>>();
        validate(source, &body)
    })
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
            let actor = model.actor_by_decl(id)?;
            // Check the exact AST handed to SilverScript, including the independent hold entry.
            assert!(check(actor, compiled.contract(id)?));
            let original = compiled.format_actor(id)?;
            assert!(check(actor, &parse_contract_ast(&original).unwrap()));
            println!("accepted Counter (merge and hold), both retained and reparsed Sil");
            let guard = "require(OpCovOutputCount(gen__cov_id) == OpAuthOutputCount(this.activeInputIndex));";
            for (label, from, to) in [
                ("missing", guard, ""),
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
                assert!(!check(actor, &target), "accepted {label}");
                println!("rejected {label}");
            }
            Ok(())
        })
        .unwrap();
}
