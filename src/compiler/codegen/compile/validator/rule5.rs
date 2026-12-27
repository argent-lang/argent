//! Rule 5 - continuation closure. Read the consumes clause from Argent and
//! identify the covenant binding and count comparison in the retained Sil.

use argent_validator::rule5::{Count, Entry, Statement, validate};
use silverscript_lang::ast::{BinaryOp, Expr, ExprKind, FunctionAst, Statement as Sil};

use super::{COV, active, covenant, preserves, unary_call};
use crate::compiler::syntax::{EntryDecl, EntryKind};

pub(super) fn check(entry: &EntryDecl, target: &FunctionAst<'_>) -> bool {
    let source = match entry.kind {
        EntryKind::Leader => Entry::Ordinary { consumes: !entry.consumes.is_empty() },
        EntryKind::Delegate => Entry::Delegate,
    };
    let body = target.body.iter().map(project).collect::<Vec<_>>();
    validate(source, &body)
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

#[test]
fn rule_5_translation() {
    use super::{AppCompilationContext, CompiledActors, PathBuf, SourceSet, check_actor, default_route_planner, parse_contract_ast};

    let source = include_str!("../../../../../tests/fixtures/emit/single_actor_self_consume/app.ag");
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
            }
            Ok(())
        })
        .unwrap();
}
