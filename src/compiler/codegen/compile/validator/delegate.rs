//! Project only top-level guards. Required opcodes must use the active input
//! directly or the tracked local whose binding the validator checks.

use argent_validator::delegate::{Guard, validate};
use silverscript_lang::ast::{BinaryOp, Expr, ExprKind, FunctionAst, Statement as Sil};

use super::{COV, active, preserves, unary_call};
use crate::compiler::model::EntryModel;
use crate::compiler::syntax::EntryKind;

fn covenant(expr: &Expr<'_>) -> bool {
    matches!(&expr.kind, ExprKind::Identifier(name) if name == COV)
}

fn project(stmt: &Sil<'_>) -> Guard {
    match stmt {
        Sil::VariableDefinition { type_ref, name, expr: Some(expr), .. } if name == COV => {
            if type_ref.type_name() == "byte[32]" && unary_call(expr, "OpInputCovenantId").is_some_and(active) {
                Guard::BindActiveCovenant
            } else {
                Guard::Unsupported
            }
        }
        Sil::Require { expr, .. } => {
            let ExprKind::Binary { op, left, right } = &expr.kind else { return Guard::Unrelated };
            match (op, &right.kind) {
                (BinaryOp::Ge, ExprKind::Int(n)) if unary_call(left, "OpCovInputCount").is_some_and(covenant) => Guard::MinInputs(*n),
                (BinaryOp::Eq, ExprKind::Int(n)) if unary_call(left, "OpAuthOutputCount").is_some_and(active) => {
                    Guard::AuthorizedCount(*n)
                }
                (BinaryOp::Ne, _) if active(right) => {
                    if let ExprKind::Call { name, args, .. } = &left.kind
                        && name == "OpCovInputIdx"
                        && let [id, slot] = args.as_slice()
                        && covenant(id)
                        && let ExprKind::Int(i) = slot.kind
                    {
                        return Guard::ActiveDiffersFromSlot(i);
                    }
                    Guard::Unrelated
                }
                _ => Guard::Unrelated,
            }
        }
        _ if preserves(stmt, COV) => Guard::Unrelated,
        _ => Guard::Unsupported,
    }
}

pub(super) fn check(entry: &EntryModel<'_>, target: &FunctionAst<'_>) -> bool {
    entry.source().kind != EntryKind::Delegate || validate(&target.body.iter().map(project).collect::<Vec<_>>())
}

#[test]
fn delegate_translation() {
    use std::path::PathBuf;

    use super::super::CompiledActors;
    use crate::compiler::loader::SourceSet;
    use crate::compiler::model::{AppCompilationContext, default_route_planner};
    use silverscript_lang::ast::{ContractAst, parse_contract_ast};

    let source = include_str!("../../../../../tests/fixtures/runtime/context_static_actor_spawn/app.ag");
    let sources = SourceSet::discover_inline(PathBuf::from("app.ag"), source.to_owned()).unwrap();
    sources
        .with_resolved(|program| {
            let model = AppCompilationContext::from_resolved(&program, None, &Default::default(), &default_route_planner)?;
            let compiled = CompiledActors::from_model(&model)?;
            let (_, entry) = model.entries_in_app_order().find(|(_, e)| e.source().kind == EntryKind::Delegate).unwrap();
            let accepts = |contract: &ContractAst<'_>| {
                let target = contract.functions.iter().find(|f| f.name == entry.source().name).unwrap();
                check(entry, target)
            };
            assert!(accepts(compiled.contract(entry.id.actor)?));
            let original = compiled.format_actor(entry.id.actor)?;
            assert!(accepts(&parse_contract_ast(&original).unwrap()));

            let count = "require(OpCovInputCount(gen__cov_id) >= 2);";
            let position = "require(OpCovInputIdx(gen__cov_id, 0) != this.activeInputIndex);";
            let zero = "require(OpAuthOutputCount(this.activeInputIndex) == 0);";
            for (from, to) in [
                ("OpInputCovenantId(this.activeInputIndex)", "OpInputCovenantId(0)"),
                (count, ""),
                (count, "require(OpCovInputCount(gen__cov_id) >= 1);"),
                (position, "require(OpCovInputIdx(gen__cov_id, 1) != this.activeInputIndex);"),
                (position, "require(OpCovInputIdx(gen__cov_id, 0) == this.activeInputIndex);"),
                (position, "require(this.activeInputIndex != 0);"),
                (position, "if (false) { require(OpCovInputIdx(gen__cov_id, 0) != this.activeInputIndex); }"),
                (position, "gen__cov_id = OpInputCovenantId(0); require(OpCovInputIdx(gen__cov_id, 0) != this.activeInputIndex);"),
                (zero, ""),
                (zero, "require(OpAuthOutputCount(0) == 0);"),
                (zero, "require(OpAuthOutputCount(this.activeInputIndex) == 1);"),
                (zero, "if (false) { require(OpAuthOutputCount(this.activeInputIndex) == 0); }"),
            ] {
                let changed = original.replacen(from, to, 1);
                assert_ne!(changed, original);
                assert!(!accepts(&parse_contract_ast(&changed).unwrap()), "accepted replacement of {from} by {to}");
            }
            Ok(())
        })
        .unwrap();
}
