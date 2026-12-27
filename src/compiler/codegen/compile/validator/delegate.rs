//! Project only top-level guards. Required opcodes must use the active input
//! directly or the tracked local whose binding the validator checks.

use argent_validator::delegate::{Guard, validate};
use silverscript_lang::ast::{BinaryOp, Expr, ExprKind, FunctionAst, Statement as Sil};

use super::identity::Identity;
use super::{COV, active, preserves, unary_call};
use crate::compiler::codegen::sil::{hidden_consumed_input_state_name, hidden_input_idx_name};
use crate::compiler::model::{AppCompilationContext, EntryModel};
use crate::compiler::syntax::EntryKind;

fn local(expr: &Expr<'_>, expected: &str) -> bool {
    matches!(&expr.kind, ExprKind::Identifier(name) if name == expected)
}

fn slot(expr: &Expr<'_>) -> Option<i64> {
    let ExprKind::Call { name, args, .. } = &expr.kind else { return None };
    let [id, slot] = args.as_slice() else { return None };
    let ExprKind::Int(i) = slot.kind else { return None };
    (name == "OpCovInputIdx" && local(id, COV)).then_some(i)
}

fn project(stmt: &Sil<'_>, index: &str, state: &str, actor: &Identity<'_>) -> Guard {
    if actor.matches(stmt, index, state) {
        return Guard::UseLeader;
    }
    match stmt {
        Sil::VariableDefinition { type_ref, name, expr: Some(expr), .. } if name == COV => {
            if type_ref.type_name() == "byte[32]" && unary_call(expr, "OpInputCovenantId").is_some_and(active) {
                Guard::BindActiveCovenant
            } else {
                Guard::Unsupported
            }
        }
        Sil::VariableDefinition { type_ref, name, expr: Some(expr), .. } if name == index && type_ref.type_name() == "int" => {
            slot(expr).map_or(Guard::Unsupported, Guard::BindLeaderSlot)
        }
        Sil::Require { expr, .. } => {
            let ExprKind::Binary { op, left, right } = &expr.kind else { return Guard::Unrelated };
            match (op, &right.kind) {
                (BinaryOp::Ge, ExprKind::Int(n)) if unary_call(left, "OpCovInputCount").is_some_and(|e| local(e, COV)) => {
                    Guard::MinInputs(*n)
                }
                (BinaryOp::Eq, ExprKind::Int(n)) if unary_call(left, "OpAuthOutputCount").is_some_and(active) => {
                    Guard::AuthorizedCount(*n)
                }
                (BinaryOp::Ne, _) if active(right) => slot(left).map_or(Guard::Unrelated, Guard::ActiveDiffersFromSlot),
                _ => Guard::Unrelated,
            }
        }
        _ if preserves(stmt, COV) && preserves(stmt, index) && preserves(stmt, state) => Guard::Unrelated,
        _ => Guard::Unsupported,
    }
}

pub(super) fn check(model: &AppCompilationContext<'_>, entry: &EntryModel<'_>, target: &FunctionAst<'_>) -> bool {
    if entry.source().kind != EntryKind::Delegate {
        return true;
    }
    let [leader] = entry.source().consumes.as_slice() else { return false };
    let Some(actor) = Identity::expected(model, entry, 0) else { return false };
    let index = hidden_input_idx_name(&leader.name);
    let state = hidden_consumed_input_state_name(&leader.name);
    // The guard scan can stop at the zero-output check. Later authored
    // requirements can still read leader.value through this same index.
    super::binding(&target.body, &index, "int").is_some()
        && validate(&target.body.iter().map(|s| project(s, &index, &state, &actor)).collect::<Vec<_>>())
}

#[cfg(test)]
fn check_variants(source: &str, changes: &[(&str, &str)]) {
    use std::path::PathBuf;

    use super::super::CompiledActors;
    use crate::compiler::loader::SourceSet;
    use crate::compiler::model::{AppCompilationContext, default_route_planner};
    use silverscript_lang::ast::{ContractAst, parse_contract_ast};

    let sources = SourceSet::discover_inline(PathBuf::from("app.ag"), source.to_owned()).unwrap();
    sources
        .with_resolved(|program| {
            let model = AppCompilationContext::from_resolved(&program, None, &Default::default(), &default_route_planner)?;
            let compiled = CompiledActors::from_model(&model)?;
            let (_, entry) = model.entries_in_app_order().find(|(_, e)| e.source().kind == EntryKind::Delegate).unwrap();
            let accepts = |contract: &ContractAst<'_>| {
                let target = contract.functions.iter().find(|f| f.name == entry.source().name).unwrap();
                check(&model, entry, target)
            };
            let original = compiled.format_actor(entry.id.actor)?;
            assert!(accepts(compiled.contract(entry.id.actor)?));
            assert!(accepts(&parse_contract_ast(&original).unwrap()));

            for &(from, to) in changes {
                let changed = original.replacen(from, to, 1);
                assert_ne!(changed, original);
                assert!(!accepts(&parse_contract_ast(&changed).unwrap()), "accepted replacement of {from} by {to}");
            }
            Ok(())
        })
        .unwrap();
}

#[test]
fn delegate_translation_read_shapes() {
    let same = r#"
        state Cell { int nonce; }
        actor Batch owns Cell {
            entry merge() consumes { item: Batch, } emits none {}
            delegate accept() consumes { lead: Batch, } {}
        }
        app Test { actor Batch; }
    "#;
    check_variants(same, &[("readInputState(gen__lead_input_idx)", "readInputState(this.activeInputIndex)")]);
    let fixed = r#"
        actor Master { entry burn() emits none {} }
        actor Worker { delegate assist() consumes { lead: Master, } {} }
        app Test { actor Master; actor Worker; }
    "#;
    check_variants(
        fixed,
        &[("gen__master_fixed_spk)", "gen__wrong_fixed_spk)"), ("tx.inputs[gen__lead_input_idx]", "tx.inputs[this.activeInputIndex]")],
    );
    let fixed_self = r#"
        actor Batch {
            entry merge() consumes { item: Batch, } emits none {}
            delegate accept() consumes { lead: Batch, } {}
        }
        app Test { actor Batch; }
    "#;
    check_variants(fixed_self, &[("tx.inputs[gen__lead_input_idx]", "tx.inputs[this.activeInputIndex]")]);
}

#[test]
fn delegate_translation() {
    let source = include_str!("../../../../../tests/fixtures/runtime/context_static_actor_spawn/app.ag");
    let count = "require(OpCovInputCount(gen__cov_id) >= 2);";
    let position = "require(OpCovInputIdx(gen__cov_id, 0) != this.activeInputIndex);";
    let binding = "gen__launcher_input_idx = OpCovInputIdx(gen__cov_id, 0)";
    let zero = "require(OpAuthOutputCount(this.activeInputIndex) == 0);";
    check_variants(
        source,
        &[
            ("OpInputCovenantId(this.activeInputIndex)", "OpInputCovenantId(0)"),
            (count, ""),
            (count, "require(OpCovInputCount(gen__cov_id) >= 1);"),
            (position, "require(OpCovInputIdx(gen__cov_id, 1) != this.activeInputIndex);"),
            (position, "require(OpCovInputIdx(gen__cov_id, 0) == this.activeInputIndex);"),
            (position, "require(this.activeInputIndex != 0);"),
            (position, "if (false) { require(OpCovInputIdx(gen__cov_id, 0) != this.activeInputIndex); }"),
            (position, "gen__cov_id = OpInputCovenantId(0); require(OpCovInputIdx(gen__cov_id, 0) != this.activeInputIndex);"),
            (binding, "gen__launcher_input_idx = OpCovInputIdx(gen__cov_id, 1)"),
            (binding, "gen__launcher_input_idx = this.activeInputIndex"),
            (binding, "gen__other_input_idx = OpCovInputIdx(gen__cov_id, 0)"),
            ("gen__launcher_input_idx,", "this.activeInputIndex,"),
            ("gen__launcher_state =", "gen__wrong_state ="),
            ("readInputStateWithTemplate(", "unknownRead("),
            ("gen__launcher_template\n", "gen__child_template\n"),
            ("gen__launcher_prefix_len,\n", "gen__wrong_prefix_len,\n"),
            ("Gen__LauncherState gen__launcher_state", "gen__launcher_input_idx = 0; Gen__LauncherState gen__launcher_state"),
            (zero, ""),
            (zero, "require(OpAuthOutputCount(this.activeInputIndex) == 0); gen__launcher_input_idx = 0;"),
            (zero, "require(OpAuthOutputCount(0) == 0);"),
            (zero, "require(OpAuthOutputCount(this.activeInputIndex) == 1);"),
            (zero, "if (false) { require(OpAuthOutputCount(this.activeInputIndex) == 0); }"),
        ],
    );
}
