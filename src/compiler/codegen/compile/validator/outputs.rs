//! Compare authorized output counts independently of the output planner.

use argent_validator::outputs::{Emits, Guard, Slot, enforces, ordered};
use silverscript_lang::ast::{BinaryOp, Expr, ExprKind, FunctionAst, Statement};

use super::{active, binding, falls_through, mixed, unary_call};
use crate::compiler::codegen::sil::{hidden_output_count_name, hidden_output_idx_name};
use crate::compiler::model::EntryModel;
use crate::compiler::syntax::{Cardinality, EmitSpec, EntryKind};

fn exact(statement: &Statement<'_>) -> Option<Guard> {
    let Statement::Require { expr, .. } = statement else { return None };
    let ExprKind::Binary { op: BinaryOp::Eq, left, right } = &expr.kind else { return None };
    let index = unary_call(left, "OpAuthOutputCount")?;
    let ExprKind::Int(literal) = right.kind else { return None };
    Some(Guard::Equal { active: active(index), literal })
}

// A valid entry has at most one range. Read its bounds from the resolved
// declaration so named constants work. Count the singleton handles from the
// source instead of reusing the planner's computed offset.
pub(super) fn declared(entry: &EntryModel<'_>) -> Option<Emits> {
    let handles = match &entry.source().emits {
        EmitSpec::None => return Some(Emits::Exact(0)),
        EmitSpec::DynamicScript { .. } => return Some(Emits::Exact(1)),
        EmitSpec::Outputs(handles) => handles,
    };
    let count = i64::try_from(handles.len()).ok()?;
    let mut ranges = handles.iter().enumerate().filter(|(_, h)| matches!(h.cardinality, Cardinality::Range { .. }));
    let Some((i, handle)) = ranges.next() else { return Some(Emits::Exact(count)) };
    let output = entry.current().outputs().get(i)?;
    if ranges.next().is_some() || output.handle() != handle.name {
        return None;
    }
    let (minimum, maximum) = output.cardinality().range_bounds()?;
    Some(Emits::Range { fixed: count - 1, minimum, maximum })
}

fn bound(statement: &Statement<'_>, name: &str, expected: BinaryOp) -> Option<i64> {
    let Statement::Require { expr, .. } = statement else { return None };
    let ExprKind::Binary { op, left, right } = &expr.kind else { return None };
    let (ExprKind::Identifier(local), ExprKind::Int(literal)) = (&left.kind, &right.kind) else { return None };
    (*op == expected && local == name).then_some(*literal)
}

// Require contiguous statements so the tested value can't be reassigned
// between the declaration and either bound.
pub(super) fn bounded(statements: &[Statement<'_>], opcode: &str, owner: fn(&Expr<'_>) -> bool) -> Option<Guard> {
    let [Statement::VariableDefinition { name, type_ref, expr: Some(value), .. }, lo, hi] = statements else { return None };
    let (count, subtract) = match &value.kind {
        ExprKind::Binary { op: BinaryOp::Sub, left, right } => {
            let ExprKind::Int(n) = right.kind else { return None };
            (left.as_ref(), n)
        }
        _ => (value, 0),
    };
    let index = unary_call(count, opcode)?;
    if type_ref.type_name() != "int" {
        return None;
    }
    Some(Guard::Bounded {
        active: owner(index),
        subtract,
        lower: bound(lo, name, BinaryOp::Ge)?,
        upper: bound(hi, name, BinaryOp::Le)?,
    })
}

// Recover the single, stable binding for this declared handle. Reject writes
// even inside loops and branches, and never use a nested definition as evidence.
fn slot(target: &FunctionAst<'_>, handle: &str, from_end: bool) -> Option<Slot> {
    let local = hidden_output_idx_name(handle);
    let (_, expr) = binding(&target.body, &local, "int")?;
    mixed::lookup(expr, from_end, "OpAuthOutputIdx", "OpAuthOutputCount", active)
}

fn slots(emits: &EmitSpec, target: &FunctionAst<'_>) -> Option<Vec<Slot>> {
    match emits {
        EmitSpec::None => Some(Vec::new()),
        EmitSpec::DynamicScript { name } => Some(vec![slot(target, name, false)?]),
        EmitSpec::Outputs(handles) => handles.iter().map(|h| slot(target, &h.name, false)).collect(),
    }
}

pub(super) fn check(entry: &EntryModel<'_>, target: &FunctionAst<'_>) -> bool {
    if entry.source().kind == EntryKind::Delegate {
        return true; // Rule 2 governs delegates.
    }
    let Some(source) = declared(entry) else { return false };
    // With zero outputs we have no handle binding to rule out an early
    // return. Never count a guard beyond an exit as evidence.
    match source {
        Emits::Exact(count) => {
            let Ok(count) = usize::try_from(count) else { return false };
            let Some(bindings) = slots(&entry.source().emits, target) else { return false };
            ordered(count, &bindings)
                && target
                    .body
                    .iter()
                    .take_while(|s| falls_through(s, &|_| true))
                    .filter_map(exact)
                    .any(|guard| enforces(&source, &guard))
        }
        Emits::Range { .. } => {
            let EmitSpec::Outputs(handles) = &entry.source().emits else { return false };
            let Some(range) = handles.iter().position(|h| matches!(h.cardinality, Cardinality::Range { .. })) else { return false };
            let local = hidden_output_count_name(&handles[range].name);
            let Some((position, _)) = binding(&target.body, &local, "int") else { return false };
            let Some(code) = target.body[position..].get(..3) else { return false };
            bounded(code, "OpAuthOutputCount", active).is_some_and(|guard| enforces(&source, &guard))
                && mixed::check(handles.len(), range, false, |i, from_end| slot(target, &handles[i].name, from_end))
        }
    }
}

#[cfg(test)]
mod tests {
    use std::path::PathBuf;

    use silverscript_lang::ast::parse_contract_ast;

    use super::check;
    use crate::compiler::codegen::compile::CompiledActors;
    use crate::compiler::loader::SourceSet;
    use crate::compiler::model::{AppCompilationContext, default_route_planner};

    fn verify_fixture(source: &str, changes: &[(&str, &str, &str)]) {
        let sources = SourceSet::discover_inline(PathBuf::from("outputs.ag"), source.to_owned()).unwrap();
        sources
            .with_resolved(|program| {
                let model = AppCompilationContext::from_resolved(&program, None, &Default::default(), &default_route_planner)?;
                let compiled = CompiledActors::from_model(&model)?;
                for (_, entry) in model.entries_in_app_order() {
                    let function = compiled
                        .contract(entry.id.actor)?
                        .functions
                        .iter()
                        .find(|f| f.entrypoint && f.name == entry.source().name)
                        .unwrap();
                    assert!(check(entry, function), "rejected {}", entry.source().name);
                }
                for &(name, from, to) in changes {
                    let (_, entry) = model.entries_in_app_order().find(|(_, e)| e.source().name == name).unwrap();
                    let original = compiled.format_actor(entry.id.actor)?;
                    let changed = original.replacen(from, to, 1);
                    assert_ne!(original, changed, "mutation missed {from}");
                    let contract = parse_contract_ast(&changed).unwrap();
                    let function = contract.functions.iter().find(|f| f.entrypoint && f.name == name).unwrap();
                    assert!(!check(entry, function), "accepted {from} -> {to}");
                }
                Ok(())
            })
            .unwrap();
    }

    #[test]
    fn exact_outputs() {
        let guard = "require(OpAuthOutputCount(this.activeInputIndex) == 1);";
        verify_fixture(
            include_str!("../../../../../tests/fixtures/emit/single_actor_self_consume/app.ag"),
            &[
                ("merge", guard, ""),
                ("merge", guard, "require(OpAuthOutputCount(0) == 1);"),
                ("merge", guard, "require(OpCovOutputCount(gen__cov_id) == 1);"),
                ("merge", guard, "require(OpAuthOutputCount(this.activeInputIndex) >= 1);"),
                ("merge", guard, "if (false) { require(OpAuthOutputCount(this.activeInputIndex) == 1); }"),
                ("hold", "require(OpAuthOutputCount(this.activeInputIndex) == 0);", guard),
                (
                    "hold",
                    "require(OpAuthOutputCount(this.activeInputIndex) == 0);",
                    "if (true) { return 1; } require(OpAuthOutputCount(this.activeInputIndex) == 0);",
                ),
            ],
        );
    }

    #[test]
    fn ranged_outputs() {
        let count = "OpAuthOutputCount(this.activeInputIndex)";
        let lo = "require(gen__next_output_count >= 1);";
        let hi = "require(gen__next_output_count <= 3);";
        verify_fixture(
            include_str!("../../../../../tests/fixtures/emit/entry_range_inputs_outputs/app.ag"),
            &[
                ("rebalance", count, "OpAuthOutputCount(0)"),
                ("rebalance", count, "OpAuthOutputCount(this.activeInputIndex) - 1"),
                ("rebalance", lo, ""),
                ("rebalance", lo, "if (true) { return 1; } require(gen__next_output_count >= 1);"),
                ("rebalance", hi, "require(gen__next_output_count <= 3); gen__next_output_count = 1;"),
                ("rebalance", hi, ""),
                ("rebalance", lo, "require(gen__next_output_count >= 0);"),
                ("rebalance", hi, "require(gen__next_output_count <= 4);"),
                ("rebalance", hi, "require(gen__next_output_count >= 3);"),
                ("rebalance", hi, "require(gen__accounts_count <= 3);"),
                ("rebalance", hi, "if (false) { require(gen__next_output_count <= 3); }"),
                ("rebalance", hi, "gen__next_output_count = 0; require(gen__next_output_count <= 3);"),
            ],
        );
        // A range between two singletons starts after one output but the
        // range count must subtract both.
        verify_fixture(
            include_str!("../../../../../tests/fixtures/emit/entry_range_outputs/app.ag"),
            &[
                ("distribute", "OpAuthOutputCount(this.activeInputIndex) - 2", count),
                ("distribute", "OpAuthOutputCount(this.activeInputIndex) - 2", "OpAuthOutputCount(this.activeInputIndex) - 1"),
            ],
        );
    }

    #[test]
    fn exact_slots() {
        let second = "int gen__part_b_output_idx = OpAuthOutputIdx(this.activeInputIndex, 1);";
        verify_fixture(
            include_str!("../../../../../tests/fixtures/runtime/context_observed_self_merge/asset.ag"),
            &[
                ("split", second, ""),
                ("split", second, "int gen__part_b_output_idx = OpAuthOutputIdx(this.activeInputIndex, 0);"),
                ("split", second, "int gen__part_b_output_idx = OpAuthOutputIdx(0, 1);"),
                ("split", second, "int gen__part_b_output_idx = OpAuthOutputIdx(this.activeInputIndex, 2);"),
                ("split", second, "int gen__part_b_output_idx = OpCovOutputIdx(owner, 1);"),
                ("split", second, "if (false) { int gen__part_b_output_idx = OpAuthOutputIdx(this.activeInputIndex, 1); }"),
                (
                    "split",
                    second,
                    "int gen__part_b_output_idx = OpAuthOutputIdx(this.activeInputIndex, 1); if (true) { gen__part_b_output_idx = 0; }",
                ),
            ],
        );
        // A dynamic script is a single authorized output, too.
        verify_fixture(include_str!("../../../../../examples/open_lineage/vault_v1.ag"), &[]);
    }

    #[test]
    fn mixed_slots() {
        let source = r#"
            actor Batch {
                entry distribute() emits {
                    first: Note, left: Note, notes: Note[0..=2], right: Note, last: Note
                } {
                    unrestricted(first.value);
                    unrestricted(left.value);
                    for (i, 0, notes.length, 2) { unrestricted(notes[i].value); }
                    unrestricted(right.value);
                    unrestricted(last.value);
                    become {
                        first <- Note(), left <- Note(), notes <- Note[](), right <- Note(), last <- Note()
                    };
                }
            }
            actor Note { entry close() emits none { require(self.value > 0); } }
            app Payments { actor Batch; actor Note; }
        "#;
        let left = "int gen__left_output_idx = OpAuthOutputIdx(this.activeInputIndex, 1);";
        let right = "OpAuthOutputCount(this.activeInputIndex) - 2";
        let last = "int gen__last_output_idx = OpAuthOutputIdx(";
        verify_fixture(
            source,
            &[
                ("distribute", left, ""),
                ("distribute", left, "int gen__left_output_idx = OpAuthOutputIdx(this.activeInputIndex, 0);"),
                ("distribute", left, "int gen__left_output_idx = OpAuthOutputIdx(0, 1);"),
                ("distribute", right, "2"),
                ("distribute", right, "OpAuthOutputCount(this.activeInputIndex) - 1"),
                ("distribute", right, "OpAuthOutputCount(0) - 2"),
                ("distribute", right, "OpAuthOutputCount(this.activeInputIndex) + 2"),
                ("distribute", right, "OpCovOutputCount(owner) - 2"),
                ("distribute", last, "int unrelated = OpAuthOutputIdx("),
                ("distribute", last, "int gen__last_output_idx = OpCovInputIdx("),
                ("distribute", last, "gen__right_output_idx = 0; int gen__last_output_idx = OpAuthOutputIdx("),
            ],
        );
    }
}
