//! Verify ordinary peer selection against the source consumes clause.

use argent_validator::{
    outputs::Slot,
    peers::{ordered, ranged},
};
use silverscript_lang::ast::{Expr, FunctionAst, Statement};

use super::{COV, active, covenant, mixed, outputs::bounded, preserves, unary_call};
use crate::compiler::codegen::sil::{hidden_input_count_name, hidden_input_idx_name};
use crate::compiler::model::EntryModel;
use crate::compiler::syntax::{Cardinality, EntryKind};

// Require exactly one write, a top-level definition. In particular an
// assignment in a branch cannot substitute for or invalidate the binding.
fn binding<'a, 'i>(body: &'a [Statement<'i>], local: &str, ty: &str) -> Option<(usize, &'a Expr<'i>)> {
    let mut writes = body.iter().enumerate().filter(|(_, stmt)| !preserves(stmt, local));
    let (position, Statement::VariableDefinition { name, type_ref, expr: Some(expr), .. }) = writes.next()? else { return None };
    (name == local && type_ref.type_name() == ty && writes.next().is_none()).then_some((position, expr))
}

fn slot(body: &[Statement<'_>], handle: &str, bound_at: usize, from_end: bool) -> Option<Slot> {
    let (position, expr) = binding(body, &hidden_input_idx_name(handle), "int")?;
    if position <= bound_at {
        return None;
    }
    mixed::lookup(expr, from_end, "OpCovInputIdx", "OpCovInputCount", covenant)
}

// Source cardinality comes from the resolved clause (including constants),
// never from the code generator's group plan. Require one stable length local.
fn ranged_group(entry: &EntryModel<'_>, target: &FunctionAst<'_>, index: usize, bound_at: usize, bound: bool) -> Option<bool> {
    let handles = &entry.source().consumes;
    let name = &handles.get(index)?.name;
    let input = entry.current().inputs().get(index)?;
    if input.handle() != name {
        return None;
    }
    let (minimum, maximum) = input.cardinality().range_bounds()?;
    let (position, _) = binding(&target.body, &hidden_input_count_name(name), "int")?;
    if position <= bound_at {
        return None;
    }
    let guard = bounded(target.body[position..].get(..3)?, "OpCovInputCount", covenant)?;
    Some(
        ranged(bound, handles.len().try_into().ok()?, minimum, maximum, &guard)
            && mixed::check(handles, index, true, |h, from_end| slot(&target.body, &h.name, bound_at, from_end)),
    )
}

pub(super) fn check(entry: &EntryModel<'_>, target: &FunctionAst<'_>) -> bool {
    let source = entry.source();
    if source.kind == EntryKind::Delegate || source.consumes.is_empty() {
        return true;
    }
    let Some((bound_at, id)) = binding(&target.body, COV, "byte[32]") else { return false };
    let bound = unary_call(id, "OpInputCovenantId").is_some_and(active);
    let mut ranges = source.consumes.iter().enumerate().filter(|(_, h)| matches!(h.cardinality, Cardinality::Range { .. }));
    if let Some((index, _)) = ranges.next() {
        return ranges.next().is_none() && ranged_group(entry, target, index, bound_at, bound).unwrap_or(false);
    }
    let slots = source.consumes.iter().map(|peer| slot(&target.body, &peer.name, bound_at, false));
    let Some(slots) = slots.collect::<Option<Vec<_>>>() else { return false };
    ordered(source.consumes.len(), bound, &slots)
}

#[cfg(test)]
mod tests {
    use std::path::PathBuf;

    use silverscript_lang::ast::parse_contract_ast;

    use super::check;
    use crate::compiler::codegen::compile::CompiledActors;
    use crate::compiler::loader::SourceSet;
    use crate::compiler::model::{AppCompilationContext, default_route_planner};

    fn verify(source: &str, name: &str, changes: &[(&str, &str)]) {
        let sources = SourceSet::discover_inline(PathBuf::from("peers.ag"), source.to_owned()).unwrap();
        sources
            .with_resolved(|program| {
                let model = AppCompilationContext::from_resolved(&program, None, &Default::default(), &default_route_planner)?;
                let (_, entry) = model.entries_in_app_order().find(|(_, e)| e.source().name == name).unwrap();
                let compiled = CompiledActors::from_model(&model)?;
                let original = compiled.format_actor(entry.id.actor)?;
                let retained = compiled.contract(entry.id.actor)?.functions.iter().find(|f| f.entrypoint && f.name == name).unwrap();
                assert!(check(entry, retained));
                let accepted = |text: &str| {
                    let contract = parse_contract_ast(text).unwrap();
                    let function = contract.functions.iter().find(|f| f.entrypoint && f.name == name).unwrap();
                    check(entry, function)
                };
                assert!(accepted(&original));
                for &(from, to) in changes {
                    let changed = original.replacen(from, to, 1);
                    assert_ne!(original, changed, "mutation missed {from}");
                    assert!(!accepted(&changed), "accepted {from} -> {to}");
                }
                Ok(())
            })
            .unwrap();
    }

    #[test]
    fn fixed_peers() {
        let source = r#"
            state CounterState { int count; }
            actor Counter owns CounterState {
                entry merge()
                consumes { first: Counter, second: Counter }
                emits none {
                    require(first.count + second.count > 0);
                }
            }
            app Test { actor Counter; }
        "#;
        let second = "int gen__second_input_idx = OpCovInputIdx(gen__cov_id, 2);";
        verify(
            source,
            "merge",
            &[
                ("OpInputCovenantId(this.activeInputIndex)", "OpInputCovenantId(0)"),
                ("OpCovInputIdx(gen__cov_id, 1)", "OpCovInputIdx(gen__cov_id, 0)"),
                (second, ""),
                (second, "int gen__second_input_idx = OpCovInputIdx(gen__cov_id, 1);"),
                (second, "int gen__second_input_idx = OpCovInputIdx(other, 2);"),
                (second, "if (false) { int gen__second_input_idx = OpCovInputIdx(gen__cov_id, 2); }"),
                (second, "gen__cov_id = OpInputCovenantId(0); int gen__second_input_idx = OpCovInputIdx(gen__cov_id, 2);"),
                (second, "int gen__second_input_idx = OpCovInputIdx(gen__cov_id, 2); if (true) { gen__second_input_idx = 0; }"),
            ],
        );
    }

    #[test]
    fn ranged_peers() {
        let source = include_str!("../../../../../tests/fixtures/emit/entry_range_inputs_outputs/app.ag");
        let count = "OpCovInputCount(gen__cov_id) - 1";
        let lo = "require(gen__accounts_count >= 0);";
        let hi = "require(gen__accounts_count <= 2);";
        verify(
            source,
            "rebalance",
            &[
                ("OpInputCovenantId(this.activeInputIndex)", "OpInputCovenantId(0)"),
                (count, "OpCovInputCount(other) - 1"),
                (count, "OpAuthOutputCount(this.activeInputIndex) - 1"),
                (count, "OpCovInputCount(gen__cov_id)"),
                (lo, ""),
                (lo, "require(gen__accounts_count >= 1);"),
                (hi, "require(gen__accounts_count <= 3);"),
                (hi, "if (false) { require(gen__accounts_count <= 2); }"),
                (hi, "require(gen__accounts_count <= 2); gen__accounts_count = 0;"),
            ],
        );
        // The group also contains the leader and two fixed peers.
        let mixed = source.replace(
            "accounts: Account[0..=MAX_INPUT_ACCOUNTS],",
            "left: Account, accounts: Account[0..=MAX_INPUT_ACCOUNTS], right: Account,",
        );
        let left = "int gen__left_input_idx = OpCovInputIdx(gen__cov_id, 1);";
        let right = "OpCovInputCount(gen__cov_id) - 1";
        verify(
            &mixed,
            "rebalance",
            &[
                ("OpCovInputCount(gen__cov_id) - 3", "OpCovInputCount(gen__cov_id) - 2"),
                (left, ""),
                (left, "int gen__left_input_idx = OpCovInputIdx(gen__cov_id, 0);"),
                (left, "int gen__left_input_idx = OpCovInputIdx(other, 1);"),
                (right, "2"),
                (right, "OpCovInputCount(other) - 1"),
                (right, "OpCovInputCount(gen__cov_id) - 2"),
                (right, "OpAuthOutputCount(this.activeInputIndex) - 1"),
                ("int gen__right_input_idx", "gen__left_input_idx = 0; int gen__right_input_idx"),
            ],
        );
    }
}
