//! Verify ordinary peer selection against the source consumes clause.

use argent_validator::{outputs::Slot, peers::ordered};
use silverscript_lang::ast::{Expr, ExprKind, FunctionAst, Statement};

use super::{COV, active, covenant, preserves, unary_call};
use crate::compiler::codegen::sil::hidden_input_idx_name;
use crate::compiler::model::EntryModel;
use crate::compiler::syntax::{Cardinality, EntryKind};

// Require exactly one write, a top-level definition. In particular an
// assignment in a branch cannot substitute for or invalidate the binding.
fn binding<'a, 'i>(body: &'a [Statement<'i>], local: &str, ty: &str) -> Option<(usize, &'a Expr<'i>)> {
    let mut writes = body.iter().enumerate().filter(|(_, stmt)| !preserves(stmt, local));
    let (position, Statement::VariableDefinition { name, type_ref, expr: Some(expr), .. }) = writes.next()? else { return None };
    (name == local && type_ref.type_name() == ty && writes.next().is_none()).then_some((position, expr))
}

fn slot(body: &[Statement<'_>], handle: &str, bound_at: usize) -> Option<Slot> {
    let (position, expr) = binding(body, &hidden_input_idx_name(handle), "int")?;
    let ExprKind::Call { name, args, .. } = &expr.kind else { return None };
    let [id, ordinal] = args.as_slice() else { return None };
    let ExprKind::Int(n) = ordinal.kind else { return None };
    (position > bound_at && name == "OpCovInputIdx").then_some(Slot { active: covenant(id), ordinal: n.try_into().ok()? })
}

pub(super) fn check(entry: &EntryModel<'_>, target: &FunctionAst<'_>) -> bool {
    let source = entry.source();
    if source.kind == EntryKind::Delegate || source.consumes.is_empty() {
        return true;
    }
    if source.consumes.iter().any(|h| matches!(h.cardinality, Cardinality::Range { .. })) {
        return true; // Fixed groups only.
    }
    let Some((bound_at, id)) = binding(&target.body, COV, "byte[32]") else { return false };
    let bound = unary_call(id, "OpInputCovenantId").is_some_and(active);
    let slots = source.consumes.iter().map(|peer| slot(&target.body, &peer.name, bound_at));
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
}
