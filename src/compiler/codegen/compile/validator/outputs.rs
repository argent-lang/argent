//! Compare authorized output counts independently of the output planner.

use argent_validator::outputs::{Emits, Guard, enforces};
use silverscript_lang::ast::{BinaryOp, ExprKind, FunctionAst, Statement};

use super::{active, unary_call};
use crate::compiler::model::EntryModel;
use crate::compiler::syntax::{Cardinality, EmitSpec, EntryKind};

fn exact(statement: &Statement<'_>) -> Option<Guard> {
    let Statement::Require { expr, .. } = statement else { return None };
    let ExprKind::Binary { op: BinaryOp::Eq, left, right } = &expr.kind else { return None };
    let index = unary_call(left, "OpAuthOutputCount")?;
    let ExprKind::Int(literal) = right.kind else { return None };
    Some(Guard::Equal { active: active(index), literal })
}

pub(super) fn check(entry: &EntryModel<'_>, target: &FunctionAst<'_>) -> bool {
    let source = entry.source();
    if source.kind == EntryKind::Delegate {
        return true; // Rule 2 governs delegates.
    }
    // The declared number counts current-covenant handles only, regardless
    // of how many actors are possible for one handle. Ignore spawn groups.
    let count = match &source.emits {
        EmitSpec::None => 0,
        EmitSpec::DynamicScript { .. } => 1,
        EmitSpec::Outputs(outputs) => {
            if outputs.iter().any(|o| matches!(o.cardinality, Cardinality::Range { .. })) {
                return true; // This first check covers only exact cardinalities.
            }
            outputs.len()
        }
    };
    let Ok(count) = i64::try_from(count) else { return false };
    // SilverScript's default entrypoint rules forbid early returns. A
    // successful entry executes each top-level require. This need not hold
    // for a require nested in a branch or loop.
    target.body.iter().filter_map(exact).any(|guard| enforces(&Emits::Exact(count), &guard))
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
            ],
        );
    }
}
