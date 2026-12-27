//! Run the borrowed check for authorized output counts and singleton positions.

use silverscript_lang::ast::FunctionAst;

use super::reader::Reader;
use crate::compiler::model::EntryModel;

pub(super) fn check(entry: &EntryModel<'_>, target: &FunctionAst<'_>) -> bool {
    argent_validator::check::outputs::check(&Reader::default(), entry.source(), entry, target)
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
