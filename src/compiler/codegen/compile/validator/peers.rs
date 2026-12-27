//! Verify ordinary peer selection against the source consumes clause.

use argent_validator::check::peers;
use silverscript_lang::ast::FunctionAst;

use super::reader::Reader;
use crate::compiler::model::{AppCompilationContext, EntryModel};

pub(super) fn check(model: &AppCompilationContext<'_>, entry: &EntryModel<'_>, target: &FunctionAst<'_>) -> bool {
    peers::check(&Reader::default(), model, entry.source(), entry, target)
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
                assert!(check(&model, entry, retained));
                let accepted = |text: &str| {
                    let contract = parse_contract_ast(text).unwrap();
                    let function = contract.functions.iter().find(|f| f.entrypoint && f.name == name).unwrap();
                    check(&model, entry, function)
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
    fn peer_identity_uses_the_declared_actor_and_index() {
        verify(
            include_str!("../../../../../tests/fixtures/emit/input_template_route_reuse/app.ag"),
            "step",
            &[
                ("gen__peer_template\n", "gen__wrong_template\n"),
                ("gen__peer_input_idx,", "this.activeInputIndex,"),
                ("gen__peer_prefix_len,\n", "gen__peer_suffix_len,\n"),
            ],
        );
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
                ("readInputState(gen__second_input_idx)", "readInputState(gen__first_input_idx)"),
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
    fn ranged_peer_traversal() {
        let bounds = "gen__accounts_position, 0, gen__accounts_count, 2";
        let append = "gen__accounts_authored_states =";
        verify(
            include_str!("../../../../../tests/fixtures/emit/entry_range_inputs_outputs/app.ag"),
            "rebalance",
            &[
                (bounds, "gen__accounts_position, 1, gen__accounts_count, 2"),
                (bounds, "gen__accounts_position, 0, other, 2"),
                (bounds, "gen__accounts_position, 0, gen__accounts_count, 1"),
                ("OpCovInputIdx(gen__cov_id, 1 +", "OpCovInputIdx(other, 1 +"),
                ("1 + gen__accounts_position", "1"),
                ("1 + gen__accounts_position", "1 + other"),
                ("gen__accounts_input_idx,", "this.activeInputIndex,"),
                ("gen__account_prefix.length", "gen__account_suffix.length"),
                ("gen__account_suffix.length", "gen__account_suffix_len"),
                ("gen__account_template\n", "other\n"),
                (append, "if (true) { gen__accounts_position = 1; } gen__accounts_authored_states ="),
            ],
        );
        verify(
            include_str!("../../../../../tests/fixtures/emit/entry_range_inputs/app.ag"),
            "inspect",
            &[("2 + gen__accounts_position", "1 + gen__accounts_position"), ("gen__accounts_input_idx,", "gen__first_input_idx,")],
        );
        let auth = "require(tx.inputs[gen__notes_input_idx].scriptPubKey == byte[](gen__note_fixed_spk));";
        verify(
            include_str!("../../../../../tests/fixtures/runtime/context_fixed_actor_scripts/app.ag"),
            "batch",
            &[(auth, ""), (auth, &format!("if (false) {{ {auth} }}")), (auth, &auth.replace("gen__note_fixed_spk", "other"))],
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
