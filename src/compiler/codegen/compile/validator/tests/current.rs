use super::{AppCompilationContext, CompiledActors, PathBuf, Reader, SourceSet, default_route_planner, parse_contract_ast};
use crate::compiler::codegen::compile::validator::current;
use argent_validator::check::current::{check_inputs, check_locals, check_outputs};

fn verify(source: &str, changes: &[(&str, &str, &str)]) {
    let sources = SourceSet::discover_inline(PathBuf::from("current.ag"), source.to_owned()).unwrap();
    sources
        .with_resolved(|program| {
            let model = AppCompilationContext::from_resolved(&program, None, &Default::default(), &default_route_planner)?;
            let compiled = CompiledActors::from_model(&model)?;
            for (_, entry) in model.entries_in_app_order() {
                let name = &entry.source().name;
                let original = compiled.format_actor(entry.id.actor)?;
                let parsed = parse_contract_ast(&original).unwrap();
                let target = parsed.functions.iter().find(|f| f.entrypoint && f.name == *name).unwrap();
                let retained = compiled.contract(entry.id.actor)?.functions.iter().find(|f| f.entrypoint && f.name == *name).unwrap();
                let end = current::entry_end(&model, entry, retained)?.expect("retained prelude");
                assert_eq!(current::entry_end(&model, entry, target)?, Some(end), "{name}");
                for &(_, from, to) in changes.iter().filter(|(entry, _, _)| entry == name) {
                    let mut changed = original.clone();
                    let span = target.span.start()..target.span.end();
                    let own_body = &original[span.clone()];
                    let replacement = own_body.replacen(from, to, 1);
                    assert!(own_body != replacement, "{name}: mutation missed {from}");
                    changed.replace_range(span, &replacement);
                    let changed = parse_contract_ast(&changed).unwrap();
                    let target = changed.functions.iter().find(|f| f.entrypoint && f.name == *name).unwrap();
                    assert_eq!(current::entry_end(&model, entry, target)?, None, "{name}: accepted {from} -> {to}");
                }
            }
            for (name, _, _) in changes {
                assert!(model.entries_in_app_order().any(|(_, entry)| entry.source().name == *name), "missing entry {name}");
            }
            Ok(())
        })
        .unwrap();
}

#[test]
fn exact_current_cursors() {
    let source = include_str!("../../../../../../tests/fixtures/emit/single_actor_self_consume/app.ag");
    let sources = SourceSet::discover_inline(PathBuf::from("cursor.ag"), source.to_owned()).unwrap();
    sources
        .with_resolved(|program| {
            let model = AppCompilationContext::from_resolved(&program, None, &Default::default(), &default_route_planner)?;
            let compiled = CompiledActors::from_model(&model)?;
            let (_, entry) = model.entries_in_app_order().find(|(_, entry)| entry.source().name == "merge").unwrap();
            let target =
                compiled.contract(entry.id.actor)?.functions.iter().find(|func| func.entrypoint && func.name == "merge").unwrap();
            let facts = current::facts(&model, entry)?;
            let a = Reader::default();
            let statements = &target.body;
            assert_eq!(check_locals(&a, &facts.locals, statements, 0), Some(0));
            assert_eq!(check_inputs(&a, &facts, statements, 0), Some(5));
            assert_eq!(check_outputs(&a, &facts, statements, 5), Some(8));
            assert_eq!(check_inputs(&a, &facts, statements, 1), None);
            assert_eq!(check_outputs(&a, &facts, statements, 6), None);
            assert_eq!(check_inputs(&a, &facts, &statements[..4], 0), None);
            assert_eq!(check_outputs(&a, &facts, &statements[..7], 5), None);
            Ok(())
        })
        .unwrap();

    verify(
        source,
        &[
            ("merge", "byte[32] gen__cov_id =", "byte[33] gen__cov_id ="),
            ("merge", "OpCovInputCount(gen__cov_id) == 2", "OpCovInputCount(gen__cov_id) == 3"),
            (
                "merge",
                "OpCovInputIdx(gen__cov_id, 0) == this.activeInputIndex",
                "OpCovInputIdx(gen__cov_id, 0) != this.activeInputIndex",
            ),
            ("merge", "readInputState(gen__other_input_idx)", "readInputState(this.activeInputIndex)"),
            ("merge", "OpAuthOutputIdx(this.activeInputIndex, 0)", "OpAuthOutputIdx(this.activeInputIndex, 1)"),
            ("merge", "require(OpCovOutputCount(gen__cov_id) == OpAuthOutputCount(this.activeInputIndex));", ""),
            ("hold", "OpAuthOutputCount(this.activeInputIndex) == 0", "OpAuthOutputCount(this.activeInputIndex) == 1"),
        ],
    );
}

#[test]
fn exact_current_input_ranges() {
    verify(
        include_str!("../../../../../../tests/fixtures/emit/entry_range_inputs/app.ag"),
        &[
            ("inspect", "OpCovInputCount(gen__cov_id) - 3", "OpCovInputCount(gen__cov_id) - 2"),
            ("inspect", "gen__accounts_count >= 1", "gen__accounts_count >= 0"),
            ("inspect", "gen__accounts_count <= 3", "gen__accounts_count <= 2"),
            ("inspect", "AccountState[] gen__accounts_authored_states;", "AccountState[3] gen__accounts_authored_states;"),
            ("inspect", "AccountState[] gen__accounts_authored_states;", ""),
            ("inspect", "gen__accounts_position, 0, gen__accounts_count, 3", "gen__accounts_position, 0, gen__accounts_count, 4"),
            ("inspect", "gen__accounts_position, 0, gen__accounts_count, 3", "gen__accounts_position, 1, gen__accounts_count, 3"),
            ("inspect", "gen__accounts_position, 0, gen__accounts_count, 3", "gen__accounts_position, 0, gen__wrong_count, 3"),
            ("inspect", "2 + gen__accounts_position", "1 + gen__accounts_position"),
            ("inspect", "OpCovInputCount(gen__cov_id) - 1", "OpCovInputCount(gen__cov_id) - 2"),
            ("inspect", "AccountState gen__accounts_state =", "OtherState gen__accounts_state ="),
            ("inspect", "gen__accounts_authored_states.append(", "gen__wrong.append("),
            ("inspect", "append(\n                gen__accounts_state", "append(\n                gen__first_state"),
            ("inspect", "append(\n                gen__accounts_state\n            );", "append(gen__accounts_state); require(true);"),
        ],
    );
    verify(
        include_str!("../../../../../../tests/fixtures/emit/entry_range_inputs_outputs/app.ag"),
        &[
            ("rebalance", "gen__account_prefix.length", "gen__account_prefix_len"),
            ("rebalance", "gen__account_suffix.length", "gen__account_prefix.length"),
            (
                "rebalance",
                "gen__next_output_count = OpAuthOutputCount(this.activeInputIndex)",
                "gen__next_output_count = OpAuthOutputCount(this.activeInputIndex) - 0",
            ),
            ("rebalance", "OpCovOutputCount(gen__cov_id) ==", "OpCovOutputCount(gen__wrong_cov_id) =="),
        ],
    );
}

#[test]
fn exact_current_output_ranges() {
    verify(
        include_str!("../../../../../../tests/fixtures/emit/entry_range_outputs/app.ag"),
        &[
            ("distribute", "OpAuthOutputCount(this.activeInputIndex) - 2", "OpAuthOutputCount(this.activeInputIndex) - 1"),
            ("distribute", "OpAuthOutputIdx(this.activeInputIndex, 0)", "OpAuthOutputIdx(0, 0)"),
            ("distribute", "OpAuthOutputCount(this.activeInputIndex) - 1", "OpAuthOutputCount(this.activeInputIndex) - 2"),
            ("distribute", "require(gen__next_output_count >= 1);", ""),
            ("distribute", "require(gen__next_output_count <= 3);", "if (true) { require(gen__next_output_count <= 3); }"),
        ],
    );
    verify(include_str!("../../../../../../examples/open_lineage/vault_v1.ag"), &[]);
}

#[test]
fn exact_current_locals_and_fixed_authentication() {
    verify(
        include_str!("../../../../../../tests/fixtures/runtime/context_fixed_actor_scripts/app.ag"),
        &[
            ("batch", "byte[37] gen__note_fixed_spk = gen__note_fixed_spk_const;", ""),
            ("batch", "= gen__note_fixed_spk_const;", "= gen__other_fixed_spk_const;"),
            ("batch", "byte[37] gen__note_fixed_spk =", "byte[36] gen__note_fixed_spk ="),
            ("batch", "byte[](gen__note_fixed_spk)", "gen__note_fixed_spk"),
            ("issue", "byte[37] gen__note_fixed_spk = gen__note_fixed_spk_const;", ""),
        ],
    );
    let source = r#"
        state Cell { int nonce; }
        actor Bucket owns Cell {
            entry merge() consumes { item: Bucket } emits none {
                require(item.nonce > 0);
            }
            entry observe_self(cov_id remote_id)
            observes remote by remote_id { inputs { item: Bucket } }
            emits none {
                require(remote.inputs.item.nonce > 0);
            }
        }
        actor Other { entry hold() emits none {} }
        app Test { actor Bucket; actor Other; }
    "#;
    verify(
        source,
        &[
            ("merge", "int(gen__const_bucket_prefix_len)", "int(gen__const_bucket_suffix_len)"),
            ("merge", "int(gen__const_bucket_suffix_len)", "gen__const_bucket_suffix_len"),
            ("merge", "readInputStateWithTemplate(", "readInputState("),
            ("observe_self", "int(gen__const_bucket_prefix_len)", "int(gen__const_bucket_suffix_len)"),
        ],
    );
}

#[test]
fn exact_current_delegate_variants() {
    let source = r#"
        actor Master { entry burn() emits none {} }
        actor Worker {
            entry close() emits none {}
            entry close_many() emits workers: Worker[0..=2] {
                for (i, 0, workers.length, 2) { unrestricted(workers[i].value); }
                become workers <- Worker[]();
            }
            delegate assist() consumes { lead: Master, } {}
        }
        app Test { actor Master; actor Worker; }
    "#;
    verify(
        source,
        &[
            ("burn", "require(OpCovInputCount(gen__cov_id) == 1);", ""),
            ("assist", "OpCovInputCount(gen__cov_id) >= 2", "OpCovInputCount(gen__cov_id) >= 1"),
            (
                "assist",
                "OpCovInputIdx(gen__cov_id, 0) != this.activeInputIndex",
                "OpCovInputIdx(gen__cov_id, 0) == this.activeInputIndex",
            ),
            ("assist", "gen__lead_input_idx = OpCovInputIdx(gen__cov_id, 0)", "gen__lead_input_idx = OpCovInputIdx(gen__cov_id, 1)"),
            ("assist", "require(OpAuthOutputCount(this.activeInputIndex) == 0);", ""),
            ("close", "require(OpCovInputIdx(gen__cov_id, 0) == this.activeInputIndex);", ""),
            ("close_many", "require(OpCovInputIdx(gen__cov_id, 0) == this.activeInputIndex);", ""),
        ],
    );
    let fixed_self = r#"
        actor Batch {
            entry merge() consumes { item: Batch, } emits none {}
            delegate accept() consumes { lead: Batch, } {}
        }
        app Test { actor Batch; }
    "#;
    verify(fixed_self, &[("accept", "tx.inputs[this.activeInputIndex].scriptPubKey", "tx.inputs[gen__lead_input_idx].scriptPubKey")]);
}

#[test]
fn exact_current_neighbors_and_cache_field_shapes() {
    verify(include_str!("../../../../../../tests/fixtures/emit/observed_input_output_ranges/app.ag"), &[]);
    verify(include_str!("../../../../../../tests/fixtures/emit/state_expansion/app.ag"), &[]);
    let source = include_str!("../../../../../../tests/fixtures/emit/state_expansion/app.ag")
        .replace("entry hold() emits next: Forager", "entry hold() consumes { others: Forager[1..=2] } emits next: Forager");
    verify(
        &source,
        &[
            ("hold", "int[] gen__others_energy_values;", "byte[8][] gen__others_energy_values;"),
            ("hold", ".append(gen__others_state.energy)", ".append(energy)"),
        ],
    );
}

#[test]
fn exact_current_cache_rebuilds_authored_state() {
    let source = r#"
        state AssetState { int amount; bool enabled; }
        actor Controller {
            entry inspect() consumes { assets: Asset[1..=2] } emits none {
                require(assets[0].amount > 0);
            }
        }
        actor Asset owns AssetState {
            entry archive() emits next: Archive {
                unrestricted(next.value);
                become next <- Archive(AssetState { amount: amount, enabled: enabled });
            }
        }
        actor Archive owns AssetState { entry hold() emits none { require(amount > 0); } }
        app Test { actor Controller; actor Asset; actor Archive; }
    "#;
    verify(
        source,
        &[
            ("inspect", "Gen__AssetState gen__assets_state =", "AssetState gen__assets_state ="),
            ("inspect", "amount: gen__assets_state.amount", "amount: gen__assets_state.enabled"),
            ("inspect", "enabled: gen__assets_state.enabled", "other: gen__assets_state.enabled"),
        ],
    );
}

#[test]
fn exact_current_dispatch_neighbors_and_fixed_binding() {
    let source = r#"
        interface Check { fn verify(int value) -> bool; }
        state BoxState { int nonce; }
        actor Stateful owns BoxState implements Check {
            entry guarded() emits none { serve Check::verify as |value| => value >= nonce; }
        }
        actor Verifier implements Check {
            entry proves() emits none { serve Check::verify as |value| => value >= 7; }
        }
        actor Caller {
            entry call(int index, int second) emits none {
                p2sh_input service = bind_input(Verifier, index);
                p2sh_input another = bind_input(Verifier, second);
                require(Check::verify(service, 7));
                require(Check::verify(another, 8));
            }
        }
        app Test { actor Caller; actor Verifier; actor Stateful; }
    "#;
    verify(
        source,
        &[
            ("call", "byte[37] gen__verifier_fixed_spk = gen__verifier_fixed_spk_const;", ""),
            ("guarded", "require(OpAuthOutputCount(this.activeInputIndex) == 0);", ""),
            ("proves", "require(OpAuthOutputCount(this.activeInputIndex) == 0);", ""),
        ],
    );
}
