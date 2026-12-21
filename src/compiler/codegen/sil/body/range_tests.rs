//! Focused regressions for ranged entry-body lowering.

use std::path::PathBuf;

use super::*;
use crate::compiler::loader::SourceSet;

fn sil_contains(sil: &str, snippet: &str) -> bool {
    sil.split_ascii_whitespace().collect::<String>().contains(&snippet.split_ascii_whitespace().collect::<String>())
}

fn lower_test_body(source: &str, actor_name: &str) -> String {
    lower_test_body_result(source, actor_name).expect("body lowers")
}

fn lower_test_contract(source: &str, actor_name: &str) -> String {
    let sources = SourceSet::discover_inline(PathBuf::from("contract-lowering.ag"), source.to_string()).expect("sources discover");
    sources
        .with_resolved(|program| {
            let model = AppCompilationContext::from_resolved(
                &program,
                None,
                &std::collections::BTreeMap::new(),
                &crate::compiler::model::default_route_planner,
            )?;
            let actor_id = model.types.names[actor_name];
            let contract = super::super::ContractLowerer::new(actor_id, &model)?.lower_actor(&Default::default())?;
            Ok(silverscript_lang::ast::format_contract_ast(&contract))
        })
        .expect("contract lowers")
}

fn lower_test_body_result(source: &str, actor_name: &str) -> Result<String> {
    let sources = SourceSet::discover_inline(PathBuf::from("body-lowering.ag"), source.to_string())?;
    sources.with_resolved(|program| {
        let model = AppCompilationContext::from_resolved(
            &program,
            None,
            &std::collections::BTreeMap::new(),
            &crate::compiler::model::default_route_planner,
        )?;
        let actor = model.actor_by_decl(model.types.names[actor_name])?;
        let entry = actor.entries.first().expect("actor has an entry");
        let entry_id = model
            .entry_model_by_id(crate::compiler::syntax::node::EntryId {
                actor: model.types.names[&actor.name],
                index: actor.entries.iter().position(|candidate| std::ptr::eq(candidate, entry)).expect("entry belongs to actor"),
            })?
            .id;
        let state_values = StateValueTypes::new(entry_id.actor, &model)?;
        let input_references =
            super::super::state_boundary::plan_entry_input_references(entry_id, actor, entry, &model, &state_values)?;
        let mut body = lower_entry_body(entry_id, actor, entry, &model, &input_references, &state_values)?;
        let function = body.take_entrypoint(entry.name.clone(), Vec::new(), Vec::new());
        let span = sil::Span::default();
        let contract = silverscript_lang::ast::ContractAst {
            pragma: None,
            name: actor.name.clone(),
            params: Vec::new(),
            structs: Vec::new(),
            fields: Vec::new(),
            constants: Vec::new(),
            functions: vec![function],
            span,
            name_span: span,
        };
        Ok(silverscript_lang::ast::format_contract_ast(&contract))
    })
}

#[test]
fn lowers_singleton_and_ranged_input_values_by_lexical_binding() {
    let sil = lower_test_body(
        r#"
            const int MAX_ACCOUNTS = 3;

            state BatchState {}

            state AccountState {
                int balance;
                int value_note;
            }

            fn balance_of(AccountState account) -> int {
                return account.balance;
            }

            actor Batch owns BatchState {
                entry inspect(int[] positions)
                consumes {
                    account: Account,
                    accounts: Account[1..=MAX_ACCOUNTS],
                }
                emits none {
                    require(account.value > 0);
                    require(accounts[accounts.length].value > 0);
                    require(accounts[positions[accounts.length - 1]].value > 0);
                    require(accounts[positions[/* accounts[0].value */ 0]].value > 0);
                    require(accounts[/* guaranteed */ 0].value >= 0);
                    require(accounts[1].value >= 0);
                    require(accounts[0].balance >= 0);
                    require(accounts[positions[0]].balance >= 0);
                    require(accounts[0].cov_id == self.cov_id);
                    require(accounts[positions[0]].cov_id == self.cov_id);
                    AccountState first = state(accounts[0]);
                    AccountState selected = state(accounts[positions[0]]);
                    require(first.balance >= 0);
                    require(selected.balance >= 0);
                    require(balance_of(state(accounts[0])) >= 0);
                    require(accounts[0].value_note >= 0);
                    int parent = 0;
                    require(parent.accounts[0].value >= 0);
                    require("accounts[0].value" == "accounts[0].value");
                }
            }

            actor Account owns AccountState {}

            app Test {
                actor Batch;
                actor Account;
            }
        "#,
        "Batch",
    );

    assert!(sil.contains("tx.inputs[gen__account_input_idx].value"), "singleton input value was not lowered:\n{sil}");
    assert!(
        sil_contains(
            &sil,
            "tx.inputs[OpCovInputIdx(gen__cov_id, 2 + gen__checked_range_index(gen__accounts_count, gen__accounts_count))].value"
        ),
        "a one-past-end input index omitted its runtime check:\n{sil}"
    );
    assert!(
        sil_contains(
            &sil,
            "tx.inputs[OpCovInputIdx(gen__cov_id, 2 + gen__checked_range_index(positions[gen__accounts_count - 1], gen__accounts_count))].value"
        ),
        "nested range index was not lowered:\n{sil}"
    );
    assert!(
        sil_contains(
            &sil,
            "tx.inputs[OpCovInputIdx(gen__cov_id, 2 + gen__checked_range_index(positions[0], gen__accounts_count))].value"
        ),
        "comments in the source must not turn an index into a field access:\n{sil}"
    );
    assert!(
        sil.contains("tx.inputs[OpCovInputIdx(gen__cov_id, 2 + 0)].value"),
        "a guaranteed literal index retained a runtime check:\n{sil}"
    );
    assert!(
        sil_contains(&sil, "tx.inputs[OpCovInputIdx(gen__cov_id, 2 + gen__checked_range_index(1, gen__accounts_count))].value"),
        "an optional literal index omitted its runtime check:\n{sil}"
    );
    assert!(
        sil.contains("gen__accounts_authored_states[0].balance"),
        "ordinary ranged state projection did not use the private authenticated cache:\n{sil}"
    );
    assert!(sil.contains("OpInputCovenantId(OpCovInputIdx(gen__cov_id, 2 + 0))"), "range covenant id was not lowered:\n{sil}");
    assert!(sil.contains("AccountState first = gen__accounts_authored_states[0]"), "state(range[i]) was not reconstructed:\n{sil}");
    // The nested calls can wrap at different points depending on their prefix.
    let compact_sil = sil.split_ascii_whitespace().collect::<String>();
    let has_snippet = |snippet: &str| compact_sil.contains(&snippet.split_ascii_whitespace().collect::<String>());
    let checked_position = "gen__checked_range_index(positions[0], gen__accounts_count)";
    assert!(
        has_snippet(&format!("gen__accounts_authored_states[{checked_position}].balance")),
        "a variable field-projection index omitted its runtime check:\n{sil}"
    );
    assert!(
        has_snippet(&format!("OpInputCovenantId(OpCovInputIdx(gen__cov_id, 2 + {checked_position}))")),
        "a variable covenant-id index omitted its runtime check:\n{sil}"
    );
    assert!(
        has_snippet(&format!("AccountState selected = gen__accounts_authored_states[{checked_position}]")),
        "a variable state-reconstruction index omitted its runtime check:\n{sil}"
    );
    assert!(
        sil.contains("balance_of(gen__accounts_authored_states[0])"),
        "state(range[i]) was not reconstructed inside a function call:\n{sil}"
    );
    assert!(sil.contains("gen__accounts_authored_states[0].value_note"), "a longer authored field was not projected:\n{sil}");
    assert!(sil.contains("parent.accounts[0].value"), "a non-rooted input name was rewritten:\n{sil}");
    assert!(sil.contains(r#""accounts[0].value" == "accounts[0].value""#), "string contents were rewritten:\n{sil}");
}

#[test]
fn lowers_ranged_output_values_and_named_state_array_routes() {
    let sil = lower_test_body(
        r#"
            state BatchState {}
            state AccountState { int balance; }

            actor Batch owns BatchState {
                entry inspect(int[] positions)
                emits {
                    next: Account[1..=3],
                } {
                    AccountState[] next_states;
                    AccountState first = AccountState { balance: 1 };
                    next_states = next_states.append(first);

                    {
                        int[] positions_copy = positions;
                        require(positions_copy.length >= 0);
                    }
                    require(next.length == next_states.length);
                    require(next[next.length].value > 0);
                    require(next[positions[next_states.length - 1]].value > 0);
                    require(next[1].value > 0);
                    require(next[/* next[0].value */ 0].value >= 0);
                    require(next[0].balance >= 0);
                    require(next.length_note >= 0);
                    int parent = 0;
                    require(parent.next.length >= 0);
                    require(parent.next[0].value >= 0);
                    require("next[0].value" == "next[0].value");
                    become next <- Account[](next_states);
                }
            }

            actor Account owns AccountState {}
            app Test { actor Batch; actor Account; }
        "#,
        "Batch",
    );

    assert!(sil.contains("require(positions_copy.length >= 0);"), "an unrelated local was rewritten as the output range:\n{sil}");
    assert!(sil.contains("require(gen__next_output_count == next_states.length);"), "range output length was not lowered:\n{sil}");
    assert!(
        sil_contains(
            &sil,
            "tx.outputs[OpAuthOutputIdx(this.activeInputIndex, gen__checked_range_index(gen__next_output_count, gen__next_output_count))].value"
        ),
        "a one-past-end output index omitted its runtime check:\n{sil}"
    );
    assert!(
        sil_contains(
            &sil,
            "tx.outputs[OpAuthOutputIdx(this.activeInputIndex, gen__checked_range_index(positions[next_states.length - 1], gen__next_output_count))].value"
        ),
        "nested range output index was not lowered:\n{sil}"
    );
    assert!(
        sil_contains(
            &sil,
            "tx.outputs[OpAuthOutputIdx(this.activeInputIndex, gen__checked_range_index(1, gen__next_output_count))].value"
        ),
        "an optional output index omitted its runtime check:\n{sil}"
    );
    assert!(
        sil.contains("tx.outputs[OpAuthOutputIdx(this.activeInputIndex, 0)].value"),
        "comments in the source must not turn an output index into a field access:\n{sil}"
    );
    assert!(sil.contains("next[0].balance"), "ordinary output-handle syntax changed:\n{sil}");
    assert!(sil.contains("next.length_note"), "a longer output member name was rewritten:\n{sil}");
    assert!(sil.contains("parent.next.length"), "a non-rooted output length was rewritten:\n{sil}");
    assert!(sil.contains("parent.next[0].value"), "a non-rooted output name was rewritten:\n{sil}");
    assert!(sil.contains(r#""next[0].value" == "next[0].value""#), "string contents were rewritten:\n{sil}");
    assert!(
        sil.contains("require(next_states.length == gen__next_output_count);"),
        "state-array length was not tied to the range:\n{sil}"
    );
    assert!(
        sil.contains("for (gen__next_output_position, 0, gen__next_output_count, 3)"),
        "the bounded output route loop was not emitted:\n{sil}"
    );
    assert!(sil.contains("next_states[gen__next_output_position]"), "the state array was not indexed inside the route loop:\n{sil}");
}

#[test]
fn checks_literal_zero_against_optional_input_and_output_range_lengths() {
    let source = r#"
        state BatchState { int marker; }
        state AccountState { int balance; }

        actor Batch owns BatchState {
            entry inspect(AccountState[] next_states)
            consumes {
                accounts: Account[0..=2],
                tail: Account,
            }
            emits {
                next: Account[0..=2],
                tail_out: Account,
            } {
                require(accounts[0].value >= 0);
                require(next[0].value >= 0);
                require(accounts[accounts.length].value >= 0);
                require(next[next.length].value >= 0);
                unrestricted(tail_out.value);
                become {
                    next <- Account[](next_states),
                    tail_out <- Account(AccountState { balance: 0, }),
                };
            }
        }

        actor Account owns AccountState {
            entry hold() emits none { require(balance >= 0); }
        }
        app Test { actor Batch; actor Account; }
    "#;
    let sil = lower_test_body(source, "Batch");

    assert!(
        sil_contains(&sil, "tx.inputs[OpCovInputIdx(gen__cov_id, 1 + gen__checked_range_index(0, gen__accounts_count))].value"),
        "literal zero could alias the trailing input when the optional input range is empty:\n{sil}"
    );
    assert!(
        sil_contains(
            &sil,
            "tx.outputs[OpAuthOutputIdx(this.activeInputIndex, gen__checked_range_index(0, gen__next_output_count))].value"
        ),
        "literal zero could alias the trailing output when the optional output range is empty:\n{sil}"
    );
    assert!(
        sil_contains(&sil, "gen__checked_range_index(gen__accounts_count, gen__accounts_count)"),
        "nested input range length was not lowered before its runtime check:\n{sil}"
    );
    assert!(
        sil_contains(&sil, "gen__checked_range_index(gen__next_output_count, gen__next_output_count)"),
        "nested output range length was not lowered before its runtime check:\n{sil}"
    );
    crate::compile_inline("optional-range-index-zero.ag", source)
        .expect("optional range literal-zero checks compile through the SIL backend");
}

#[test]
fn permanently_empty_output_range_has_no_value_policy() {
    let source = r#"
        state BatchState { int marker; }
        state AccountState {
            int balance;
        }

        actor Batch owns BatchState {
            entry finish(AccountState[] next_states)
            emits {
                next: Account[0..=0],
            } {
                require(next.length == 0);
                become next <- Account[](next_states);
            }
        }

        actor Account owns AccountState {
            entry hold() emits none {}
        }
        app Test { actor Batch; actor Account; }
    "#;
    let sil = lower_test_body(source, "Batch");

    assert!(sil.contains("require(gen__next_output_count == 0);"), "empty range length was not lowered:\n{sil}");
    assert!(
        sil.contains("require(next_states.length == gen__next_output_count);"),
        "empty successor array was not tied to the range:\n{sil}"
    );
    crate::compile_inline("empty-output-range.ag", source).expect("a statically empty output range compiles");
}

#[test]
fn stateless_zero_max_range_preserves_build_route_metadata() {
    use crate::artifact::{CardinalityArtifact, EmitArtifact, RouteSuccessorArtifact};

    let out = tempfile::tempdir().expect("build directory");
    let artifact = crate::build_inline(
        "stateless-zero-range.ag",
        r#"
            actor V {
                entry finish() emits vs: V[0..=0] {
                    require(vs.length == 0);
                    become vs <- V[]();
                }
            }
        "#,
        out.path(),
    )
    .expect("a statically empty stateless range builds");
    let entry = &artifact.actor("V").expect("actor artifact").entries["finish"];
    let EmitArtifact::Outputs { outputs } = &entry.emits else { panic!("missing range output") };
    assert_eq!(outputs[0].cardinality, CardinalityArtifact::Range { minimum: 0, maximum: 0 });
    assert!(matches!(&entry.routes[0].successor, RouteSuccessorArtifact::Constructed { state_expr, .. } if state_expr.is_empty()));
    assert!(entry.hidden_params.is_empty());

    let manifest = std::fs::read(out.path().join("manifest.json")).expect("manifest file");
    let manifest: serde_json::Value = serde_json::from_slice(&manifest).expect("manifest JSON");
    let successor = &manifest["actors"][0]["entries"][0]["routes"][0]["successor"];
    assert_eq!(successor, &serde_json::json!({ "kind": "constructed", "actor": "V", "arity": "many", "state": null }));
}

#[test]
fn stateless_current_self_range_materializes_generated_fields() {
    let source = r#"
        state Payload { int amount; }
        actor Leaf owns Payload { entry finish() emits none { require(amount > 0); } }
        actor V {
            entry repeat() emits vs: V[1..=2] {
                unrestricted(vs[0].value);
                become vs <- V[]();
            }
            entry forward() emits leaf: Leaf {
                unrestricted(leaf.value);
                become leaf <- Leaf(Payload { amount: 7 });
            }
        }
    "#;
    let sil = lower_test_body(source, "V");
    assert!(sil_contains(&sil, "validateOutputState(OpAuthOutputIdx(this.activeInputIndex, gen__vs_output_position),"), "{sil}");
    let artifact = crate::compile_inline("routed-self-range.ag", source).expect("self range with generated fields compiles");
    assert!(!artifact.sil_abi.contract("V").expect("V contract").runtime_state.fields.is_empty());
}

#[test]
fn stateless_foreign_ranges_require_the_same_physical_layout_as_scalar_outputs() {
    for (clause, value_use, kind) in [
        ("spawns remote by genesis_id { outputs { vs: V[1..=2] } }", "unrestricted(remote.outputs.vs[0].value);", "spawn"),
        ("observes remote by self.remote_id { outputs { vs: V[1..=2] } }", "", "observe"),
    ] {
        let source = format!(
            "state Payload {{ int amount; }}
             state HostState {{ cov_id remote_id; }}
             actor Leaf owns Payload {{ entry finish() emits none {{ require(amount > 0); }} }}
             actor V {{ entry finish() emits none {{}} ROUTE }}
             actor Host owns HostState {{
                 entry check() {clause} emits none {{
                     {value_use}
                     require remote.outputs become {{ vs <- V[]() }};
                 }}
             }}"
        );
        let error = crate::compile_inline("stateless-foreign-range.ag", source.replace("ROUTE", "")).unwrap_err();
        assert!(error.message.contains(&format!("{kind} output `vs` targets an actor with an empty physical layout")), "{error}");
        crate::compile_inline(
            "stateless-foreign-range.ag",
            source.replace(
                "ROUTE",
                "entry forward() emits leaf: Leaf {
                    unrestricted(leaf.value);
                    become leaf <- Leaf(Payload { amount: 7 });
                }",
            ),
        )
        .expect("a foreign range can materialize generated fields just like a scalar output");
    }
}

#[test]
fn rejects_literal_range_value_indices_that_can_never_exist() {
    for (handle, index) in [("accounts", "-1"), ("accounts", "3"), ("next", "-1"), ("next", "3")] {
        let source = format!(
            r#"
                state BatchState {{}}
                state AccountState {{}}

                actor Batch owns BatchState {{
                    entry inspect(AccountState[] next_states)
                    consumes {{
                        accounts: Account[1..=3],
                    }}
                    emits {{
                        next: Account[1..=3],
                    }} {{
                        require({handle}[{index}].value >= 0);
                        unrestricted(next[0].value);
                        become next <- Account[](next_states);
                    }}
                }}

                actor Account owns AccountState {{}}
                app Test {{ actor Batch; actor Account; }}
            "#
        );
        let err = lower_test_body_result(&source, "Batch").expect_err("an impossible literal index must be rejected");
        assert!(
            err.to_string().contains(&format!("range `{handle}` index `{index}` is outside its declared positions `0..3`")),
            "unexpected error: {err}"
        );
    }
}

#[test]
fn records_ranged_current_inputs_as_reference_collections() {
    let sources = SourceSet::discover_inline(
        PathBuf::from("body-ranged-inputs.ag"),
        r#"
            const int MAX_ACCOUNTS = 3;

            state BatchState {}

            state AccountState {
                int balance;
            }

            actor Batch owns BatchState {
                entry inspect()
                consumes {
                    accounts: Account[1..=MAX_ACCOUNTS],
                }
                emits none {}
            }

            actor Account owns AccountState {}

            app Test {
                actor Batch;
                actor Account;
            }
        "#
        .to_string(),
    )
    .expect("source discovers");
    sources
        .with_resolved(|program| {
            let model = AppCompilationContext::from_resolved(
                &program,
                None,
                &std::collections::BTreeMap::new(),
                &crate::compiler::model::default_route_planner,
            )?;
            let actor = model.actor_by_decl(model.types.names["Batch"])?;
            let entry = actor.entries.first().expect("actor has an entry");
            let entry_id = model
                .entry_model_by_id(crate::compiler::syntax::node::EntryId {
                    actor: model.types.names[&actor.name],
                    index: actor.entries.iter().position(|candidate| std::ptr::eq(candidate, entry)).expect("entry belongs to actor"),
                })?
                .id;
            let state_values = StateValueTypes::new(entry_id.actor, &model)?;
            let input_references =
                super::super::state_boundary::plan_entry_input_references(entry_id, actor, entry, &model, &state_values)?;
            let account = model
                .entry_model_by_id(crate::compiler::syntax::node::EntryId {
                    actor: model.types.names[&actor.name],
                    index: actor.entries.iter().position(|candidate| std::ptr::eq(candidate, entry)).expect("entry belongs to actor"),
                })?
                .current()
                .inputs()
                .iter()
                .find(|input| input.handle() == "accounts")
                .expect("accounts interaction");
            assert!(
                model
                    .input_plan_by_id(crate::compiler::syntax::node::EntryId {
                        actor: model.types.names[&actor.name],
                        index: actor
                            .entries
                            .iter()
                            .position(|candidate| std::ptr::eq(candidate, entry))
                            .expect("entry belongs to actor")
                    })?
                    .consumed_range(account.id())
                    .is_some()
            );
            let input = input_references.consumed(account.id())?;
            assert_eq!(input.reference(), "accounts");
            let target = model.state_lowering_by_id(entry_id.actor)?.target(input.physical_target()).expect("account target");
            assert_eq!(target.source().as_str(), "AccountState");
            Ok(())
        })
        .expect("ranged input references are planned");
}

#[test]
fn rejects_a_bare_ranged_input_item_as_authored_state() {
    let source = r#"
        state BatchState {}
        state AccountState { int balance; }

        fn balance_of(AccountState account) -> int {
            return account.balance;
        }

        actor Batch owns BatchState {
            entry inspect() consumes { accounts: Account[1..=3], } emits none {
                REJECTED_BODY
            }
        }
        actor Account owns AccountState {
            entry hold() emits none {
                require(balance >= 0);
            }
        }
        app Test { actor Batch; actor Account; }
    "#;
    for body in ["AccountState account = accounts[0]; require(account.balance >= 0);", "require(balance_of(accounts[0]) >= 0);"] {
        let invalid = source.replace("REJECTED_BODY", body);
        let err = lower_test_body_result(&invalid, "Batch").expect_err("a ranged item is an input reference, not authored state");
        assert!(err.to_string().contains("use `state(accounts[0])`"), "unexpected error: {err}");
    }
}

#[test]
fn expanded_ranged_inputs_allow_available_projections_but_not_reconstruction() {
    let source = r#"
        state BatchState { cov_id observed_id; }
        state Capsule { int nonce; virtual detail; }
        state Details { int count; }
        state Expanded expands Capsule { detail: Details; }

        actor Batch owns BatchState {
            entry inspect() CLAUSE emits none {
                require(RANGE.length >= 1);
                require(RANGE[0].nonce >= 0);
                require(RANGE[0].value >= 0);
                require(RANGE[0].cov_id == COVENANT);
                EXTRA
            }
        }
        actor Vault owns Expanded {
            entry hold() emits none {
                require(nonce >= 0);
            }
        }
        app Test { actor Batch; actor Vault; }
    "#;
    for (clause, path, covenant, cache, index) in [
        ("consumes { vaults: Vault[1..=3], }", "vaults", "self.cov_id", "gen__vaults", "gen__cov_id, 1 + 0"),
        (
            "observes remote by self.observed_id { inputs { vaults: Vault[1..=3], } }",
            "remote.inputs.vaults",
            "self.observed_id",
            "gen__0_observed_0_vaults",
            "gen__remote_cov_id, 0",
        ),
    ] {
        let source = source.replace("CLAUSE", clause).replace("RANGE", path).replace("COVENANT", covenant);
        let valid = source.replace("EXTRA", "");
        let sil = lower_test_body(&valid, "Batch");
        assert!(sil.contains(&format!("{cache}_nonce_values[0]")), "available field did not project:\n{sil}");
        assert!(sil.contains(&format!("tx.inputs[OpCovInputIdx({index})].value")), "native value did not lower:\n{sil}");
        crate::compile_inline("expanded-ranged-input.ag", valid)
            .expect("available projections from an expanded ranged input compile through the full Sil backend");

        for body in [format!("require({path}[0].detail.count >= 0);"), format!("Expanded opened = state({path}[0]);")] {
            let invalid = source.replace("EXTRA", &body);
            let err = lower_test_body_result(&invalid, "Batch").expect_err("expanded preimages are unavailable for ranged inputs");
            assert!(err.to_string().contains("validated preimage"), "unexpected error: {err}");
        }
    }
}

#[test]
fn unrestricted_validates_ranged_output_indices_under_the_handle_policy() {
    let source = r#"
        state BatchState { int marker; }
        state AccountState { int balance; }
        actor Batch owns BatchState {
            entry inspect(int index, AccountState[] states) emits { next: Account[1..=3], } {
                UNRESTRICTED
                become next <- Account[](states);
            }
        }
        actor Account owns AccountState {
            entry hold() emits none {
                require(balance >= 0);
            }
        }
        app Test { actor Batch; actor Account; }
    "#;
    for index in ["-1", "3"] {
        let invalid = source.replace("UNRESTRICTED", &format!("unrestricted(next[{index}].value);"));
        let err = crate::compile_inline(format!("unrestricted-ranged-output-invalid-{index}.ag"), &invalid)
            .expect_err("unrestricted must enforce the declared maximum");
        assert!(
            err.to_string().contains(&format!("range `next` index `{index}` is outside its declared positions `0..3`")),
            "unexpected error: {err}"
        );
    }

    for (name, index) in [("literal", "2"), ("variable", "index")] {
        let valid = source.replace("UNRESTRICTED", &format!("unrestricted(next[{index}].value);"));
        crate::compile_inline(format!("unrestricted-ranged-output-{name}.ag"), &valid)
            .unwrap_or_else(|err| panic!("{name} unrestricted range index should follow the handle-level policy: {err}"));
    }
}

#[test]
fn lowers_observed_output_range_length_and_values() {
    let source = r#"
        state ItemState { int amount; }
        state ObsState { cov_id target_id; }
        actor Item owns ItemState {
            entry keep() emits next: Item {
                require(next.value == self.value);
                become next <- self;
            }
        }
        actor Observer owns ObsState {
            entry check(int idx)
            observes remote by self.target_id {
                inputs { items: Item[1..=2] }
                outputs {
                    head: Item,
                    items: Item[1..=2],
                }
            }
            emits next: Observer {
                require(remote.inputs.items.length == remote.outputs.items.length);
                require(remote.outputs.head.value > 0);
                require(remote.outputs.items[0].value > 0);
                require(remote.outputs.items[idx].value > 0);
                require(next.value == self.value);
                become next <- self;
            }
        }
        app ObsRangeLen { actor Item; actor Observer; }
    "#;
    let lowered = lower_test_body(source, "Observer");
    assert!(lowered.contains("gen__0_observed_output_1_items_output_count"), "{lowered}");
    assert!(lowered.contains("tx.outputs[gen__remote_head_output_idx].value"), "{lowered}");
    assert!(lowered.contains("OpCovOutputIdx(gen__remote_cov_id, 1 + 0)"), "{lowered}");
    assert!(
        sil_contains(
            &lowered,
            "OpCovOutputIdx(gen__remote_cov_id, 1 + gen__checked_range_index(idx, gen__0_observed_output_1_items_output_count))"
        ),
        "{lowered}"
    );
    crate::compile_inline("observed-output-range-length-and-values.ag", source)
        .expect("observed output range .length and .value must compile through Sil");
}

#[test]
fn scoped_observed_output_virtual_witness_supports_multiple_outputs_and_blocks_leaks() {
    let two_outputs = r#"
        state Capsule {
            int amount;
            virtual policy;
        }
        state ObsState {
            cov_id target_id;
            actor_type<Capsule> target_type;
        }
        actor Observer owns ObsState {
            entry split()
            observes target by self.target_id {
                inputs { src: self.target_type }
                outputs {
                    left: self.target_type,
                    right: self.target_type,
                }
            }
            emits next: Observer {
                Capsule l = { amount: 1 };
                Capsule r = { amount: 2 };
                require target.outputs become {
                    left <- self.target_type(l),
                    right <- self.target_type(r),
                };
                require(next.value == self.value);
                become next <- self;
            }
        }
        app TwoVirtualObs { actor Observer; }
    "#;
    let lowered = lower_test_body(two_outputs, "Observer");
    assert!(lowered.contains("policy: gen__target_left_next_policy"), "{lowered}");
    assert!(lowered.contains("policy: gen__target_right_next_policy"), "{lowered}");
    crate::compile_inline("two-observed-outputs-virtual.ag", two_outputs)
        .expect("two observed outputs of the same virtual-slot state should each bind their own witness");

    let leak_into_unrelated = r#"
        state Capsule {
            int amount;
            virtual policy;
        }
        state ObsState {
            cov_id target_id;
            actor_type<Capsule> target_type;
            byte[32] expected_hash;
        }
        actor Observer owns ObsState {
            entry leak_check()
            observes target by self.target_id {
                inputs { src: self.target_type }
                outputs { dst: self.target_type }
            }
            emits next: Observer {
                Capsule unrelated = { amount: 42 };
                require(digest(unrelated) == expected_hash);
                Capsule dst_state = { amount: 1 };
                require target.outputs become {
                    dst <- self.target_type(dst_state),
                };
                require(next.value == self.value);
                become next <- self;
            }
        }
        app VirtualWitnessLeak { actor Observer; }
    "#;
    let digest_err = crate::compile_inline("virtual-witness-leak.ag", leak_into_unrelated)
        .expect_err("abstract state with virtual fields must not support digest(...)");
    assert!(digest_err.to_string().contains("abstract state `Capsule`"), "unexpected error: {digest_err}");

    let shared_across_routes = r#"
        state Capsule {
            int amount;
            virtual policy;
        }
        state ObsState {
            cov_id target_id;
            actor_type<Capsule> target_type;
        }
        fn bump(Capsule c) -> Capsule {
            return Capsule { amount: c.amount + 1 };
        }
        actor Observer owns ObsState {
            entry shared()
            observes target by self.target_id {
                inputs { src: self.target_type }
                outputs {
                    left: self.target_type,
                    right: self.target_type,
                }
            }
            emits next: Observer {
                Capsule shared_state = bump(state(target.inputs.src));
                require target.outputs become {
                    left <- self.target_type(shared_state),
                    right <- self.target_type(shared_state),
                };
                require(next.value == self.value);
                become next <- self;
            }
        }
        app SharedVirtualObs { actor Observer; }
    "#;
    let shared_lowered = lower_test_body(shared_across_routes, "Observer");
    assert!(shared_lowered.contains("Capsule shared_state = bump("), "{shared_lowered}");
    assert!(shared_lowered.contains("policy: gen__target_left_next_policy"), "{shared_lowered}");
    assert!(shared_lowered.contains("policy: gen__target_right_next_policy"), "{shared_lowered}");
    crate::compile_inline("shared-virtual-obs.ag", shared_across_routes)
        .expect("one abstract-state local shared across two observed outputs must materialize each output's witness at become");
}

#[test]
fn abstract_virtual_state_rejects_direct_field_access_construction_ownership_and_unwitnessed_outputs() {
    let explicit_virtual_ctor = r#"
        state Capsule { int amount; virtual policy; }
        state ObsState { cov_id target_id; actor_type<Capsule> target_type; }
        actor Observer owns ObsState {
            entry bad(byte[32] raw)
            observes target by self.target_id {
                inputs { src: self.target_type }
                outputs { dst: self.target_type }
            }
            emits next: Observer {
                Capsule next_c = { amount: 1, policy: raw };
                require target.outputs become { dst <- self.target_type(next_c) };
                require(next.value == self.value);
                become next <- self;
            }
        }
        app BadVirtualCtor { actor Observer; }
    "#;
    let err = crate::compile_inline("bad-virtual-ctor.ag", explicit_virtual_ctor)
        .expect_err("constructing a virtual field on an abstract state must fail");
    assert!(err.to_string().contains("virtual"), "unexpected error: {err}");

    let project_virtual_input = r#"
        state Capsule { int amount; virtual policy; }
        state ObsState { cov_id target_id; actor_type<Capsule> target_type; }
        actor Observer owns ObsState {
            entry bad(byte[32] expected)
            observes target by self.target_id {
                inputs { src: self.target_type }
            }
            emits next: Observer {
                require(target.inputs.src.policy == expected);
                require(next.value == self.value);
                become next <- self;
            }
        }
        app BadVirtualProject { actor Observer; }
    "#;
    let err = crate::compile_inline("bad-virtual-project.ag", project_virtual_input)
        .expect_err("projecting a virtual field from an abstract observed input must fail");
    assert!(err.to_string().contains("virtual field `policy`"), "unexpected error: {err}");

    let read_local_virtual = r#"
        state Capsule { int amount; virtual policy; }
        state ObsState { cov_id target_id; actor_type<Capsule> target_type; }
        actor Observer owns ObsState {
            entry bad(byte[32] expected)
            observes target by self.target_id {
                inputs { src: self.target_type }
                outputs { dst: self.target_type }
            }
            emits next: Observer {
                Capsule next_c = { amount: 1 };
                require(next_c.policy == expected);
                require target.outputs become { dst <- self.target_type(next_c) };
                require(next.value == self.value);
                become next <- self;
            }
        }
        app BadLocalVirtual { actor Observer; }
    "#;
    crate::compile_inline("bad-local-virtual.ag", read_local_virtual)
        .expect_err("reading a virtual field on an abstract local must fail");

    let own_abstract_zero_fill = r#"
        state Capsule { int amount; virtual policy; }
        actor Owner owns Capsule {
            entry step() emits next: Owner {
                Capsule out = { amount: amount + 1 };
                require(next.value == self.value);
                become next <- Owner(out);
            }
        }
        app ZeroFillOwner { actor Owner; }
    "#;
    let owner_lowered = lower_test_body(own_abstract_zero_fill, "Owner");
    assert!(
        owner_lowered.contains("policy: byte[32](0x0000000000000000000000000000000000000000000000000000000000000000)"),
        "{owner_lowered}"
    );
    crate::compile_inline("zero-fill-abstract-owner.ag", own_abstract_zero_fill)
        .expect("a concrete actor owning an abstract state must compile and zero-fill unbound virtual fields");

    let own_pure_virtual = r#"
        state PureVirtual { virtual policy; }
        actor Dummy owns PureVirtual {
            entry keep() emits next: Dummy {
                require(next.value == self.value);
                become next <- Dummy(PureVirtual {});
            }
        }
        app PureVirtualOwner { actor Dummy; }
    "#;
    let err =
        crate::compile_inline("pure-virtual-owner.ag", own_pure_virtual).expect_err("directly owning an all-virtual state must fail");
    assert!(
        err.to_string().contains("state `PureVirtual` has only `virtual` fields and can only be used as an `expands` base"),
        "unexpected error: {err}"
    );

    let bare_virtual_read = r#"
        state Capsule { int amount; virtual policy; }
        actor Owner owns Capsule {
            entry bad(byte[32] expected) emits none { require(policy == expected); }
        }
        app BareVirtualRead { actor Owner; }
    "#;
    let err = crate::compile_inline("bare-virtual-read.ag", bare_virtual_read)
        .expect_err("bare read of an unbound virtual field on self must fail");
    assert!(err.to_string().contains("virtual field `policy`"), "unexpected error: {err}");

    let self_virtual_read = r#"
        state Capsule { int amount; virtual policy; }
        actor Owner owns Capsule {
            entry bad(byte[32] expected) emits none { require(self.policy == expected); }
        }
        app SelfVirtualRead { actor Owner; }
    "#;
    let err = crate::compile_inline("self-virtual-read.ag", self_virtual_read)
        .expect_err("self.<virtual> read on an unbound virtual field must fail");
    assert!(err.to_string().contains("virtual field `policy`"), "unexpected error: {err}");

    let helper_virtual_capture = r#"
        state Capsule { int amount; virtual policy; }
        actor Owner owns Capsule {
            fn leak() -> byte[32] { return policy; }
            entry bad(byte[32] expected) emits none { require(leak() == expected); }
        }
        app HelperVirtualCapture { actor Owner; }
    "#;
    let err = crate::compile_inline("helper-virtual-capture.ag", helper_virtual_capture)
        .expect_err("capturing an unbound virtual field in an actor helper must fail");
    assert!(err.to_string().contains("unbound virtual field `policy`"), "unexpected error: {err}");

    let open_spawn_abstract = r#"
        state Capsule { int amount; virtual policy; }
        state LauncherState { actor_type<Capsule> child_type; }
        actor Launcher owns LauncherState {
            entry launch()
            spawns children by child_id {
                outputs { child: self.child_type }
            }
            emits none {
                Capsule init = { amount: 1 };
                unrestricted(children.outputs.child.value);
                require children.outputs become { child <- self.child_type(init) };
            }
        }
        app BadSpawnAbstract { actor Launcher; }
    "#;
    let err = crate::compile_inline("bad-spawn-abstract.ag", open_spawn_abstract)
        .expect_err("spawning an open abstract state must be rejected cleanly");
    assert!(err.to_string().contains("cannot target abstract state `Capsule`"), "unexpected error: {err}");

    let ranged_observe_abstract = r#"
        state Capsule { int amount; virtual policy; }
        state ObsState { cov_id target_id; actor_type<Capsule> target_type; }
        actor Observer owns ObsState {
            entry check()
            observes target by self.target_id {
                inputs { src: self.target_type }
                outputs { items: self.target_type[1..=2] }
            }
            emits next: Observer {
                Capsule[] outs;
                outs = outs.append(Capsule { amount: 1 });
                require target.outputs become { items <- self.target_type[](outs) };
                require(next.value == self.value);
                become next <- self;
            }
        }
        app BadRangedAbstract { actor Observer; }
    "#;
    let err = crate::compile_inline("bad-ranged-abstract.ag", ranged_observe_abstract)
        .expect_err("ranged observed outputs materialized via become on an abstract state must be rejected cleanly");
    assert!(
        err.to_string().contains("cannot materialize observed output range `target.items` of abstract state `Capsule`"),
        "unexpected error: {err}"
    );

    let count_only_ranged_abstract = r#"
        state Capsule { int amount; virtual policy; }
        state ObsState { cov_id target_id; actor_type<Capsule> target_type; }
        actor Observer owns ObsState {
            entry check_counts()
            observes target by self.target_id {
                inputs { src: self.target_type }
                outputs { items: self.target_type[0..=2] }
            }
            emits next: Observer {
                require(target.inputs.src.amount >= 0);
                require(next.value == self.value);
                become next <- self;
            }
        }
        app CountOnlyRangedAbstract { actor Observer; }
    "#;
    let ranged_obs_sil = lower_test_contract(count_only_ranged_abstract, "Observer");
    assert!(
        ranged_obs_sil.contains("OpCovOutputCount(gen__target_cov_id)"),
        "count-only ranged observer must still check observed output range bounds:\n{ranged_obs_sil}"
    );
    assert!(
        !ranged_obs_sil.contains("gen__target_items_next_policy"),
        "count-only ranged observer must not allocate virtual output witnesses:\n{ranged_obs_sil}"
    );
    crate::compile_inline("count-only-ranged-abstract.ag", count_only_ranged_abstract)
        .expect("count-only ranged observed output on an abstract state must compile cleanly");

    let count_only_singleton_abstract = r#"
        state Capsule { int amount; virtual policy; }
        state ObsState { cov_id target_id; actor_type<Capsule> target_type; }
        actor Observer owns ObsState {
            entry check_count()
            observes target by self.target_id {
                inputs { src: self.target_type }
                outputs { dst: self.target_type }
            }
            emits next: Observer {
                require(target.inputs.src.amount >= 0);
                require(next.value == self.value);
                become next <- self;
            }
        }
        app CountOnlySingletonAbstract { actor Observer; }
    "#;
    let singleton_obs_sil = lower_test_contract(count_only_singleton_abstract, "Observer");
    assert!(
        !singleton_obs_sil.contains("gen__target_dst_next_policy"),
        "count-only singleton observer without `require ... outputs become` must not allocate unused virtual output witnesses:\n{singleton_obs_sil}"
    );
    crate::compile_inline("count-only-singleton-abstract.ag", count_only_singleton_abstract)
        .expect("count-only singleton observed output on an abstract state must compile cleanly");

    let virtual_in_memory_state = r#"
        state BadMem { int x; virtual nested_secret; }
        state Capsule { int amount; virtual policy; }
        state Expanded expands Capsule { policy: BadMem; }
        actor Holder owns Expanded {
            entry check() emits next: Holder {
                require(policy.x >= 0);
                require(next.value == self.value);
                become next <- self;
            }
        }
        app BadVirtualMem { actor Holder; }
    "#;
    let err = crate::compile_inline("bad-virtual-mem.ag", virtual_in_memory_state)
        .expect_err("expansion memory states containing virtual fields must be rejected");
    assert!(err.to_string().contains("expansion memory states cannot contain virtual fields"), "unexpected error: {err}");

    let pure_virtual_obs = r#"
        state PureVirtual { virtual policy; }
        state ObsState { cov_id target_id; actor_type<PureVirtual> target_type; }
        actor Observer owns ObsState {
            entry step()
            observes target by self.target_id {
                inputs { src: self.target_type }
                outputs { dst: self.target_type }
            }
            emits next: Observer {
                require target.outputs become { dst <- self.target_type(PureVirtual {}) };
                require(next.value == self.value);
                become next <- self;
            }
        }
        app PureVirtualObs { actor Observer; }
    "#;
    let err = crate::compile_inline("pure-virtual-obs.ag", pure_virtual_obs)
        .expect_err("using an all-virtual state in actor_type<...> must fail");
    assert!(
        err.to_string().contains("state `PureVirtual` has only `virtual` fields and can only be used as an `expands` base"),
        "unexpected error: {err}"
    );

    let pure_virtual_inline_open_obs = r#"
        state VaultBase { virtual policy; }
        state ObsState { cov_id target_id; }
        actor Observer owns ObsState {
            entry count_only()
            observes target by self.target_id {
                inputs { item: actor_type<VaultBase> as vault }
                outputs { dst: vault }
            }
            emits next: Observer {
                require(target.inputs.item.value > 0);
                require(next.value == self.value);
                become next <- self;
            }
        }
        app PureVirtualInlineOpenObs { actor Observer; }
    "#;
    let err = crate::compile_inline("pure-virtual-inline-open-obs.ag", pure_virtual_inline_open_obs)
        .expect_err("inline open observation over an all-virtual state must fail");
    assert!(
        err.to_string().contains("state `VaultBase` has only `virtual` fields and can only be used as an `expands` base"),
        "unexpected error: {err}"
    );

    let pure_virtual_entry_param = r#"
        state PureVirtual { virtual policy; }
        state HostState { int tag; }
        actor Host owns HostState {
            entry bad(PureVirtual snap) emits none {
                require(self.tag >= 0);
            }
        }
        app PureVirtualParam { actor Host; }
    "#;
    let err = crate::compile_inline("pure-virtual-param.ag", pure_virtual_entry_param)
        .expect_err("using an all-virtual state as an entry parameter must fail");
    assert!(
        err.to_string().contains("state `PureVirtual` has only `virtual` fields and can only be used as an `expands` base"),
        "unexpected error: {err}"
    );

    let pure_virtual_helper_and_local = r#"
        state PureVirtual { virtual policy; }
        state HostState { int tag; }
        fn make() -> PureVirtual {
            return PureVirtual {};
        }
        actor Host owns HostState {
            entry bad() emits none {
                PureVirtual snap = make();
                require(self.tag >= 0);
            }
        }
        app PureVirtualHelper { actor Host; }
    "#;
    let err = crate::compile_inline("pure-virtual-helper.ag", pure_virtual_helper_and_local)
        .expect_err("using an all-virtual state in a helper or local must fail");
    assert!(
        err.to_string().contains("state `PureVirtual` has only `virtual` fields and can only be used as an `expands` base"),
        "unexpected error: {err}"
    );

    let pure_virtual_expanded_and_raw_observer = r#"
        state VaultBase { virtual policy; }
        state VaultPolicy { int limit; }
        state VaultState expands VaultBase { policy: VaultPolicy; }
        actor Vault owns VaultState {
            entry spend() emits next: Vault {
                require(policy.limit > 0);
                require(next.value == self.value);
                become next <- Vault(VaultState { policy: VaultPolicy { limit: policy.limit - 1 } });
            }
        }

        state RawVaultView { byte[32] policy; }
        state ObsState { cov_id target_id; actor_type<RawVaultView> target_type; }
        actor Observer owns ObsState {
            entry check()
            observes target by self.target_id {
                inputs { items: self.target_type[0..=2] }
            }
            emits next: Observer {
                require(target.inputs.items.length <= 2);
                if (target.inputs.items.length > 0) {
                    require(target.inputs.items[0].value > 0);
                }
                require(next.value == self.value);
                become next <- self;
            }
        }

        state EmptyState {}
        actor EmptyActor owns EmptyState {
            entry hold() emits next: EmptyActor {
                require(next.value == self.value);
                become next <- self;
            }
        }

        app PureVirtualValidUses {
            actor Vault;
            actor Observer;
            actor EmptyActor;
        }
    "#;
    crate::compile_inline("pure-virtual-valid-uses.ag", pure_virtual_expanded_and_raw_observer)
        .expect("expanding an all-virtual base, observing via a raw byte[32] view, and owning an ordinary empty state must compile");
}

#[test]
fn cov_id_arrays_preserve_dimensions_in_entry_bodies_and_planned_types() {
    let source = r#"
        state S {
            cov_id a;
            cov_id b;
        }
        actor Checker owns S {
            entry check() emits next: Checker {
                cov_id[2] ids = cov_id[2] { a, b };
                cov_id[] dyn_ids;
                dyn_ids = dyn_ids.append(a);
                require(ids.length == 2);
                require(dyn_ids.length == 1);
                require(next.value == self.value);
                become next <- self;
            }
        }
        app CovIdArray { actor Checker; }
    "#;
    crate::compile_inline("cov-id-arrays.ag", source).expect("cov_id[2] and cov_id[] must compile in entry bodies");

    let fixed = crate::compiler::codegen::sil::state_types::lower_planned_type(
        &crate::compiler::syntax::TypeRef {
            name: "cov_id".to_string(),
            actor_state: None,
            array: Some(crate::compiler::syntax::ArrayDim::Fixed(2)),
        },
        false,
    );
    assert_eq!(fixed.base, sil::TypeBase::Byte);
    assert_eq!(fixed.array_dims, vec![sil::ArrayDim::Fixed(32), sil::ArrayDim::Fixed(2)]);

    let dynamic = crate::compiler::codegen::sil::state_types::lower_planned_type(
        &crate::compiler::syntax::TypeRef {
            name: "cov_id".to_string(),
            actor_state: None,
            array: Some(crate::compiler::syntax::ArrayDim::Dynamic),
        },
        false,
    );
    assert_eq!(dynamic.base, sil::TypeBase::Byte);
    assert_eq!(dynamic.array_dims, vec![sil::ArrayDim::Fixed(32), sil::ArrayDim::Dynamic]);
}

#[test]
fn checked_range_index_keeps_bounds_check_for_negative_int_literals() {
    let range = RangeValueLocation { first_index: 0, count: "gen__items_count".to_string(), minimum: 2 };
    let lowered_neg = EntryInputStateAstLowerer::checked_range_index(sil::Expr::int(-1), &range);
    let lowered_ok = EntryInputStateAstLowerer::checked_range_index(sil::Expr::int(1), &range);
    assert!(matches!(lowered_neg.kind, sil::ExprKind::Call { ref name, .. } if name == &hidden_checked_range_index_name()));
    assert!(matches!(lowered_ok.kind, sil::ExprKind::Int(1)));
}

#[test]
fn unrelated_virtual_field_name_does_not_invalidate_other_observed_route_witness() {
    let source = r#"
        state PolicyCapsule {
            int version;
            virtual policy;
        }
        state DetailCapsule {
            int policy;
            virtual details;
        }
        state ObsState {
            cov_id first_id;
            actor_type<PolicyCapsule> first_type;
            cov_id second_id;
            actor_type<DetailCapsule> second_type;
        }
        actor Observer owns ObsState {
            entry step()
            observes first by self.first_id {
                inputs { src: self.first_type }
                outputs { dst: self.first_type }
            }
            observes second by self.second_id {
                inputs { src: self.second_type }
                outputs { dst: self.second_type }
            }
            emits next: Observer {
                PolicyCapsule next_first = { version: first.inputs.src.version + 1 };
                DetailCapsule next_second = { policy: second.inputs.src.policy + 1 };
                require(next_second.policy > 0);
                require first.outputs become { dst <- self.first_type(next_first) };
                require second.outputs become { dst <- self.second_type(next_second) };
                require(next.value == self.value);
                become next <- self;
            }
        }
        app DisjointVirtualNames { actor Observer; }
    "#;
    let artifact = crate::compile_inline("disjoint-virtual-names.ag", source)
        .expect("reading ordinary `policy` field on `next_second` must not disqualify its `details` virtual witness");
    let entry = artifact.actor("Observer").expect("Observer actor").entry("step").expect("step entry exists");
    let hidden_names: Vec<&str> = entry.hidden_params.iter().map(|p| p.name.as_str()).collect();
    assert!(
        hidden_names.iter().any(|name| name.contains("second_dst_next_details")),
        "expected virtual witness for second.dst.details, got: {hidden_names:?}"
    );
    assert!(
        hidden_names.iter().any(|name| name.contains("first_dst_next_policy")),
        "expected virtual witness for first.dst.policy, got: {hidden_names:?}"
    );
}
