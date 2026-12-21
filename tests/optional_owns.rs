use argent::artifact::RouteSuccessorArtifact;
use argent::builder::{TxBuilder, TxContext, state};
use kaspa_consensus_core::{
    Hash,
    tx::{CovenantBinding, TransactionOutpoint},
};

#[test]
fn empty_actor_layout_builds_without_user_state() {
    let artifact = argent::compile_inline(
        "optional-owns.ag",
        r#"
        actor Verifier {
            entry keep() emits next: Verifier {
                require(next.value == self.value);
                become next <- Verifier();
            }
        }
        app Verify { actor Verifier; }
        "#,
    )
    .unwrap();
    let artifact: argent::artifact::Artifact = serde_json::from_slice(&serde_json::to_vec(&artifact).unwrap()).unwrap();
    artifact.check_consistency().unwrap();
    assert!(artifact.sil_abi.contract("Verifier").unwrap().runtime_state.fields.is_empty());
    let builder = TxBuilder::new(&artifact).unwrap();
    assert!(builder.materialize_actor_state("Verifier", Default::default()).unwrap().is_empty());
    let id = Hash::from_bytes([1; 32]);
    let utxo = builder.covenant_utxo("Verifier", Default::default(), 1000, 0, false, Some(id)).unwrap();
    let tx = TxContext::new()
        .actor_input("Verifier", Default::default(), "keep", TransactionOutpoint::new(Hash::from_bytes([2; 32]), 0), utxo, 0)
        .actor_output("Verifier", state! {}, CovenantBinding::new(0, id), 1000);
    builder.build(&tx).unwrap();
}

#[test]
fn empty_constructor_materializes_generated_route_fields_from_an_imported_actor() {
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(
        dir.path().join("actors.ag"),
        r#"
        state Payload { int amount; }
        actor Leaf owns Payload {
            entry close() emits none { require(amount == 7); }
        }
        actor Routed {
            entry send() emits next: Leaf {
                require(next.value == self.value);
                become next <- Leaf(Payload { amount: 7 });
            }
        }
        "#,
    )
    .unwrap();
    let root = dir.path().join("root.ag");
    std::fs::write(
        &root,
        r#"
        import "actors.ag" as lib;
        actor Controller {
            entry issue() emits routed: lib::Routed {
                require(routed.value == self.value);
                become routed <- lib::Routed();
            }
        }
        app RoutedApp { actor Controller; actor lib::Routed; actor lib::Leaf; }
        "#,
    )
    .unwrap();
    let artifact = argent::build_file(&root, dir.path().join("build")).unwrap();
    let routed = artifact.actor("Routed").unwrap();
    assert!(artifact.argent.states[&routed.state].fields.is_empty());
    let route = &artifact.actor("Controller").unwrap().entries["issue"].routes[0];
    assert!(matches!(&route.successor, RouteSuccessorArtifact::Constructed { state_expr, .. } if state_expr.is_empty()));

    let builder = TxBuilder::new(&artifact).unwrap();
    let physical = builder.materialize_actor_state("Routed", Default::default()).unwrap();
    assert!(!physical.is_empty());
    assert!(physical.keys().all(|field| field.starts_with("gen__")));
    assert!(builder.materialize_actor_state("Routed", physical).is_err());
    let id = Hash::from_bytes([1; 32]);
    let utxo = builder.covenant_utxo("Controller", Default::default(), 1000, 0, false, Some(id)).unwrap();
    let tx = TxContext::new()
        .actor_input("Controller", Default::default(), "issue", TransactionOutpoint::new(Hash::from_bytes([2; 32]), 0), utxo, 0)
        .actor_output("Routed", state! {}, CovenantBinding::new(0, id), 1000);
    builder.build(&tx).unwrap();
}

#[test]
fn omitted_owns_has_no_authored_state_operations() {
    for (expression, message) in [
        ("state(self)", "`state(self)` requires the actor to declare authored state"),
        ("self.missing", "`self.missing` requires the actor to declare authored state"),
    ] {
        let error = argent::compile_inline(
            "optional-owns.ag",
            format!("actor Verifier {{ entry check() emits none {{ require({expression} == 1); }} }}"),
        )
        .unwrap_err();
        assert!(error.message.contains(message), "{error}");
        assert!(error.location.is_some());
    }

    let error = argent::compile_inline(
        "optional-owns.ag",
        "actor Verifier { fn get() -> int { return self.missing; } entry check() emits none {} }",
    )
    .unwrap_err();
    assert!(error.message.contains("`self.missing` requires the actor to declare authored state"), "{error}");

    for (expression, message) in [("state(peer)", "has no authored state"), ("peer.missing", "has no authored field")] {
        let error = argent::compile_inline(
            "optional-owns.ag",
            format!(
                "actor Verifier {{ entry check() emits none {{ require(self.value > 0); }} }}
                 actor Caller {{ entry check() consumes {{ peer: Verifier }} emits none {{ require({expression} == 1); }} }}"
            ),
        )
        .unwrap_err();
        assert!(error.message.contains(message), "{error}");
    }
}

#[test]
fn empty_constructor_can_validate_a_spawn_output_with_generated_fields() {
    let source = r#"
        state Payload { int amount; }
        actor Leaf owns Payload {
            entry close() emits none { require(amount == 7); }
        }
        actor Verifier {
            entry check() emits none { require(self.value > 0); }
            // ROUTE
        }
        actor Factory {
            entry create() spawns new_guard by guard_id { outputs { guard: Verifier } } emits none {
                unrestricted(new_guard.outputs.guard.value);
                require new_guard.outputs become { guard <- Verifier() };
            }
        }
        "#;
    let error = argent::compile_inline("optional-owns-spawn.ag", source).unwrap_err();
    assert!(error.message.contains("spawn output `guard` targets an actor with an empty physical layout"), "{error}");
    let artifact = argent::compile_inline(
        "optional-owns-spawn.ag",
        source.replace(
            "// ROUTE",
            "entry send() emits next: Leaf {
                require(next.value == self.value);
                become next <- Leaf(Payload { amount: 7 });
            }",
        ),
    )
    .unwrap();
    assert!(!artifact.sil_abi.contract("Verifier").unwrap().runtime_state.fields.is_empty());
}

#[test]
fn constructor_arguments_follow_authored_ownership() {
    let source = |owns: &str, argument: &str| {
        format!(
            "state Empty {{}} actor Verifier {owns} {{
                entry keep() emits next: Verifier {{
                    require(next.value == self.value);
                    become next <- Verifier({argument});
                }}
            }}"
        )
    };
    let explicit = argent::compile_inline(
        "explicit-empty.ag",
        "state Empty {} actor Verifier owns Empty {
            entry keep() emits next: Verifier {
                require(next.value == self.value);
                become next <- Verifier(Empty {});
            }
        }",
    )
    .unwrap();
    assert_eq!(explicit.actor("Verifier").unwrap().state, "Empty");
    for (owns, argument, message) in
        [("owns Empty", "", "requires an authored `Empty` state argument"), ("", "Empty {}", "call the actor with no arguments")]
    {
        let error = argent::compile_inline("constructor.ag", source(owns, argument)).unwrap_err();
        assert!(error.message.contains(message), "{error}");
    }

    let error = argent::compile_inline(
        "reserved-state.ag",
        "actor Verifier { entry check() emits none {} } actor Spoof owns Gen__NoState__Verifier {}",
    )
    .unwrap_err();
    assert!(error.message.contains("reserved generated namespace"), "{error}");
}

#[test]
fn fixed_script_elision_propagates_to_upstream_actors() {
    let artifact = argent::compile_inline(
        "chain.ag",
        r#"
        actor First {
            entry start() emits next: Middle {
                require(next.value == self.value);
                become next <- Middle();
            }
        }
        actor Middle {
            entry advance() emits next: Last {
                require(next.value == self.value);
                become next <- Last();
            }
        }
        actor Last { entry end() emits none { require(self.value > 0); } }
        actor Observer {
            entry verify(int index) emits none {
                p2sh_input middle = bind_input(Middle, index);
            }
        }
        "#,
    )
    .unwrap();
    for (actor, entry) in [("First", "start"), ("Middle", "advance"), ("Observer", "verify")] {
        assert!(artifact.sil_abi.contract(actor).unwrap().runtime_state.fields.is_empty(), "{actor}");
        assert!(artifact.argent.actors[actor].entries[entry].hidden_params.is_empty(), "{actor}");
    }
}

#[test]
fn fixed_self_consumes_checks_the_exact_active_script() {
    let artifact = argent::compile_inline(
        "self-consumes.ag",
        r#"
        actor V {
            entry together() consumes p: V emits none { require(p.value > 0); }
            entry finish() emits none { require(self.value > 0); }
        }
        "#,
    )
    .unwrap();
    let builder = TxBuilder::new(&artifact).unwrap();
    let id = Hash::from_bytes([9; 32]);
    let utxo = builder.covenant_utxo("V", state! {}, 1000, 0, false, Some(id)).unwrap();
    let point = |i| TransactionOutpoint::new(Hash::from_bytes([8; 32]), i);
    let tx = builder
        .build(&TxContext::new().actor_input("V", state! {}, "together", point(0), utxo.clone(), 0).actor_input(
            "V",
            state! {},
            "finish",
            point(1),
            utxo.clone(),
            0,
        ))
        .unwrap();
    let mut other = utxo.clone();
    other.script_public_key = kaspa_consensus_core::tx::ScriptPublicKey::new(0, vec![kaspa_txscript::opcodes::codes::OpTrue].into());
    assert_eq!(
        argent::builder::execute_input_with_covenants(&tx, vec![utxo, other], 0),
        Err(kaspa_txscript_errors::TxScriptError::VerifyError)
    );
}
