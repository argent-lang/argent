use std::fs;

use argent::artifact::dispatch::DispatchStatement;
use argent::builder::{BuilderError, EntryCall, TxBuilder, TxContext, args, state};
use kaspa_consensus_core::{Hash, tx::TransactionOutpoint};

const PROVIDER: &str = r#"
    state Empty {}
    interface Check { fn verify(int value) -> bool; }
    actor Verifier owns Empty implements Check {
        entry prove() emits none { serve Check::verify as |value| => value == 7; }
    }
"#;

fn point(byte: u8) -> TransactionOutpoint {
    TransactionOutpoint::new(Hash::from_bytes([byte; 32]), 0)
}

fn proof() -> EntryCall<'static> {
    EntryCall::new("prove").statement(DispatchStatement::new(vec![7.into()], true))
}

#[test]
fn fixed_binding_authenticates_the_explicit_unbound_input() {
    let source = format!(
        "{PROVIDER}
         actor Other owns Empty implements Check {{
             entry prove() emits none {{ serve Check::verify as |value| => value >= 7; }}
         }}
         actor Caller owns Empty {{
             entry call(int index, int again) emits none {{
                 p2sh_input service = bind_input(Verifier, index);
                 p2sh_input second = bind_input(Verifier, again);
                 require(Check::verify(service, 7));
                 require(Check::verify(second, 7));
             }}
             entry dynamic(p2sh expected, int index) emits none {{
                 p2sh_input service = bind_input(expected, index);
             }}
         }}"
    );
    let dir = tempfile::tempdir().unwrap();
    let artifact = argent::build_inline("static-bind.ag", source, dir.path()).unwrap();
    assert!(artifact.argent.actors["Caller"].entries["call"].hidden_params.is_empty());
    let sil = fs::read_to_string(dir.path().join("sil/Caller.sil")).unwrap();
    let (call, dynamic) = sil.split_once("\n    entry call(").unwrap().1.split_once("\n    entry dynamic(").unwrap();
    assert_eq!(call.matches("byte[37] gen__verifier_fixed_spk = gen__verifier_fixed_spk_const;").count(), 1, "{sil}");
    assert!(!dynamic.contains("_fixed_spk") && dynamic.contains("new ScriptPubKeyP2SH("), "{dynamic}");
    let builder = TxBuilder::new(&artifact).unwrap();
    let utxo = |actor| builder.covenant_utxo(actor, Default::default(), 1_000, 0, false, None).unwrap();
    let build = |index, again, verifier_first| {
        let caller = |tx: TxContext<'static>| {
            tx.unbound_actor_input(
                "Caller",
                Default::default(),
                EntryCall::new("call").args(args![index, again]),
                point(1),
                utxo("Caller"),
                0,
            )
        };
        let verifier =
            |tx: TxContext<'static>| tx.unbound_actor_input("Verifier", Default::default(), proof(), point(2), utxo("Verifier"), 0);
        let context = if verifier_first { caller(verifier(TxContext::new())) } else { verifier(caller(TxContext::new())) };
        builder.build(&context.unbound_actor_input("Other", Default::default(), proof(), point(3), utxo("Other"), 0))
    };
    build(1, 1, false).unwrap();
    build(0, 0, true).unwrap();
    for (index, again) in [(-1, 1), (0, 1), (2, 1), (3, 1), (1, 2)] {
        let result = build(index, again, false);
        assert!(matches!(result, Err(BuilderError::InputScript { input_index: 0, .. })), "{result:?}");
    }
}

#[test]
fn consumes_dispatch_reads_its_authenticated_slot() {
    let source = format!(
        "{PROVIDER}
         actor Caller owns Empty {{
             entry single() consumes service: Verifier emits none {{
                 require(Check::verify(service, 7));
             }}
             entry ranged(int index) consumes services: Verifier[1..=2] emits none {{
                 require(Check::verify(services[index], 7));
             }}
         }}"
    );
    let artifact = argent::compile_inline("static-consumes.ag", source).unwrap();
    let builder = TxBuilder::new(&artifact).unwrap();
    let caller = &artifact.argent.actors["Caller"];
    assert!(caller.entries.values().all(|entry| entry.hidden_params.is_empty()));
    let utxo = |actor| builder.covenant_utxo(actor, Default::default(), 1_000, 0, false, Some(Hash::from_bytes([1; 32]))).unwrap();
    let context = |entry| {
        TxContext::new().actor_input("Caller", Default::default(), entry, point(1), utxo("Caller"), 0).actor_input(
            "Verifier",
            Default::default(),
            proof(),
            point(2),
            utxo("Verifier"),
            0,
        )
    };
    builder.build(&context(EntryCall::new("single"))).unwrap();
    let build = |index| {
        let other_statement = DispatchStatement::new(vec![8.into()], false);
        builder.build(&context(EntryCall::new("ranged").args(args![index])).actor_input(
            "Verifier",
            Default::default(),
            EntryCall::new("prove").statement(other_statement),
            point(3),
            utxo("Verifier"),
            0,
        ))
    };
    build(0).unwrap();
    for index in [-1, 1, 2] {
        let result = build(index);
        assert!(matches!(result, Err(BuilderError::InputScript { input_index: 0, .. })), "{result:?}");
    }
}

#[test]
fn static_targets_require_the_declared_interface() {
    for entry in [
        "entry call(int index) emits none { p2sh_input service = bind_input(Verifier, index);",
        "entry call() consumes service: Verifier emits none {",
    ] {
        let error = argent::compile_inline(
            "static-interface.ag",
            format!(
                "{PROVIDER} interface Other {{ fn verify(int value) -> bool; }}
                     actor Caller owns Empty {{ {entry} require(Other::verify(service, 7)); }} }}"
            ),
        )
        .unwrap_err();
        assert!(error.message.contains("Verifier") && error.message.contains("Other::verify"), "{error}");
        assert!(error.location.is_some(), "{error}");
    }
}

#[test]
fn delegate_dispatch_uses_the_authenticated_stateful_leader() {
    let artifact = argent::compile_inline(
        "static-delegate.ag",
        r#"
        interface Check { fn verify(int value) -> bool; }
        state LeaderState { int expected; }
        state Empty {}
        actor Leader owns LeaderState implements Check {
            entry prove() consumes peer: Peer emits none {
                serve Check::verify as |value| => value == expected;
            }
        }
        actor Peer owns Empty {
            delegate check() consumes leader: Leader {
                require(Check::verify(leader, 7));
            }
        }
        "#,
    )
    .unwrap();
    let builder = TxBuilder::new(&artifact).unwrap();
    let leader_state = state! { expected: 7 };
    let covenant_id = Some(Hash::from_bytes([1; 32]));
    let leader = builder.covenant_utxo("Leader", leader_state.clone(), 1_000, 0, false, covenant_id).unwrap();
    let peer = builder.covenant_utxo("Peer", Default::default(), 1_000, 0, false, covenant_id).unwrap();
    let context = TxContext::new().actor_input("Leader", leader_state, proof(), point(1), leader, 0).actor_input(
        "Peer",
        Default::default(),
        "check",
        point(2),
        peer,
        0,
    );
    builder.build(&context).unwrap();
}

#[test]
fn static_dispatch_rejects_bare_actor_names() {
    let error = argent::compile_inline(
        "static-name.ag",
        format!("{PROVIDER} actor Caller owns Empty {{ entry call() emits none {{ require(Check::verify(Verifier, 7)); }} }}"),
    )
    .unwrap_err();
    assert!(error.message.contains("bind_input"), "{error}");
}

#[test]
fn static_binding_requires_a_complete_script() {
    for actor in [
        "state Stored { int n; }
         actor Verifier owns Stored {
             entry prove() emits none { require(n > 0); }
         }",
        "actor Verifier owns Empty { entry send() emits peer: Routed { become peer <- Routed(); } }
         actor Routed owns Empty { entry send() emits peer: Verifier { become peer <- Verifier(); } }",
    ] {
        let error = argent::compile_inline(
            "static-layout.ag",
            format!(
                "state Empty {{}} {actor}
                     actor Caller owns Empty {{ entry call(int index) emits none {{
                         p2sh_input service = bind_input(Verifier, index);
                     }} }}"
            ),
        )
        .unwrap_err();
        assert!(error.message.contains("Verifier") && error.message.contains("fixed"), "{error}");
    }
}

#[test]
fn fixed_actor_script_dependencies_are_ordered_and_acyclic() {
    let middle = "actor Middle owns Empty implements Check {
        entry prove(int index) emits none {
            p2sh_input service = bind_input(Verifier, index);
            serve Check::verify as |value| => Check::verify(service, value);
        }
    }";
    let caller = "actor Caller owns Empty {
        entry call(int index) emits none {
            p2sh_input service = bind_input(Middle, index);
            require(Check::verify(service, 7));
        }
    }";
    argent::compile_inline("static-chain.ag", format!("{caller} {middle} {PROVIDER}")).unwrap();
    let cyclic_provider = PROVIDER
        .replace("entry prove() emits none {", "entry prove(int index) emits none { p2sh_input service = bind_input(Middle, index);");
    let error = argent::compile_inline("static-cycle.ag", format!("{cyclic_provider} {middle} {caller}")).unwrap_err();
    assert!(error.message.contains("cycle") && error.message.contains("Verifier") && error.message.contains("Middle"), "{error}");
}

#[test]
fn static_binding_can_select_an_imported_unbound_actor() {
    let dir = tempfile::tempdir().unwrap();
    fs::write(dir.path().join("service.ag"), format!("{PROVIDER} app Service {{ actor Verifier; }}")).unwrap();
    let input = dir.path().join("caller.ag");
    let caller = r#"
        import "./service.ag" as service;
        state Empty {}
        // This local actor and Service::Verifier would collide if both names were flattened.
        actor Service__Verifier { entry close() emits none { require(self.value > 0); } }
        actor Caller owns Empty {
            entry call(int index) emits none {
                p2sh_input verifier = bind_input(service::Service::Verifier, index);
                require(service::Check::verify(verifier, 7));
            }
            entry local(int index) emits none {
                p2sh_input verifier = bind_input(Service__Verifier, index);
            }
        }
        app Client { actor Caller; actor Service__Verifier; }
    "#;
    fs::write(&input, caller).unwrap();
    let out = dir.path().join("out");
    let compiled = argent::build_file_bundle(&input, &out).unwrap();
    let sil = fs::read_to_string(out.join("sil/Caller.sil")).unwrap();
    assert_eq!(sil.matches("_fixed_spk_const;").count(), 2, "{sil}");
    let bundle = compiled.runtime_bundle().unwrap();
    let builder = TxBuilder::from_bundle(&bundle).unwrap();
    let utxo = |actor| builder.covenant_utxo(actor, Default::default(), 1_000, 0, false, None).unwrap();
    let verifier = utxo("Service::Verifier");
    let receipt = &compiled.app("Service").unwrap().argent.template_plan.templates["template/verifier"];
    assert_eq!(receipt.fixed_p2sh.unwrap(), verifier.script_public_key.script()[2..34]);
    let context = TxContext::new()
        .unbound_actor_input("Caller", Default::default(), EntryCall::new("call").args(args![1]), point(1), utxo("Caller"), 0)
        .unbound_actor_input("Service::Verifier", Default::default(), proof(), point(2), verifier, 0);
    builder.build(&context).unwrap();

    let missing = PROVIDER.replace("serve Check::verify as |value| => value == 7;", "");
    fs::write(dir.path().join("service.ag"), format!("{missing} app Service {{ actor Verifier; }}")).unwrap();
    let Err(error) = argent::build_file_bundle(&input, dir.path().join("missing")) else {
        panic!("an imported implementation must actually serve the method");
    };
    assert!(error.message.contains("serve") && error.message.contains("verify"), "{error}");
}

#[test]
fn fixed_provider_with_a_continuation_still_serves_from_slot_zero() {
    let artifact = argent::compile_inline(
        "serve-with-output.ag",
        r#"
        interface Check { fn verify(int value) -> bool; }
        actor Provider implements Check {
            entry prove() emits next: Provider {
                serve Check::verify as |value| => value == 7;
                require(next.value == self.value);
                become next <- self;
            }
            entry done() emits none { require(self.value > 0); }
        }
    "#,
    )
    .unwrap();
    let builder = TxBuilder::new(&artifact).unwrap();
    let id = Hash::from_bytes([5; 32]);
    let utxo = builder.covenant_utxo("Provider", state! {}, 1_000, 0, false, Some(id)).unwrap();
    let spend = |first, second, index| {
        builder.build(
            &TxContext::new()
                .actor_input("Provider", state! {}, first, point(1), utxo.clone(), 0)
                .actor_input("Provider", state! {}, second, point(2), utxo.clone(), 0)
                .actor_output("Provider", state! {}, kaspa_consensus_core::tx::CovenantBinding::new(index, id), 1_000),
        )
    };
    spend(proof(), EntryCall::new("done"), 0).unwrap();
    assert!(matches!(
        spend(EntryCall::new("done"), proof(), 1),
        Err(BuilderError::InputScript { input_index: 1, source: kaspa_txscript_errors::TxScriptError::VerifyError })
    ));
}
