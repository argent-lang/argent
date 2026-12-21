use argent::builder::{BuilderError, EntryCall, TxBuilder, TxContext, args, state};
use kaspa_consensus_core::{
    Hash,
    tx::{CovenantBinding, ScriptPublicKey, TransactionOutpoint},
};
use kaspa_txscript::opcodes::codes::OpTrue;
use kaspa_txscript_errors::TxScriptError;

fn input_context<'a>(builder: &TxBuilder<'_>, actor: &'a str, call: impl Into<EntryCall<'a>>) -> (TxContext<'a>, CovenantBinding) {
    let id = Hash::from_bytes([1; 32]);
    let utxo = builder.covenant_utxo(actor, state! {}, 1_000, 0, false, Some(id)).unwrap();
    let point = TransactionOutpoint::new(Hash::from_bytes([2; 32]), 0);
    (TxContext::new().actor_input(actor, state! {}, call, point, utxo, 0), CovenantBinding::new(0, id))
}

#[test]
fn fixed_range_counts_and_authenticates_authorized_outputs_without_witnesses() {
    let artifact = argent::compile_inline(
        "fixed-range.ag",
        r#"
        actor Batch {
            entry issue() emits vs: V[1..=3] {
                unrestricted(vs[0].value);
                become vs <- V[]();
            }
        }
        actor V { entry finish() emits none { require(self.value > 0); } }
        actor Other { entry finish() emits none { require(self.value > 1); } }
        "#,
    )
    .unwrap();
    let contract = artifact.sil_abi.contract("Batch").unwrap();
    assert!(contract.runtime_state.fields.is_empty());
    assert!(contract.entries["issue"].params.is_empty());
    assert!(artifact.actor("Batch").unwrap().entries["issue"].hidden_params.is_empty());

    let builder = TxBuilder::new(&artifact).unwrap();
    let unrelated = ScriptPublicKey::new(0, vec![OpTrue].into());
    let with_outputs = |count| {
        let (context, binding) = input_context(&builder, "Batch", "issue");
        let context = (0..count)
            .fold(context.output(unrelated.clone(), None, 100), |context, _| context.actor_output("V", state! {}, binding, 100));
        (context, binding)
    };
    for count in 1..=3 {
        let (context, _) = with_outputs(count);
        builder.build(&context).unwrap_or_else(|error| panic!("{count} authorized outputs: {error}"));
    }
    for count in [0, 4] {
        let (context, _) = with_outputs(count);
        let error = builder.build(&context).unwrap_err();
        assert!(matches!(error, BuilderError::InputScript { input_index: 0, source: TxScriptError::VerifyError }), "{count}: {error}");
    }

    let spk = builder.script_public_key_for_actor("V", state! {}).unwrap();
    for (case, wrong_spk) in [
        ("other actor", builder.script_public_key_for_actor("Other", state! {}).unwrap()),
        ("wrong version", ScriptPublicKey::new(1, spk.script().to_vec().into())),
        ("non-P2SH script", unrelated.clone()),
    ] {
        let (context, binding) = with_outputs(2);
        let error = builder.build(&context.output(wrong_spk, Some(binding), 100)).unwrap_err();
        assert!(matches!(error, BuilderError::InputScript { input_index: 0, source: TxScriptError::VerifyError }), "{case}: {error}");
    }
}

#[test]
fn optional_fixed_self_range_can_check_length_explicitly() {
    let artifact = argent::compile_inline(
        "optional-self-range.ag",
        r#"
        actor V {
            entry repeat(int count) emits vs: V[0..=3] {
                require(vs.length == count);
                unrestricted(vs[0].value);
                become vs <- V[]();
            }
        }
        "#,
    )
    .unwrap();
    let contract = artifact.sil_abi.contract("V").unwrap();
    assert!(contract.runtime_state.fields.is_empty());
    assert_eq!(contract.entries["repeat"].params.iter().map(|param| param.name.as_str()).collect::<Vec<_>>(), ["count"]);
    assert!(artifact.actor("V").unwrap().entries["repeat"].hidden_params.is_empty());

    let builder = TxBuilder::new(&artifact).unwrap();
    let build = |count: i64, outputs| {
        let (context, binding) = input_context(&builder, "V", EntryCall::new("repeat").args(args![count]));
        let context = (0..outputs).fold(context, |context, _| context.actor_output("V", state! {}, binding, 100));
        builder.build(&context)
    };
    build(0, 0).unwrap();
    build(3, 3).unwrap();
    let error = build(2, 3).unwrap_err();
    assert!(matches!(error, BuilderError::InputScript { input_index: 0, source: TxScriptError::VerifyError }), "{error}");
}

#[test]
fn stateless_range_materializes_generated_route_fields_for_each_output() {
    let artifact = argent::compile_inline(
        "routed-range.ag",
        r#"
        state Payload { int amount; }
        actor Leaf owns Payload {
            entry finish() emits none { require(amount == 7); }
        }
        actor V {
            entry forward() emits leaf: Leaf {
                require(leaf.value == self.value);
                become leaf <- Leaf(Payload { amount: 7 });
            }
        }
        actor Batch {
            entry issue() emits vs: V[1..=3] {
                unrestricted(vs[0].value);
                become vs <- V[]();
            }
        }
        "#,
    )
    .unwrap();
    let builder = TxBuilder::new(&artifact).unwrap();
    let physical = builder.materialize_actor_state("V", state! {}).unwrap();
    assert!(!physical.is_empty());
    assert!(physical.keys().all(|field| field.starts_with("gen__")));
    let build = |second, state| {
        let (context, binding) = input_context(&builder, "Batch", "issue");
        builder.build(&context.actor_output("V", state! {}, binding, 100).actor_output(second, state, binding, 100))
    };
    build("V", state! {}).unwrap();
    let error = build("Leaf", state! { amount: 7 }).unwrap_err();
    assert!(matches!(error, BuilderError::InputScript { input_index: 0, .. }), "{error}");
}

#[test]
fn stateless_range_constructor_respects_output_shape_and_authored_state() {
    for (outputs, value, constructor, diagnostic) in [
        ("V[1..=3]", "vs[0].value", "V()", "range output `vs` must use bulk become syntax `vs <- Actor[](states)` or `Actor[]()`"),
        ("V", "vs.value", "V[]()", "singleton output `vs` must use scalar become syntax `vs <- Actor(state)` or `Actor()`"),
    ] {
        let error = argent::compile_inline(
            "stateless-range-shape.ag",
            format!(
                "actor V {{ entry finish() emits none {{}} }}
                 actor Batch {{ entry issue() emits vs: {outputs} {{
                    unrestricted({value});
                    become vs <- {constructor};
                 }} }}"
            ),
        )
        .unwrap_err();
        assert!(error.message.contains(diagnostic), "{error}");
    }

    let source = r#"
        state Payload { int amount; }
        actor V owns Payload { entry finish() emits none { require(amount > 0); } }
        actor Batch {
            entry issue(Payload[] states) emits vs: V[1..=3] {
                unrestricted(vs[0].value);
                become vs <- V[](states);
            }
        }
    "#;
    argent::compile_inline("stateful-range.ag", source).unwrap();
    for argument in ["", "Payload { amount: 7 }"] {
        let error =
            argent::compile_inline("stateful-range.ag", source.replace("V[](states)", &format!("V[]({argument})"))).unwrap_err();
        assert!(error.message.contains("authored") && error.message.contains("Payload"), "{error}");
    }
}
