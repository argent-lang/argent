use super::*;

const SOURCE: &str = include_str!("../../../tests/fixtures/runtime/context_open_ranges/app.ag");

fn outpoint(id: u8) -> TransactionOutpoint {
    TransactionOutpoint::new(TransactionId::from_bytes([id; 32]), 0)
}

fn item_states(amounts: &[i64]) -> Vec<BTreeMap<String, ArtifactValue>> {
    amounts.iter().map(|&amount| state! { amount: amount }).collect()
}

#[test]
fn open_observed_ranges_use_witnesses_or_a_guaranteed_input() {
    let artifact = inline_artifact("open-observed-ranges", SOURCE);
    let builder = TxBuilder::new(&artifact).unwrap();
    let remote_id = Hash::from_bytes([0xb1; 32]);
    let local_id = Hash::from_bytes([0xb2; 32]);
    let item_type = builder.actor_type_handle("Item", "ItemState").unwrap();
    assert_ne!(item_type, builder.actor_type_handle("Other", "ItemState").unwrap());
    assert_ne!(item_type, artifact.sil_abi.contract("Item").unwrap().compiled.template_hash);

    let has_template_bytes = |entry| {
        entry_artifact(&artifact, "Observer", entry).hidden_params.iter().any(|param| {
            matches!(param.subject, HiddenParamSubjectArtifact::ObservedActor { .. })
                && param.purpose == HiddenParamPurposeArtifact::TemplatePrefixBytes
        })
    };
    assert!(has_template_bytes("inspect"));
    assert!(!has_template_bytes("infer"));

    let seed = state! { marker: 1 };
    let seed_utxo = builder.covenant_utxo("Seed", seed.clone(), 2_000, 0, false, Some(remote_id)).unwrap();
    let make_context = |entry, inputs: usize, outputs: &[i64], expected: &[i64], selected: &[u8]| {
        let observer = state! { remote_id: remote_id, item_type: selected };
        let observer_utxo = builder.covenant_utxo("Observer", observer.clone(), 2_000, 0, false, Some(local_id)).unwrap();
        let seed_issues = outputs.len() > inputs;
        let seed_entry = if seed_issues { "issue" } else { "close" };
        let mut context = TxContext::new()
            .actor_input("Observer", observer, EntryCall::new(entry).args(args![item_states(expected)]), outpoint(1), observer_utxo, 0)
            .actor_input("Seed", seed.clone(), seed_entry, outpoint(2), seed_utxo.clone(), 0);
        for i in 0..inputs {
            let item = state! { amount: 11 + i as i64 };
            let utxo = builder.covenant_utxo("Item", item.clone(), 1_000, 0, false, Some(remote_id)).unwrap();
            let entry = if i < outputs.len() { "keep" } else { "close" };
            context = context.actor_input("Item", item, entry, outpoint(3 + i as u8), utxo, 0);
        }
        for (i, &amount) in outputs.iter().enumerate() {
            let authorizer = if seed_issues { 1 } else { 2 + i as u16 };
            context = context.actor_output("Item", state! { amount: amount }, CovenantBinding::new(authorizer, remote_id), 1_000);
        }
        context
    };

    for (inputs, outputs) in [(0, &[][..]), (0, &[17][..]), (1, &[][..]), (2, &[11, 12][..])] {
        builder.build(&make_context("inspect", inputs, outputs, outputs, &item_type)).expect("optional open ranges execute");
    }
    // With no members there is no actor to authenticate, or even to look up.
    let observer = state! { remote_id: remote_id, item_type: [0; 32] };
    let observer_utxo = builder.covenant_utxo("Observer", observer.clone(), 2_000, 0, false, Some(local_id)).unwrap();
    builder
        .build(&TxContext::new().actor_input("Observer", observer, "absent", outpoint(1), observer_utxo, 0))
        .expect("an entirely empty observation needs neither an app nor a matching template");
    builder.build(&make_context("infer", 2, &[11, 12], &[11, 12], &[0; 32])).expect("infer the template after the Seed singleton");

    let mismatch = make_context("inspect", 2, &[11, 12], &[11, 99], &item_type);
    let error = builder.build(&mismatch).expect_err("the last observed output must match its authored state");
    assert!(matches!(error, BuilderError::InputScript { input_index: 0, .. }), "{error}");

    let context = make_context("infer", 2, &[11], &[11], &[0; 32]);
    let mut tx = builder.build(&context).unwrap();
    let mut entries = context
        .inputs
        .iter()
        .map(|input| match input {
            ContextInput::Actor(input) | ContextInput::UnboundActor(input) => input.utxo.clone(),
            ContextInput::Ordinary(_) => unreachable!("test uses actor inputs only"),
        })
        .collect::<Vec<_>>();
    let state = state! { amount: 12 };
    let utxo = builder.covenant_utxo("Other", state.clone(), 1_000, 0, false, Some(remote_id)).unwrap();
    let replacement = builder.build(&TxContext::new().actor_input("Other", state, "close", outpoint(4), utxo.clone(), 0)).unwrap();
    tx.inputs[3].signature_script = replacement.inputs[0].signature_script.clone();
    entries[3] = utxo;
    // Run the observer directly: the first member is still the correct Item.
    assert!(execute_input_with_covenants(&tx, entries, 0).is_err());
}

#[test]
fn empty_open_spawn_range_does_not_remove_a_shared_witness() {
    let artifact = inline_artifact("open-spawn-ranges", SOURCE);
    let builder = TxBuilder::new(&artifact).unwrap();
    let id = Hash::from_bytes([0xb3; 32]);
    let item_type = builder.actor_type_handle("Item", "ItemState").unwrap();
    let state = state! { remote_id: id, item_type: item_type.clone() };
    let utxo = builder.covenant_utxo("Observer", state.clone(), 8_000, 0, false, Some(id)).unwrap();
    let context_for = |leading: &[i64], last_actor| {
        let mut context = TxContext::new().actor_input(
            "Observer",
            state.clone(),
            EntryCall::new("launch").args(args![item_type.clone(), item_states(leading), item_states(&[21, 22])]),
            outpoint(5),
            utxo.clone(),
            0,
        );
        for &amount in leading {
            context = context.actor_genesis_output(0, "spawn::first", "Item", state! { amount: amount }, 500);
        }
        context
            .actor_genesis_output(0, "spawn::first", "Seed", state! { marker: 1 }, 500)
            .actor_genesis_output(0, "spawn::second", "Item", state! { amount: 21 }, 500)
            .actor_genesis_output(0, "spawn::second", last_actor, state! { amount: 22 }, 500)
    };
    for leading in [&[][..], &[11, 12][..]] {
        builder.build(&context_for(leading, "Item")).expect("both spawn groups validate against one exported handle");
    }
    let error = builder.build(&context_for(&[], "Other")).expect_err("a later member cannot choose a different actor template");
    assert!(matches!(error, BuilderError::InvalidSpawnGroup(ref group, _) if group == "second"), "{error}");
}

#[test]
fn empty_open_observation_supplies_the_shared_spawn_witness() {
    let artifact = inline_artifact("open-observe-and-spawn-ranges", SOURCE);
    let entry = entry_artifact(&artifact, "Observer", "observe_and_launch");
    let template_witnesses = entry
        .hidden_params
        .iter()
        .filter(|param| {
            matches!(param.purpose, HiddenParamPurposeArtifact::TemplatePrefixBytes | HiddenParamPurposeArtifact::TemplateSuffixBytes)
        })
        .collect::<Vec<_>>();
    assert_eq!(template_witnesses.len(), 2, "observation and spawn share one witness pair");
    assert!(template_witnesses.iter().all(|param| {
        matches!(&param.subject, HiddenParamSubjectArtifact::ObservedActor { observe, handle, .. } if observe == "remote" && handle == "kept")
    }));

    let builder = TxBuilder::new(&artifact).unwrap();
    let state = state! {
        remote_id: Hash::from_bytes([0xb4; 32]),
        item_type: builder.actor_type_handle("Item", "ItemState").unwrap(),
    };
    let utxo = builder.covenant_utxo("Observer", state.clone(), 2_000, 0, false, Some(Hash::from_bytes([0xb5; 32]))).unwrap();
    let context = TxContext::new()
        .actor_input(
            "Observer",
            state,
            EntryCall::new("observe_and_launch").args(args![item_states(&[]), item_states(&[21])]),
            outpoint(6),
            utxo,
            0,
        )
        .actor_genesis_output(0, "spawn::batch", "Item", state! { amount: 21 }, 500);
    builder.build(&context).expect("an empty observation still supplies the exported template for the nonempty spawn");
}
