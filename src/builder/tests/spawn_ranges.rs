use super::*;

const SOURCE: &str = include_str!("../../../tests/fixtures/emit/spawn_ranges/app.ag");

fn launcher_utxo(builder: &TxBuilder<'_>) -> (TransactionOutpoint, UtxoEntry) {
    let outpoint = TransactionOutpoint::new(TransactionId::from_bytes([0xa1; 32]), 7);
    let utxo = builder
        .covenant_utxo(
            "Launcher",
            state! { latest_batch: Hash::from_bytes([0; 32]) },
            10_000,
            0,
            false,
            Some(Hash::from_bytes([0xa2; 32])),
        )
        .unwrap();
    (outpoint, utxo)
}

#[test]
fn context_spawns_interleaved_ranges_with_singletons() {
    let artifact = inline_artifact("mixed-spawn-ranges", SOURCE);
    let builder = TxBuilder::new(&artifact).unwrap();
    let (outpoint, utxo) = launcher_utxo(&builder);
    let context_for = |leading: &[i64], mixed: &[i64], output_delta: i64| {
        let states = |values: &[i64]| values.iter().map(|&amount| state! { amount: amount }).collect::<Vec<_>>();
        let mut context = TxContext::new().actor_input(
            "Launcher",
            state! { latest_batch: Hash::from_bytes([0; 32]) },
            EntryCall::new("launch").args(args![states(leading), states(mixed)]),
            outpoint,
            utxo.clone(),
            0,
        );
        let mut indices = [Vec::<u32>::new(), Vec::new()];
        {
            let mut add = |ctx: TxContext<'static>, group: usize, actor, state, value| {
                indices[group].push(u32::try_from(ctx.outputs.len()).unwrap());
                ctx.actor_genesis_output(0, ["spawn::leading", "spawn::mixed"][group], actor, state, value)
            };
            context = if let Some(&amount) = leading.first() {
                add(context, 0, "Item", state! { amount: amount }, 700)
            } else {
                add(context, 0, "Marker", state! { tag: 11 }, 700)
            };
            context = add(context, 1, "Marker", state! { tag: 21 }, 500).output(ScriptPublicKey::new(0, vec![OpTrue].into()), None, 5);
            for i in 0..leading.len().max(mixed.len()) {
                if let Some(&amount) = leading.get(i + 1) {
                    context = add(context, 0, "Item", state! { amount: amount }, 700);
                }
                if let Some(&amount) = mixed.get(i) {
                    let amount = if i + 1 == mixed.len() { amount + output_delta } else { amount };
                    context = add(context, 1, "Item", state! { amount: amount }, 1_000 + i as u64);
                }
            }
            if !leading.is_empty() {
                context = add(context, 0, "Marker", state! { tag: 11 }, 700);
            }
            context = add(context, 1, "Marker", state! { tag: 22 }, 600);
        }
        context = context.actor_output(
            "Launcher",
            state_with(|ctx| state! { latest_batch: ctx.genesis_covenant_id(0, "spawn::leading").unwrap() }),
            CovenantBinding::new(0, utxo.covenant_id.unwrap()),
            utxo.amount,
        );
        (context, indices)
    };

    for (leading, mixed) in [(&[][..], &[][..]), (&[][..], &[31, 32][..]), (&[11, 12][..], &[31, 32, 33][..])] {
        let (context, indices) = context_for(leading, mixed, 0);
        let tx = builder.build(&context).expect("mixed ranged genesis groups execute");
        for group in indices {
            let id = covenant_id(outpoint, group.iter().map(|&index| (index, &tx.outputs[index as usize])));
            assert!(group.iter().all(|&index| tx.outputs[index as usize].covenant == Some(CovenantBinding::new(0, id))));
        }
    }

    let (context, _) = context_for(&[11], &[31, 32], 1);
    let error = builder.build(&context).expect_err("a wrong final range state is rejected by the launcher script");
    assert!(matches!(error, BuilderError::InputScript { input_index: 0, .. }), "{error}");

    let (context, _) = context_for(&[], &[31, 32, 33, 34], 0);
    let error = builder.build(&context).expect_err("a named genesis group cannot exceed the declared maximum");
    assert!(matches!(error, BuilderError::InvalidSpawnGroup(ref group, _) if group == "mixed"), "{error}");
}

#[test]
fn context_spawns_range_only_and_vm_checks_complete_indices() {
    let artifact = inline_artifact("spawn-range-only", SOURCE);
    let builder = TxBuilder::new(&artifact).unwrap();
    let (outpoint, utxo) = launcher_utxo(&builder);
    let item = state! { amount: 42 };
    let mut tx = builder
        .build(
            &TxContext::new()
                .actor_input(
                    "Launcher",
                    state! { latest_batch: Hash::from_bytes([0; 32]) },
                    EntryCall::new("launch_only").args(args![vec![item.clone(), item.clone()]]),
                    outpoint,
                    utxo.clone(),
                    0,
                )
                .actor_genesis_output(0, "spawn::batch", "Item", item.clone(), 500)
                .output(ScriptPublicKey::new(0, vec![OpTrue].into()), None, 5)
                .actor_genesis_output(0, "spawn::batch", "Item", item.clone(), 500),
        )
        .expect("a range-only genesis group executes");

    let launcher = artifact.sil_abi.contract("Launcher").unwrap();
    let entry = launcher.entry("launch_only").unwrap();
    let template = sil_template(artifact.sil_abi.contract("Item").unwrap());
    let redeem = p2sh_redeem_script(&tx.inputs[0].signature_script);
    let signature_for = |indices: &[i64]| {
        // Match the authored array to the witnessed length to exercise the genesis proof,
        // rather than the route's separate state-array length check.
        let mut args = vec![ArtifactValue::Array(vec![ArtifactValue::Object(item.clone()); indices.len()])];
        for param in &entry_artifact(&artifact, "Launcher", "launch_only").hidden_params {
            args.push(match param.purpose {
                HiddenParamPurposeArtifact::TemplatePrefixBytes => ArtifactValue::Bytes(template.prefix.clone()),
                HiddenParamPurposeArtifact::TemplateSuffixBytes => ArtifactValue::Bytes(template.suffix.clone()),
                HiddenParamPurposeArtifact::SpawnOutputIndices => {
                    ArtifactValue::Array(indices.iter().copied().map(ArtifactValue::Int).collect())
                }
                other => panic!("unexpected spawn witness {other:?}"),
            });
        }
        let args = encode_entry_sig_script(&artifact.sil_abi, "Launcher", launcher, "launch_only", entry, &args).unwrap();
        pay_to_script_hash_signature_script_with_flags(redeem.clone(), args, covenant_engine_flags()).unwrap()
    };
    tx.inputs[0].signature_script = signature_for(&[0, 2]);
    execute_input_with_covenants(&tx, vec![utxo.clone()], 0).expect("the generated script accepts complete ordered indices");
    for indices in [&[][..], &[0][..], &[0, 0][..], &[2, 0][..], &[0, 1][..]] {
        tx.inputs[0].signature_script = signature_for(indices);
        assert!(execute_input_with_covenants(&tx, vec![utxo.clone()], 0).is_err(), "accepted invalid indices {indices:?}");
    }
}
