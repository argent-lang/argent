use super::*;
use crate::artifact::{ARTIFACT_SCHEMA_VERSION, StructureVerificationError};
use kaspa_txscript_errors::TxScriptError;

const V1_SOURCE: &str = include_str!("../../../examples/open_lineage/vault_v1.ag");
const V2_SOURCE: &str = include_str!("../../../examples/open_lineage/vault_v2.ag");
const VAULT_VALUE: u64 = 100_000;

fn upgrade_signature(owner: &Keypair, outpoint: TransactionOutpoint, destination: &ScriptPublicKey) -> Vec<u8> {
    let mut digest = blake3::Hasher::new();
    digest.update(b"ArgentVault/upgrade/v1");
    digest.update(outpoint.transaction_id.as_bytes().as_ref());
    // A u32 outpoint index fits in Sil's positive signed-magnitude byte[8].
    digest.update(&u64::from(outpoint.index).to_le_bytes());
    digest.update(&destination.version.to_be_bytes());
    digest.update(destination.script());
    let message = secp256k1::Message::from_digest(*digest.finalize().as_bytes());
    Secp256k1::new().sign_schnorr_no_aux_rand(&message, owner).serialize().to_vec()
}

#[test]
fn signed_open_lineage_migrates_and_v2_spends() {
    let v1 = example_artifact("examples/open_lineage/vault_v1.ag", "open-lineage-v1");
    let v1_builder = TxBuilder::new(&v1).unwrap();
    let v2 = example_artifact("examples/open_lineage/vault_v2.ag", "open-lineage-v2");
    assert!(!v2.argent.open_lineage);
    let v2_builder = TxBuilder::new(&v2).unwrap();
    let owner = keypair_from_byte(1);
    let successor = keypair_from_byte(2);
    let owner_pk = owner.x_only_public_key().0.serialize().to_vec();
    let successor_pk = successor.x_only_public_key().0.serialize().to_vec();
    let initial = state! { owner: owner_pk.clone() };
    let migrated = state! { owner: successor_pk.clone(), counter: 23 };
    let destination = v2_builder.script_public_key_for_actor("VaultV2", migrated.clone()).unwrap();
    let wrong_owner = v2_builder.script_public_key_for_actor("VaultV2", state! { owner: owner_pk.clone(), counter: 23 }).unwrap();
    let funding_spk = ScriptPublicKey::new(0, vec![OpTrue].into());
    let launch = v1_builder
        .build(
            &TxContext::new()
                .input(
                    TransactionOutpoint::new(TransactionId::from_bytes([0x11; 32]), 0),
                    UtxoEntry::new(2 * VAULT_VALUE + 1_000, funding_spk.clone(), 0, false, None),
                    Vec::new(),
                    0,
                )
                .actor_genesis_output(0, "launch::vault", "Vault", initial.clone(), VAULT_VALUE)
                .actor_genesis_output(0, "launch::vault", "Vault", initial.clone(), VAULT_VALUE),
        )
        .expect("launch two V1 coins under one covenant ID");
    let covenant = launch.outputs[1].covenant.unwrap().covenant_id;
    let outpoint = TransactionOutpoint::new(launch.id(), 1);
    let surviving_outpoint = TransactionOutpoint::new(launch.id(), 0);
    let sponsor_outpoint = TransactionOutpoint::new(TransactionId::from_bytes([0x22; 32]), 3);
    let sponsor_utxo = UtxoEntry::new(50_000, funding_spk.clone(), 0, false, None);
    let vault_utxo = UtxoEntry::new(VAULT_VALUE, launch.outputs[1].script_public_key.clone(), 0, false, Some(covenant));
    let witness = upgrade_signature(&owner, outpoint, &destination);
    assert!(entry_artifact(&v1, "Vault", "upgrade").hidden_params.is_empty());

    let handoff = || {
        TxContext::new()
            .input(sponsor_outpoint, sponsor_utxo.clone(), Vec::new(), 0)
            .actor_input(
                "Vault",
                initial.clone(),
                EntryCall::new("upgrade").args(args![witness.clone()]),
                outpoint,
                vault_utxo.clone(),
                0,
            )
            .output(funding_spk.clone(), None, 10_000)
    };
    let binding = CovenantBinding::new(1, covenant);
    let raw = v1_builder
        .build(&handoff().output(destination.clone(), Some(binding), VAULT_VALUE).output(funding_spk.clone(), None, 20_000))
        .expect("raw handoff executes using only the V1 artifact");
    let bundle = ArtifactBundle::new(&v1).unwrap().with_artifact(&v2).unwrap();
    let batched_builder = TxBuilder::from_bundle(&bundle).unwrap();
    let tx = batched_builder
        .build(&handoff().actor_output("VaultV2App::VaultV2", state_with(|_| migrated.clone()), binding, VAULT_VALUE).output(
            funding_spk.clone(),
            None,
            20_000,
        ))
        .expect("typed handoff to the closed app executes in the VM");
    assert_eq!(tx, raw);
    let open_v2 = inline_artifact("open-lineage-open-v2", &V2_SOURCE.replace("app VaultV2App", "#[open_lineage]\napp VaultV2App"));
    let open_bundle = ArtifactBundle::new(&v1).unwrap().with_artifact(&open_v2).unwrap();
    let open_tx = TxBuilder::from_bundle(&open_bundle)
        .unwrap()
        .build(&handoff().actor_output("VaultV2App::VaultV2", migrated.clone(), binding, VAULT_VALUE).output(
            funding_spk.clone(),
            None,
            20_000,
        ))
        .expect("typed handoff to an open app also executes");
    assert_eq!(open_tx, tx);
    let migration = &tx.outputs[1];
    assert_eq!(migration.covenant, Some(CovenantBinding::new(1, covenant)));
    assert_eq!(migration.value, VAULT_VALUE);
    assert_eq!(migration.script_public_key, destination);

    let entries = vec![sponsor_utxo.clone(), vault_utxo.clone()];
    let reject = |case: &str, changed: Transaction| {
        assert_eq!(changed.inputs[1].signature_script, tx.inputs[1].signature_script, "{case}");
        let error = execute_input_with_covenants(&changed, entries.clone(), 1).expect_err(case);
        assert!(
            matches!(error, TxScriptError::VerifyError | TxScriptError::NullFail),
            "{case} reached a different failure: {error:?}",
        );
    };
    let mut altered = tx.clone();
    altered.outputs[1].script_public_key = v1_builder.script_public_key_for_actor("Vault", initial.clone()).unwrap();
    reject("changed destination program", altered);
    let mut altered = tx.clone();
    altered.outputs[1].script_public_key = wrong_owner;
    reject("changed initial owner", altered);
    let mut altered = tx.clone();
    altered.outputs[1].script_public_key = ScriptPublicKey::new(1, destination.script().into());
    reject("changed destination script version", altered);
    let mut altered = tx.clone();
    altered.inputs[1].previous_outpoint.transaction_id = TransactionId::from_bytes([0x33; 32]);
    reject("changed outpoint txid", altered);
    let mut altered = tx.clone();
    altered.inputs[1].previous_outpoint.index += 1;
    reject("changed outpoint index", altered);
    let mut altered = tx.clone();
    altered.outputs[1].value -= 1;
    reject("correct signature still requires the full value", altered);
    let mut altered = tx.clone();
    altered.outputs[1].covenant = None;
    reject("lookalike unbound output", altered);
    let mut altered = tx.clone();
    altered.outputs.push(migration.clone());
    reject("extra continuation", altered);

    let mut altered = tx.clone();
    let genesis_id = covenant_id(outpoint, std::iter::once((1, migration)));
    altered.outputs[1].covenant = Some(CovenantBinding::new(1, genesis_id));
    reject("genesis output from the same input", altered);

    let mut reordered = tx.clone();
    reordered.outputs.rotate_left(1);
    execute_input_with_covenants(&reordered, entries.clone(), 1).expect("role survives output reordering including its own index");
    let mut sponsored = tx.clone();
    sponsored.inputs[0].previous_outpoint.index += 1;
    sponsored.outputs[2].value += 5_000;
    let mut sponsored_entries = entries;
    sponsored_entries[0].amount += 10_000;
    execute_transaction_with_covenants(&mut sponsored, sponsored_entries).expect("sponsor can replace its contribution");
    assert_eq!(sponsored.inputs[1].signature_script, tx.inputs[1].signature_script);

    let advanced = state! { owner: successor_pk, counter: 24 };
    let migrated_utxo = UtxoEntry::new(migration.value, migration.script_public_key.clone(), 0, false, Some(covenant));
    let batch = TxContext::new()
        .actor_input(
            "VaultV2App::VaultV2",
            migrated.clone(),
            EntryCall::new("advance").args_with(|tx, i| args![sign_mutable_input(tx, i, &successor)]),
            TransactionOutpoint::new(tx.id(), 1),
            migrated_utxo.clone(),
            0,
        )
        .actor_input(
            "Vault",
            initial.clone(),
            EntryCall::new("upgrade").args(args![upgrade_signature(&owner, surviving_outpoint, &destination)]),
            surviving_outpoint,
            vault_utxo.clone(),
            0,
        )
        .input(TransactionOutpoint::new(sponsor_outpoint.transaction_id, 9), sponsor_utxo.clone(), Vec::new(), 0)
        .actor_output("VaultV2App::VaultV2", advanced.clone(), CovenantBinding::new(0, covenant), VAULT_VALUE)
        .output(destination.clone(), Some(CovenantBinding::new(1, covenant)), VAULT_VALUE);
    let advance = batched_builder.build(&batch).expect("V2 spends the migrated coin while V1 upgrades its surviving coin");
    assert_eq!(advance.outputs[0].script_public_key, v2_builder.script_public_key_for_actor("VaultV2", advanced).unwrap());
    assert_eq!(advance.outputs[0].covenant, Some(CovenantBinding::new(0, covenant)));
    assert_eq!(advance.outputs[0].value, VAULT_VALUE);
    assert_eq!(advance.outputs[1].covenant, Some(CovenantBinding::new(1, covenant)));

    let mut peer_authorizes = advance;
    peer_authorizes.outputs[1].covenant = Some(CovenantBinding::new(0, covenant));
    assert!(
        matches!(
            execute_input_with_covenants(&peer_authorizes, vec![migrated_utxo, vault_utxo.clone(), sponsor_utxo.clone()], 1),
            Err(TxScriptError::VerifyError)
        ),
        "a real same-ID V2 peer cannot authorize the V1 handoff role",
    );

    let rotate_context = || {
        TxContext::new()
            .actor_input(
                "Vault",
                initial.clone(),
                EntryCall::new("rotate").args_with(|tx, i| args![sign_mutable_input(tx, i, &owner), owner_pk.clone()]),
                outpoint,
                vault_utxo.clone(),
                0,
            )
            .input(sponsor_outpoint, sponsor_utxo.clone(), Vec::new(), 0)
    };
    let binding = CovenantBinding::new(0, covenant);
    assert!(matches!(
        batched_builder.build(&rotate_context().actor_output("VaultV2App::VaultV2", migrated, binding, VAULT_VALUE)),
        Err(BuilderError::ActorOutputAppMismatch { output_index: 0, authorizing_input: 0, .. })
    ));
    assert!(
        matches!(
            v1_builder.build(&rotate_context().output(destination, Some(binding), VAULT_VALUE)),
            Err(BuilderError::InputScript { input_index: 0, .. })
        ),
        "typed V1 rotate keeps its template check even with an authenticated owner signature"
    );
}

#[test]
fn open_lineage_source_diagnostics_and_terminal_branches() {
    let unmarked = V1_SOURCE.replace("#[open_lineage]", "");
    let error = crate::compile_inline("open-lineage.ag", &unmarked).expect_err("the app must opt in");
    assert!(error.message.contains("requires an app marked"), "{error}");
    assert_eq!(error.location.unwrap().byte_offset, unmarked.find("entry upgrade").unwrap());

    let assignment = V1_SOURCE.replace("unsafe become next;", "next=1; unsafe become next;");
    let error = crate::compile_inline("open-lineage.ag", &assignment).expect_err("the role is read-only");
    assert!(error.message.contains("read-only"), "{error}");
    assert_eq!(error.location.unwrap().byte_offset, assignment.find("next=1;").unwrap());

    let cases = [
        ("unsafe become next;", "", "requires a terminal"),
        ("unsafe become next;", "become next <- self;", "requires `unsafe become`"),
        ("unsafe become next;", "unsafe become unknown;", "expected `unsafe become next;`"),
        ("unsafe become next;", "if (self.value > 0) { unsafe become next; }", "terminal on every branch"),
        ("unsafe become next;", "unsafe become next; require(false);", "`become` must be terminal"),
        ("unsafe become next;", "return; unsafe become next;", "`return` cannot discharge"),
        ("next.scriptPubKey", "next.owner", "only exposes"),
        ("next.scriptPubKey", "state(next)", "only exposes"),
        ("require(next.value == self.value);\n\n", "", "must reference output value `next.value`"),
        ("emits next: dyn script", "emits next: dyn script[1..=2]", "without a range"),
        ("emits next: dyn script", "emits { other: Vault, next: dyn script }", "sole emitted role"),
        ("emits next: dyn script", "emits next: Vault", "`unsafe become` requires"),
        ("emits next: dyn script", "consumes peer: Vault emits next: dyn script", "ordinary entry without `consumes`"),
        ("entry upgrade", "delegate upgrade", "expected"),
    ];
    for (original, changed, expected) in cases {
        let source = V1_SOURCE.replace(original, changed);
        let error = crate::compile_inline("open-lineage.ag", source).expect_err(expected);
        assert!(error.to_string().contains(expected), "{original} -> {changed}: {error}");
    }

    let unbraced = "unsafe become next;";
    let braced = "{ unsafe become next; }";
    let branch_source = V1_SOURCE
        .replace("require(next.value == self.value);\n\n", "")
        .replace("emits next: dyn script", "emits { next: dyn script }");
    for (then_branch, else_branch) in [(unbraced, unbraced), (braced, unbraced), (unbraced, braced), (braced, braced)] {
        let conditional = format!("unrestricted(next.value); if (self.value > 0) {then_branch} else {else_branch}");
        let source = branch_source.replace(unbraced, &conditional);
        crate::compile_inline("open-lineage-branches.ag", source).unwrap_or_else(|error| panic!("{conditional}: {error}"));
    }

    let one_path = branch_source
        .replace(unbraced, "if (self.value > 0) { unrestricted(next.value); unsafe become next; } else unsafe become next;");
    crate::compile_inline("open-lineage-one-path.ag", one_path).expect("a syntactic value use on one path suffices for the entry");
}

#[test]
fn open_singleton_executes_ordinary_peer_reads_consumes_and_delegates() {
    let source = r#"
        state CounterState { int count; }
        actor Counter owns CounterState {
            entry merge() consumes peer: Counter emits next: Counter {
                require(next.value == self.value + peer.value);
                CounterState updated = { count: count + peer.count };
                become next <- Counter(updated);
            }
            delegate assist() consumes leader: Counter {
                require(leader.count == 7);
            }
            entry read_one(cov_id domain)
            observes group by domain { inputs { peer: Counter } }
            emits none {
                require(group.inputs.peer.count == count);
            }
            entry read_range(cov_id domain)
            observes group by domain {
                inputs { peers: Counter[1..=2] }
                outputs { merged: Counter }
            }
            emits none {
                int sum = 0;
                for (i, 0, group.inputs.peers.length, 2) {
                    sum = sum + group.inputs.peers[i].count;
                }
                require(sum == count);
            }
            entry hold() emits none { require(count >= 0); }
        }
        app Test { actor Counter; }
    "#;
    let closed = crate::compile_inline("ordinary-lineage.ag", source).unwrap();
    let open = crate::compile_inline("ordinary-lineage.ag", source.replace("app Test", "#[open_lineage]\napp Test")).unwrap();
    assert_eq!(open.sil_abi, closed.sil_abi);
    for entry in ["merge", "assist", "read_one", "read_range"] {
        assert!(entry_artifact(&open, "Counter", entry).hidden_params.is_empty());
    }
    let builder = TxBuilder::new(&open).unwrap();
    let domain = Hash::from_bytes([0x41; 32]);
    let other_domain = Hash::from_bytes([0x42; 32]);
    let bind = |context: TxContext<'static>, entry: EntryCall<'static>, covenant, count, slot| {
        let state = count_state(count);
        let utxo = builder.covenant_utxo("Counter", state.clone(), 1_000, 0, false, Some(covenant)).unwrap();
        let outpoint = TransactionOutpoint::new(TransactionId::from_bytes([0x43; 32]), slot);
        context.actor_input("Counter", state, entry, outpoint, utxo, 0)
    };
    let observe = |entry, count| {
        let read = EntryCall::new(entry).args(args![other_domain.as_bytes().to_vec()]);
        bind(TxContext::new(), read, domain, count, 0)
    };
    let read_one = |count| bind(observe("read_one", count), EntryCall::new("hold"), other_domain, 12, 1);
    let read_range = |count| {
        let context = bind(observe("read_range", count), EntryCall::new("merge"), other_domain, 7, 1);
        bind(context, EntryCall::new("assist"), other_domain, 5, 2).actor_output(
            "Counter",
            count_state(12),
            CovenantBinding::new(1, other_domain),
            2_000,
        )
    };
    builder.build(&read_one(12)).expect("singular peer read executes");
    builder.build(&read_range(12)).expect("ranged peer read executes with an ordinary merge and delegate");
    for wrong_count in [read_one(11), read_range(11)] {
        assert!(matches!(builder.build(&wrong_count), Err(BuilderError::InputScript { input_index: 0, .. })));
    }

    let invalid = source.replace("consumes leader: Counter", "").replace("app Test", "#[open_lineage]\napp Test");
    let invalid = invalid.replace("require(leader.count == 7);", "");
    let error = crate::compile_inline("open-lineage-bad-delegate.ag", invalid).unwrap_err();
    assert!(error.message.contains("must declare its leader"), "{error}");
}

#[test]
fn artifact_round_trips_inspects_and_links_an_open_app() {
    let directory = tempfile::tempdir().unwrap();
    fs::write(directory.path().join("vault.ag"), V1_SOURCE).unwrap();
    let root = directory.path().join("observer.ag");
    fs::write(
        &root,
        r#"
        import "./vault.ag";
        state WatchState { cov_id watched; }
        actor Watch owns WatchState {
            entry check()
            observes group by self.watched { inputs { vault: VaultV1::Vault } }
            emits none {
                require(group.inputs.vault.value > 0);
            }
        }
        app WatchApp { actor Watch; }
        "#,
    )
    .unwrap();
    let out = directory.path().join("build");
    let bundle = crate::build_file_bundle(&root, &out).expect("a static actor import links the open artifact");
    let imported = bundle.app("VaultV1").unwrap();
    let json = fs::read(out.join("apps/VaultV1/artifact.json")).unwrap();
    let artifact: Artifact = serde_json::from_slice(&json).unwrap();
    assert_eq!(&artifact, imported);
    assert!(artifact.argent.open_lineage);
    assert_eq!(artifact.schema_version, ARTIFACT_SCHEMA_VERSION);
    assert_eq!(entry_artifact(&artifact, "Vault", "upgrade").emits, EmitArtifact::DynamicScript { name: "next".into() });
    let report = crate::inspect::inspect_artifact(&artifact).unwrap();
    assert!(report.open_lineage);
    assert!(report.actors[0].entries.iter().any(|entry| entry.outputs == ["next -> dyn script"]));

    let mut unsupported = artifact.clone();
    unsupported.schema_version += 1;
    assert!(matches!(unsupported.check_consistency(), Err(ArtifactVerificationError::Version(_))));

    let mut empty_role = artifact.clone();
    empty_role.argent.actors.get_mut("Vault").unwrap().entries.get_mut("upgrade").unwrap().emits =
        EmitArtifact::DynamicScript { name: String::new() };
    empty_role.id = empty_role.computed_id_hex().unwrap();
    assert!(matches!(
        empty_role.check_consistency(),
        Err(ArtifactVerificationError::Structure(StructureVerificationError::EmptyDynamicOutputName { actor, entry }))
            if actor == "Vault" && entry == "upgrade"
    ));

    let mut missing_opt_in = artifact;
    missing_opt_in.argent.open_lineage = false;
    missing_opt_in.id = missing_opt_in.computed_id_hex().unwrap();
    assert!(matches!(
        missing_opt_in.check_consistency(),
        Err(ArtifactVerificationError::Structure(StructureVerificationError::InvalidDynamicOutput { actor, entry }))
            if actor == "Vault" && entry == "upgrade"
    ));
}

#[test]
fn typed_only_artifacts_use_schema_one_and_bind_open_lineage_to_id() {
    let closed = crate::compile_inline("vault_v2.ag", V2_SOURCE).unwrap();
    assert_eq!(ARTIFACT_SCHEMA_VERSION, 1);
    assert_eq!(closed.schema_version, ARTIFACT_SCHEMA_VERSION);
    assert!(!closed.argent.open_lineage);
    let closed_json = serde_json::to_value(&closed).unwrap();
    assert!(closed_json["argent"].get("open_lineage").is_none());
    let decoded: Artifact = serde_json::from_value(closed_json).unwrap();
    assert_eq!(decoded, closed);
    decoded.check_consistency().unwrap();

    let open = crate::compile_inline("vault_v2.ag", V2_SOURCE.replace("app VaultV2App", "#[open_lineage]\napp VaultV2App")).unwrap();
    assert_eq!(open.schema_version, ARTIFACT_SCHEMA_VERSION);
    assert!(open.argent.open_lineage);
    open.check_consistency().unwrap();
    assert_ne!(open.id, closed.id);
    assert_eq!(open.argent.interfaces, closed.argent.interfaces);
    let mut open_json = serde_json::to_value(&open).unwrap();
    assert_eq!(open_json["argent"]["open_lineage"].as_bool(), Some(true));

    open_json["argent"].as_object_mut().unwrap().remove("open_lineage");
    let mut without_flag: Artifact = serde_json::from_value(open_json).unwrap();
    assert!(!without_flag.argent.open_lineage);
    assert!(matches!(without_flag.verify_id(), Err(ArtifactIdentityError::ArtifactIdMismatch { .. })));
    without_flag.id = without_flag.computed_id_hex().unwrap();
    without_flag.check_consistency().unwrap();
}
