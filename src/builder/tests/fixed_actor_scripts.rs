use super::*;

const SOURCE: &str = include_str!("../../../tests/fixtures/runtime/context_fixed_actor_scripts/app.ag");

fn outpoint(byte: u8) -> TransactionOutpoint {
    TransactionOutpoint::new(TransactionId::from_bytes([byte; 32]), 0)
}

#[test]
fn fixed_actor_scripts_authenticate_singletons_and_ranges_through_the_builder() {
    let dir = tempfile::tempdir().unwrap();
    let artifact = crate::build_inline("fixed-actor-scripts.ag", SOURCE, dir.path()).unwrap();
    artifact.check_template_plan_consistency().unwrap();
    let builder = TxBuilder::new(&artifact).unwrap();
    let note = artifact.sil_abi.contract("Note").unwrap();
    assert!(note.runtime_state.fields.is_empty());
    assert_eq!(note.compiled.state_span.len, 0);
    let controller_contract = artifact.sil_abi.contract("Controller").unwrap();
    assert_eq!(controller_contract.runtime_state.fields.iter().map(|field| field.name.as_str()).collect::<Vec<_>>(), ["marker"]);
    assert!(artifact.argent.template_plan.templates.contains_key("template/note"));
    let spk = kaspa_txscript::pay_to_script_hash_script(&note.compiled.bytecode);
    assert_eq!(spk, builder.script_public_key_for_actor("Note", state! {}).unwrap());
    let sil = fs::read_to_string(dir.path().join("sil/Controller.sil")).unwrap();
    let pinned = include_str!("../../../tests/fixtures/runtime/context_fixed_actor_scripts/Controller.sil");
    assert_eq!(fixture_ast(&sil), fixture_ast(pinned));
    let compiled = silverscript_lang::compiler::compile_contract(
        &sil,
        &[silverscript_lang::ast::Expr::int(0)],
        silverscript_lang::compiler::CompileOptions::default(),
    )
    .unwrap();
    assert_eq!(compiled.bytecode, controller_contract.compiled.bytecode);
    let versioned_spk = [spk.version().to_be_bytes().as_slice(), spk.script()].concat();
    assert_eq!(byte_occurrences(&compiled.bytecode, &versioned_spk), 3);
    assert!(!sil.contains("readInputState") && !sil.contains("validateOutputState"), "{sil}");
    assert!(!sil.contains("struct Empty") && !sil.contains("gen__note_template"), "{sil}");
    assert!(["issue", "batch", "receive"].iter().all(|entry| entry_artifact(&artifact, "Controller", entry).hidden_params.is_empty()));

    let id = Hash::from_bytes([0x49; 32]);
    let binding = CovenantBinding::new(0, id);
    let control = state! { marker: 1 };
    let control_utxo = builder.covenant_utxo("Controller", control.clone(), 1000, 0, false, Some(id)).unwrap();
    let controller = |entry| TxContext::new().actor_input("Controller", control.clone(), entry, outpoint(1), control_utxo.clone(), 0);
    let add_input = |context: TxContext<'static>, index, actor: &'static str, flag| {
        let utxo = builder.covenant_utxo(actor, state! {}, 1000, 0, false, Some(id)).unwrap();
        context.actor_input(actor, state! {}, EntryCall::new("close").args(args![flag]), outpoint(index), utxo, 0)
    };
    builder.build(&controller("issue").actor_output("Note", state! {}, binding, 1000)).unwrap();
    builder.build(&add_input(controller("receive"), 2, "Note", 7i64)).unwrap();
    let batch = |second_actor, flag| add_input(add_input(controller("batch"), 2, "Note", 7), 3, second_actor, flag);
    let batch = |second_actor, flag| batch(second_actor, flag).actor_output("Note", state! {}, binding, 1000);
    builder.build(&batch("Note", 7).actor_output("Note", state! {}, binding, 1000)).unwrap();

    let error = builder
        .build(&batch("Other", 8).actor_output("Note", state! {}, binding, 1000))
        .expect_err("the second ranged input must also match the fixed SPK");
    assert!(matches!(error, BuilderError::InputScript { input_index: 0, .. }), "{error}");

    let error = builder.build(&batch("Note", 7)).expect_err("the authored array length must match the output count");
    assert!(matches!(error, BuilderError::InputScript { input_index: 0, .. }), "{error}");

    let mut longer = spk.script().to_vec();
    longer.push(OpTrue);
    for wrong_spk in [
        builder.script_public_key_for_actor("Other", state! {}).unwrap(),
        ScriptPublicKey::new(1, spk.script().to_vec().into()),
        ScriptPublicKey::new(spk.version(), longer.into()),
    ] {
        for context in [
            controller("issue").output(wrong_spk.clone(), Some(binding), 1000),
            batch("Note", 7).output(wrong_spk, Some(binding), 1000),
        ] {
            let error = builder.build(&context).expect_err("the exact versioned SPK must match");
            assert!(matches!(error, BuilderError::InputScript { input_index: 0, .. }), "{error}");
        }
    }
}

#[test]
fn fixed_actor_receipts_round_trip_and_verify_the_script_hash() {
    let artifact = crate::compile_inline("fixed-actor-scripts.ag", SOURCE).unwrap();
    let mut json = serde_json::to_value(&artifact).unwrap();
    let templates = &json["argent"]["template_plan"]["templates"];
    let hash = artifact.argent.template_plan.templates["template/note"].fixed_p2sh.unwrap();
    assert_eq!(templates["template/note"]["fixed_p2sh"], serde_json::json!(hash));
    assert!(templates["template/controller"].get("fixed_p2sh").is_none());
    let restored: crate::artifact::Artifact = serde_json::from_value(json.clone()).unwrap();
    assert_eq!(restored, artifact);
    restored.check_consistency().unwrap();

    for id in ["template/other", "template/controller"] {
        let mut invalid = artifact.clone();
        invalid.argent.template_plan.templates.get_mut(id).unwrap().fixed_p2sh = Some(hash);
        invalid.id = invalid.computed_id_hex().unwrap();
        assert!(matches!(
            invalid.check_consistency(),
            Err(ArtifactVerificationError::TemplatePlan(TemplatePlanError::FixedP2shMismatch { id: bad })) if bad == id
        ));
    }

    // Receipts written before fixed_p2sh still have the same actor interfaces.
    for receipt in json["argent"]["template_plan"]["templates"].as_object_mut().unwrap().values_mut() {
        receipt.as_object_mut().unwrap().remove("fixed_p2sh");
    }
    let mut legacy: crate::artifact::Artifact = serde_json::from_value(json).unwrap();
    legacy.id = legacy.computed_id_hex().unwrap();
    legacy.check_consistency().unwrap();
}

#[test]
fn fixed_actor_scripts_require_valid_empty_state_constructors() {
    for (from, to) in [
        ("Note(Empty {})", "Note(Empty { unexpected: 1 })"),
        ("Empty[] { Empty {}, Empty {} }", "Empty[] { Empty {}, Empty { unexpected: 1 } }"),
    ] {
        let error = crate::compile_inline("fixed-actor-malformed-state.ag", SOURCE.replace(from, to)).unwrap_err();
        assert!(error.message.contains("requires empty `Empty` constructors"), "{error}");
    }
}

#[test]
fn fixed_actor_ranged_constructor_checks_named_array_length() {
    let source = |items| format!("const int N = 2;\n{}", SOURCE.replace("Empty[] { Empty {}, Empty {} }", items));
    crate::compile_inline("fixed-actor-array-length.ag", source("Empty[N] { Empty {}, Empty {} }")).unwrap();

    let error =
        crate::compile_inline("fixed-actor-array-length.ag", source("Empty[N] { Empty {} }")).expect_err("the declared length is two");
    assert!(error.message.contains("array literal size mismatch: expected 2, got 1"), "{error}");
}

#[test]
fn fixed_actor_ranged_constructor_uses_bound_array_length() {
    let dir = tempfile::tempdir().unwrap();
    fs::write(dir.path().join("sizes.ag"), "const int N = 2;").unwrap();
    let input = dir.path().join("fixed-actor-array-length.ag");
    let source = SOURCE.replace("Empty[] { Empty {}, Empty {} }", "Empty[sizes::N] { Empty {} }");
    fs::write(&input, format!("import \"./sizes.ag\" as sizes;\nconst int N = 1;\n{source}")).unwrap();

    let error = crate::build_file(&input, dir.path().join("build")).expect_err("the imported length is two");
    assert!(error.message.contains("array literal size mismatch: expected 2, got 1"), "{error}");
}

#[test]
fn fixed_actor_ranged_constructor_accepts_explicit_empty_array() {
    let source = SOURCE
        .replace("emits { next: Note[1..=3] }", "emits { next: Note[0..=0] }")
        .replace("require(notes[0].value == next[0].value);", "require(next.length == 0);")
        .replace("Empty[] { Empty {}, Empty {} }", "Empty[] {}");
    crate::compile_inline("fixed-actor-empty-array.ag", source).unwrap();
}

#[test]
fn fixed_actor_scripts_keep_template_proofs_for_generated_route_state() {
    let artifact = crate::compile_inline(
        "fixed-actor-route-fallback.ag",
        r#"
            state Control { int marker; }
            state Empty {}
            state Payload { int amount; }

            actor Controller owns Control {
                entry receive() consumes { routed: Routed } emits none {
                    require(routed.value > 0);
                }
            }

            actor Routed owns Empty {
                entry send() emits next: Leaf {
                    require(next.value == self.value);
                    become next <- Leaf(Payload { amount: 7 });
                }
                entry close() emits none { require(self.value > 0); }
            }

            actor Leaf owns Payload {
                entry close() emits none { require(self.amount == 7); }
            }

            app RoutedApp { actor Controller; actor Routed; actor Leaf; }
        "#,
    )
    .unwrap();
    let routed = artifact.sil_abi.contract("Routed").unwrap();
    assert_eq!(routed.runtime_state.fields.len(), 1);
    assert!(artifact.argent.template_plan.templates["template/routed"].fixed_p2sh.is_none());
    assert!(routed.runtime_state.fields[0].name.starts_with("gen__"));
    let purposes =
        |entry| entry_artifact(&artifact, "Controller", entry).hidden_params.iter().map(|param| param.purpose).collect::<Vec<_>>();
    assert!(purposes("receive").contains(&HiddenParamPurposeArtifact::TemplatePrefixLen));
    let builder = TxBuilder::new(&artifact).unwrap();
    let id = Hash::from_bytes([0x4a; 32]);
    let control = state! { marker: 1 };
    let control_utxo = builder.covenant_utxo("Controller", control.clone(), 1000, 0, false, Some(id)).unwrap();
    let routed_utxo = builder.covenant_utxo("Routed", state! {}, 1000, 0, false, Some(id)).unwrap();
    let controller = |entry| TxContext::new().actor_input("Controller", control.clone(), entry, outpoint(1), control_utxo.clone(), 0);
    builder.build(&controller("receive").actor_input("Routed", state! {}, "close", outpoint(2), routed_utxo, 0)).unwrap();
}
