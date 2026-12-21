use argent::artifact::{
    Artifact, ArtifactValue, TypeArtifact,
    dispatch::{DispatchStatement, DispatchType},
};
use argent::builder::{EntryCall, TxBuilder, TxContext, args, state};
use argent::compile_inline;
use kaspa_consensus_core::{Hash, tx::TransactionOutpoint};

#[test]
fn p2sh_values_use_fixed_bytes_in_artifacts_and_runtime() {
    let artifact = compile_inline(
        "p2sh-values.ag",
        r#"
        const p2sh FIXED = p2sh(byte[32](0xf1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1));
        state Saved { p2sh script_hash; }
        fn wrap(byte[32] raw) -> p2sh { return raw as p2sh; }
        actor Check owns Saved {
            fn unwrap(p2sh hash) -> byte[32] { return hash as byte[32]; }
            entry check(p2sh supplied, byte[32] raw) emits none {
                p2sh[2] hashes = p2sh[2] { wrap(raw), FIXED };
                p2sh expected = hashes[0];
                p2sh stored = self.script_hash;
                require(expected == supplied && stored == supplied);
                require(unwrap(stored) == byte[32](hashes[1]));
                Saved copy = Saved { script_hash: supplied };
                require(digest(copy) == digest(state(self)));
            }
        }
        "#,
    )
    .unwrap();
    let artifact: Artifact = serde_json::from_slice(&serde_json::to_vec(&artifact).unwrap()).unwrap();
    artifact.check_consistency().unwrap();
    let field = &artifact.argent.states["Saved"].fields[0];
    assert_eq!(field.ty, TypeArtifact::FixedBytes { len: 32 });
    assert_eq!(field.source_type.as_ref().unwrap().name, "p2sh");
    let builder = TxBuilder::new(&artifact).unwrap();
    let hash = [0xf1; 32];
    let saved = state! { script_hash: hash };
    let utxo = builder.covenant_utxo("Check", saved.clone(), 1_000, 0, false, Some(Hash::from_bytes([1; 32]))).unwrap();
    builder
        .build(&TxContext::new().actor_input(
            "Check",
            saved,
            EntryCall::new("check").args(args![hash, hash]),
            TransactionOutpoint::new(Hash::from_bytes([2; 32]), 0),
            utxo,
            0,
        ))
        .unwrap();
}

#[test]
fn single_parenthesized_binding_accepts_fixed_byte_casts() {
    for ty in ["cov_id", "p2sh"] {
        let source = format!(
            "actor Check {{
                 fn convert(byte[32] raw) -> {ty} {{
                     ({ty} result) = {ty}(raw);
                     return result;
                 }}
                 entry check(byte[32] raw, {ty} expected) emits none {{
                     ({ty} result) = {ty}(raw);
                     require(result == expected && result == convert(raw));
                 }}
             }}"
        );
        compile_inline("p2sh-cast-binding.ag", source).unwrap_or_else(|error| panic!("{ty}: {error}"));
    }
}

#[test]
fn p2sh_requires_explicit_conversions_at_source_boundaries() {
    for (body, expected) in [
        ("p2sh target = raw;", "type `p2sh` with `byte[32]`"),
        ("byte[32] target = self.script_hash;", "type `byte[32]` with `p2sh`"),
        ("cov_id target = self.script_hash;", "type `cov_id` with `p2sh`"),
        ("p2sh target = cid;", "type `p2sh` with `cov_id`"),
        ("p2sh target = p2sh(cid);", "conversions require"),
        ("(p2sh target) = p2sh(cid);", "conversions require"),
        ("(byte[32] target) = p2sh(raw);", "type `byte[32]` with `p2sh`"),
        ("cov_id target = self.script_hash as cov_id;", "conversions require"),
        ("p2sh target = p2sh(bytes);", "conversions require"),
        ("require((self.script_hash & raw) == raw);", "explicit conversion from `p2sh`"),
        ("require((cid | self.script_hash) == raw);", "explicit conversion from `p2sh`"),
        ("require((self.script_hash ^ self.script_hash) == raw);", "explicit conversion from `p2sh`"),
        ("require(self.script_hash == raw);", "cannot use `byte[32]` as `p2sh`"),
        ("require(self.script_hash == cid);", "cannot use `cov_id` as `p2sh`"),
        ("require(matches_hash(raw));", "cannot use `byte[32]` as `p2sh`"),
        ("Saved target = Saved { script_hash: raw };", "cannot use `byte[32]` as `p2sh`"),
        ("p2sh[1] targets = p2sh[1] { cid };", "cannot use `cov_id` as `p2sh`"),
        ("require(self.script_hash.co_spent());", "requires one `cov_id` receiver"),
    ] {
        let source = format!(
            "state Saved {{ p2sh script_hash; }}
             fn matches_hash(p2sh target) -> bool {{ return target == target; }}
             actor Check owns Saved {{
                 entry check(byte[32] raw, cov_id cid, byte[] bytes) emits none {{ {body} }}
             }}"
        );
        let error = compile_inline("p2sh-invalid.ag", source).unwrap_err();
        assert!(error.to_string().contains(expected), "{body}: {error}");
    }
}

const DISPATCH_SOURCE: &str = r#"
    state Answer { p2sh script_hash; }
    interface Echo { fn echo(p2sh supplied) -> Answer; }
    state ProviderState { int marker; }
    state CallerState { cov_id provider; }
    actor Provider owns ProviderState implements Echo {
        entry answer() emits none { serve Echo::echo as |supplied| => Answer { script_hash: supplied }; }
    }
    actor Caller owns CallerState {
        entry check(p2sh arg) emits none {
            Answer result = Echo::echo(provider, arg);
            require(result.script_hash == arg);
        }
    }
    app EchoApp { actor Caller; actor Provider; }
"#;

#[test]
fn p2sh_dispatch_payload_uses_the_fixed_bytes_schema() {
    let artifact = compile_inline("p2sh-dispatch-values.ag", DISPATCH_SOURCE).unwrap();
    let raw_artifact = compile_inline("bytes-dispatch-values.ag", DISPATCH_SOURCE.replace("p2sh", "byte[32]")).unwrap();
    assert_eq!(artifact.argent.dispatch_methods, raw_artifact.argent.dispatch_methods);
    let method = &artifact.argent.dispatch_methods[0];
    assert_eq!(method.params, [DispatchType::Bytes { len: 32 }]);
    let hash = [0x8f; 32];
    let statement =
        DispatchStatement::new(vec![ArtifactValue::Bytes(hash.to_vec())], ArtifactValue::Object(state! { script_hash: hash }));
    assert_eq!(method.encode(&statement).unwrap()[32..], [0x8f; 64]);

    let builder = TxBuilder::new(&artifact).unwrap();
    let caller_id = Hash::from_bytes([1; 32]);
    let provider_id = Hash::from_bytes([2; 32]);
    let caller = state! { provider: provider_id };
    let provider = state! { marker: 1 };
    let caller_utxo = builder.covenant_utxo("Caller", caller.clone(), 1_000, 0, false, Some(caller_id)).unwrap();
    let provider_utxo = builder.covenant_utxo("Provider", provider.clone(), 1_000, 0, false, Some(provider_id)).unwrap();
    builder
        .build(
            &TxContext::new()
                .actor_input(
                    "Caller",
                    caller,
                    EntryCall::new("check").args(args![hash]),
                    TransactionOutpoint::new(caller_id, 0),
                    caller_utxo,
                    0,
                )
                .actor_input(
                    "Provider",
                    provider,
                    EntryCall::new("answer").statement(statement),
                    TransactionOutpoint::new(provider_id, 0),
                    provider_utxo,
                    0,
                ),
        )
        .unwrap();
}

#[test]
fn p2sh_dispatch_arguments_and_result_fields_stay_nominal() {
    for (source, expected) in [
        (
            DISPATCH_SOURCE
                .replace("check(p2sh arg)", "check(byte[32] arg)")
                .replace("result.script_hash == arg", "result.script_hash == p2sh(arg)"),
            "dispatch argument 2 expects `p2sh`, got `byte[32]`",
        ),
        (DISPATCH_SOURCE.replace("script_hash: supplied", "script_hash: byte[32](supplied)"), "cannot use `byte[32]` as `p2sh`"),
    ] {
        let error = compile_inline("p2sh-dispatch-invalid.ag", source).unwrap_err();
        assert!(error.to_string().contains(expected), "{error}");
    }
}
