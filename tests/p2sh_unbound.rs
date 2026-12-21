use argent::artifact::dispatch::DispatchStatement;
use argent::builder::{
    ArtifactBundle, BuilderError, EntryCall, TxBuilder, TxContext, args, covenant_engine_flags, execute_input_with_covenants, state,
};
use kaspa_consensus_core::{
    Hash,
    tx::{ScriptPublicKey, Transaction, TransactionOutpoint, UtxoEntry},
};
use kaspa_txscript::{
    opcodes::codes::{OpTrue, OpVerify},
    pay_to_script_hash_script, pay_to_script_hash_signature_script_with_flags,
    script_class::ScriptClass,
};
use kaspa_txscript_errors::TxScriptError;

fn point(tag: u8) -> TransactionOutpoint {
    TransactionOutpoint::new(Hash::from_bytes([tag; 32]), 0)
}

fn script_hash(spk: &ScriptPublicKey) -> Vec<u8> {
    assert_eq!(ScriptClass::from_script(spk), ScriptClass::ScriptHash);
    spk.script()[2..34].to_vec()
}

#[track_caller]
fn assert_input_error(result: Result<Transaction, BuilderError>, index: usize, expected: TxScriptError) {
    let error = result.expect_err("the transaction should fail in the VM");
    let BuilderError::InputScript { input_index, source } = error else { panic!("expected VM input failure, got {error}") };
    assert_eq!((input_index, source), (index, expected));
}

#[test]
fn dispatch_reads_the_statement_at_the_explicit_unbound_input() {
    let out = tempfile::tempdir().unwrap();
    let artifact = argent::build_file("examples/p2sh/unbound.ag", out.path()).unwrap();
    let alternate = argent::compile_inline(
        "alternate-verifier.ag",
        r#"
        interface DigestProof { fn verify(byte[32] expected_digest) -> bool; }
        actor Alternate implements DigestProof {
            entry prove(byte[32] preimage, int policy) emits none {
                require(policy == 7);
                serve DigestProof::verify as |expected_digest| => blake2b(byte[](preimage)) == expected_digest;
            }
        }
        app AlternateProof { actor Alternate; }
        "#,
    )
    .unwrap();
    let bundle = ArtifactBundle::new(&artifact).unwrap().with_artifact(&alternate).unwrap();
    let builder = TxBuilder::from_bundle(&bundle).unwrap();
    let verifier = builder.covenant_utxo("Verifier", state! {}, 1_000, 0, false, None).unwrap();
    let alternate = builder.covenant_utxo("AlternateProof::Alternate", state! {}, 1_000, 0, false, None).unwrap();
    let payout = ScriptPublicKey::new(0, vec![OpTrue].into());
    let funding = UtxoEntry::new(1_000, payout.clone(), 0, false, None);
    let preimage = [7u8; 32];
    let wrong_preimage = [8u8; 32];
    let digest = blake2b_simd::Params::new().hash_length(32).hash(&preimage).as_bytes().to_vec();
    let statement = |answer| DispatchStatement::new(vec![digest.clone().into()], answer);
    let proof = |preimage, answer| EntryCall::new("prove").args(args![preimage]).statement(statement(answer));

    // A verifier, an ordinary input, the claim, and another verifier.
    let claim = |i, trusted: &UtxoEntry| {
        let claim = state! { verifier: script_hash(&trusted.script_public_key), commitment: digest.clone() };
        let claim_utxo = builder.covenant_utxo("Claim", claim.clone(), 1_000, 0, false, None).unwrap();
        TxContext::new()
            .unbound_actor_input("Verifier", state! {}, proof(wrong_preimage, false), point(1), verifier.clone(), 0)
            .input(point(2), funding.clone(), vec![], 0)
            .unbound_actor_input("Claim", claim, EntryCall::new("redeem").args(args![i]), point(3), claim_utxo, 0)
            .output(payout.clone(), None, 3_900)
    };
    let two_matching = |i, preimage, answer| {
        builder.build(&claim(i, &verifier).unbound_actor_input(
            "Verifier",
            state! {},
            proof(preimage, answer),
            point(4),
            verifier.clone(),
            0,
        ))
    };
    two_matching(3, preimage, true).unwrap();
    assert_input_error(two_matching(0, preimage, true), 2, TxScriptError::VerifyError);
    assert_input_error(two_matching(3, wrong_preimage, true), 3, TxScriptError::VerifyError);

    // Each verifier supplies one part of the claim: the trusted script or a true answer.
    let split = |i, trusted| {
        builder.build(&claim(i, trusted).unbound_actor_input(
            "AlternateProof::Alternate",
            state! {},
            EntryCall::new("prove").args(args![preimage, 7]).statement(statement(true)),
            point(4),
            alternate.clone(),
            0,
        ))
    };
    split(3, &alternate).unwrap();
    assert_input_error(split(0, &verifier), 2, TxScriptError::VerifyError);
    assert_input_error(split(3, &verifier), 2, TxScriptError::VerifyError);
}

#[test]
fn bind_input_checks_a_raw_lock_even_without_a_dispatch_call() {
    let artifact = argent::compile_inline(
        "raw-presence.ag",
        r#"
        state PresenceState {}
        actor Presence owns PresenceState {
            entry check(p2sh expected, int i, bool check_presence) emits none {
                if (check_presence) {
                    p2sh_input v = bind_input(expected, i);
                }
            }
        }
        app RawPresence { actor Presence; }
        "#,
    )
    .unwrap();
    let builder = TxBuilder::new(&artifact).unwrap();
    let caller = builder.covenant_utxo("Presence", state! {}, 1_000, 0, false, None).unwrap();
    let payout = ScriptPublicKey::new(0, vec![OpTrue].into());
    let raw_sig_script = |redeem| pay_to_script_hash_signature_script_with_flags(redeem, vec![], covenant_engine_flags()).unwrap();
    let redeem = vec![OpTrue];
    let spk = pay_to_script_hash_script(&redeem);
    let raw = UtxoEntry::new(1_000, spk.clone(), 0, false, None);
    let trusted = script_hash(&spk);
    let check = |expected, i, run| {
        TxContext::new()
            .unbound_actor_input(
                "Presence",
                state! {},
                EntryCall::new("check").args(args![expected, i, run]),
                point(1),
                caller.clone(),
                0,
            )
            .output(payout.clone(), None, 900)
    };

    builder.build(&check(trusted.clone(), 1, false)).unwrap();
    assert_input_error(builder.build(&check(trusted.clone(), 1, true)), 0, TxScriptError::InvalidInputIndex(1, 1));

    // Use the caller's actual script hash to isolate the nonself check.
    assert_input_error(builder.build(&check(script_hash(&caller.script_public_key), 0, true)), 0, TxScriptError::VerifyError);

    let tx = builder.build(&check(trusted, 1, true).input(point(2), raw.clone(), raw_sig_script(redeem), 0)).unwrap();

    let other_redeem = vec![OpTrue, OpTrue, OpVerify];
    let mut wrong_opcode = spk.script().to_vec();
    *wrong_opcode.last_mut().unwrap() = OpVerify;
    let version = spk.version();
    for (case, invalid_spk) in [
        ("different hash", pay_to_script_hash_script(&other_redeem)),
        ("different version", ScriptPublicKey::new(version + 1, spk.script().to_vec().into())),
        ("wrong opcode", ScriptPublicKey::new(version, wrong_opcode.into())),
        ("truncated script", ScriptPublicKey::new(version, spk.script()[..spk.script().len() - 1].to_vec().into())),
    ] {
        let changed = UtxoEntry { script_public_key: invalid_spk, ..raw.clone() };
        assert_eq!(execute_input_with_covenants(&tx, vec![caller.clone(), changed], 0), Err(TxScriptError::VerifyError), "{case}");
    }

    // Binding authenticates the UTXO lock. The raw input's VM validates its spend.
    let mut wrong_redeem = tx;
    wrong_redeem.inputs[1].signature_script = raw_sig_script(other_redeem);
    let entries = vec![caller, raw];
    assert_eq!(execute_input_with_covenants(&wrong_redeem, entries.clone(), 0), Ok(()));
    assert_eq!(execute_input_with_covenants(&wrong_redeem, entries, 1), Err(TxScriptError::EvalFalse));
}
