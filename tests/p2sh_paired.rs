use std::collections::BTreeMap;

use argent::artifact::{Artifact, ArtifactValue, HiddenParamPurposeArtifact, HiddenParamSubjectArtifact, dispatch::DispatchStatement};
use argent::builder::{BuilderError, CovenantOutput, EntryCall, TxBuilder, TxContext, args, execute_input_with_covenants, state};
use kaspa_consensus_core::{
    Hash,
    hashing::{
        sighash::{SigHashReusedValuesUnsync, calc_schnorr_signature_hash},
        sighash_type::SIG_HASH_ALL,
    },
    mass::transaction_estimated_serialized_size,
    tx::{CovenantBinding, MutableTransaction, PopulatedTransaction, ScriptPublicKey, Transaction, TransactionOutpoint, UtxoEntry},
};
use kaspa_txscript::{opcodes::codes::OpTrue, parse_script, pay_to_script_hash_script};
use kaspa_txscript_errors::TxScriptError;
use secp256k1::{Keypair, Message, Secp256k1, SecretKey};

const PATH: &str = "examples/p2sh/paired.ag";
const BEFORE: [u8; 32] = [0x42; 32];
const PROOF: [u8; 4] = [1, 2, 3, 4];
const MACHINE_VALUE: u64 = 10_000;
const VERIFIER_VALUE: u64 = 1_000;

fn compile_example() -> Artifact {
    argent::build_file(PATH, tempfile::tempdir().unwrap().path()).unwrap()
}

fn key(byte: u8) -> Keypair {
    Keypair::from_secret_key(&Secp256k1::new(), &SecretKey::from_slice(&[byte; 32]).unwrap())
}

fn sign(tx: &MutableTransaction<Transaction>, index: usize, owner: &Keypair) -> Vec<u8> {
    let reused = SigHashReusedValuesUnsync::new();
    let hash = calc_schnorr_signature_hash(&tx.as_verifiable(), index, SIG_HASH_ALL, &reused);
    let mut signature = owner.sign_schnorr(Message::from_digest(hash.as_bytes())).as_ref().to_vec();
    signature.push(SIG_HASH_ALL.to_u8());
    signature
}

fn id() -> Hash {
    Hash::from_bytes([0xc0; 32])
}

fn point(byte: u8) -> TransactionOutpoint {
    TransactionOutpoint::new(Hash::from_bytes([byte; 32]), 0)
}

fn transition(before: &[u8]) -> Vec<u8> {
    blake2b_simd::Params::new().hash_length(32).hash(&[before, PROOF.as_slice()].concat()).as_bytes().to_vec()
}

fn sponsor_script() -> ScriptPublicKey {
    ScriptPublicKey::new(0, vec![OpTrue].into())
}

fn sponsor_utxo() -> UtxoEntry {
    UtxoEntry::new(2 * VERIFIER_VALUE, sponsor_script(), 0, false, None)
}

fn sponsor(context: TxContext<'_>, tag: u8) -> TxContext<'_> {
    context.input(point(tag), sponsor_utxo(), Vec::new(), 0)
}

fn prove(proof: [u8; 4], before_root: &[u8], result: bool) -> EntryCall<'static> {
    EntryCall::new("prove")
        .args(args![proof.to_vec()])
        .statement(DispatchStatement::new(vec![before_root.to_vec().into(), transition(before_root).into()], result))
}

fn redeem(sigscript: &[u8]) -> Vec<u8> {
    parse_script::<PopulatedTransaction<'_>, SigHashReusedValuesUnsync>(sigscript).last().unwrap().unwrap().get_data().to_vec()
}

fn verify_failure(result: Result<Transaction, BuilderError>, index: usize) {
    match result.unwrap_err() {
        BuilderError::InputScript { input_index, source } => {
            assert_eq!(input_index, index);
            assert_eq!(source, TxScriptError::VerifyError);
        }
        error => panic!("expected input {index} to fail in the VM: {error}"),
    }
}

#[derive(Clone, Copy)]
enum Handoff {
    Adjacent,
    Gap,
    TwoPairs,
}

struct Machine<'a> {
    builder: TxBuilder<'a>,
    owner: Keypair,
}

impl<'a> Machine<'a> {
    fn new(artifact: &'a Artifact) -> Self {
        let builder = TxBuilder::new(artifact).unwrap();
        Self { builder, owner: key(1) }
    }

    fn state(&self, root: &[u8]) -> BTreeMap<String, ArtifactValue> {
        state! { owner: self.owner.x_only_public_key().0.serialize().to_vec(), root: root.to_vec() }
    }

    fn prepare(&self, layout: Handoff, tag: u8, signer: &Keypair) -> Result<Transaction, BuilderError> {
        let source = self.state(&BEFORE);
        let ready = self.builder.covenant_utxo("Ready", source.clone(), MACHINE_VALUE, 0, false, Some(id())).unwrap();
        let prepare = || EntryCall::new("prepare").args_with(|tx, index| args![sign(tx, index, signer)]);
        let binding = CovenantBinding::new(0, id());
        let mut context = TxContext::new().actor_input("Ready", source.clone(), prepare(), point(tag), ready.clone(), 0).actor_output(
            "Pending",
            source.clone(),
            binding,
            MACHINE_VALUE,
        );
        if matches!(layout, Handoff::Gap) {
            context = context.output(sponsor_script(), None, 1);
        }
        context = context.actor_output("BigVerifier", state! {}, binding, VERIFIER_VALUE);
        if matches!(layout, Handoff::TwoPairs) {
            let second = CovenantBinding::new(1, id());
            context = context
                .actor_input("Ready", source.clone(), prepare(), TransactionOutpoint::new(point(tag).transaction_id, 1), ready, 0)
                .actor_output("Pending", source, second, MACHINE_VALUE)
                .actor_output("BigVerifier", state! {}, second, VERIFIER_VALUE);
        }
        self.builder.build(&sponsor(context, 0xf0))
    }

    fn pending<'s>(&self, context: TxContext<'s>, output: &CovenantOutput, signer: &'s Keypair) -> TxContext<'s> {
        let call = EntryCall::new("advance").args_with(|tx, index| args![sign(tx, index, signer), transition(&BEFORE)]);
        context.actor_input("Pending", self.state(&BEFORE), call, output.outpoint, output.utxo.clone(), 0)
    }

    fn finish(&self, context: TxContext<'_>, pending_index: u16) -> Result<Transaction, BuilderError> {
        self.builder.build(&context.actor_output(
            "Ready",
            self.state(&transition(&BEFORE)),
            CovenantBinding::new(pending_index, id()),
            MACHINE_VALUE,
        ))
    }
}

fn verifier<'a>(context: TxContext<'a>, output: &CovenantOutput, call: EntryCall<'a>) -> TxContext<'a> {
    context.actor_input("BigVerifier", state! {}, call, output.outpoint, output.utxo.clone(), 0)
}

#[test]
fn handoff_and_advance_keep_verifier_code_in_its_own_input() {
    let original = compile_example();
    let source = include_str!("../examples/p2sh/paired.ag");
    let enlarged = source.replace(
        "        // A toy transition relation",
        &format!("{}        // A toy transition relation", "        require(OpOutpointIndex(active) > 0);\n".repeat(1024)),
    );
    let enlarged = argent::compile_inline("paired-larger.ag", enlarged).unwrap();
    let measure = |artifact: &Artifact| {
        let machine = Machine::new(artifact);
        let handoff = machine.prepare(Handoff::Adjacent, 0x10, &machine.owner).unwrap();
        let pending = CovenantOutput::from_tx(&handoff, 0).unwrap();
        let service = CovenantOutput::from_tx(&handoff, 1).unwrap();
        assert_eq!(service.utxo.amount, VERIFIER_VALUE);

        // Unrelated inputs can appear before and between the covenant inputs.
        let context = machine.pending(sponsor(TxContext::new(), 0xe0), &pending, &machine.owner);
        let context = verifier(sponsor(context, 0xe1), &service, prove(PROOF, &BEFORE, true));
        let tx = machine.finish(context, 1).unwrap();
        assert_eq!(tx.inputs[1].previous_outpoint, pending.outpoint);
        assert_eq!(tx.inputs[3].previous_outpoint, service.outpoint);
        assert_eq!(
            tx.outputs[0].script_public_key,
            machine.builder.script_public_key_for_actor("Ready", machine.state(&transition(&BEFORE))).unwrap()
        );

        let verifier_redeem = redeem(&tx.inputs[3].signature_script);
        assert_eq!(pay_to_script_hash_script(&verifier_redeem), service.utxo.script_public_key);
        for (actor, entry, witness) in
            [("Ready", "prepare", &handoff.inputs[0].signature_script), ("Pending", "advance", &tx.inputs[1].signature_script)]
        {
            assert!(!witness.windows(verifier_redeem.len()).any(|bytes| bytes == verifier_redeem));
            assert!(!artifact.argent.actors[actor].entries[entry].hidden_params.iter().any(|param| {
                matches!(&param.subject, HiddenParamSubjectArtifact::Actor { actor } if actor == "BigVerifier")
                    && matches!(
                        param.purpose,
                        HiddenParamPurposeArtifact::TemplatePrefixBytes | HiddenParamPurposeArtifact::TemplateSuffixBytes
                    )
            }));
        }

        // The caller needs only the service's locking script and leading statement.
        let mut statement_only = tx.clone();
        let layout = artifact.argent.dispatch_methods[0].layout().unwrap();
        let frame_len = layout.push_header.len() + layout.statement_len;
        let entries = vec![sponsor_utxo(), pending.utxo, sponsor_utxo(), service.utxo];
        statement_only.inputs[3].signature_script.truncate(frame_len);
        execute_input_with_covenants(&statement_only, entries.clone(), 1).unwrap();
        statement_only.inputs[3].signature_script.pop();
        assert!(matches!(
            execute_input_with_covenants(&statement_only, entries, 1),
            Err(TxScriptError::OutOfBoundsSubstring(0, end, len)) if end == frame_len && len == frame_len - 1
        ));

        (verifier_redeem.len(), transaction_estimated_serialized_size(&handoff), tx.inputs[1].signature_script.len())
    };
    let (code, handoff, pending) = measure(&original);
    let (large_code, large_handoff, large_pending) = measure(&enlarged);
    assert!(large_code > code + 4096);
    assert_eq!(large_handoff, handoff);
    assert_eq!(large_pending, pending);
}

#[test]
fn owner_adjacency_and_statement_checks_execute_in_the_vm() {
    let artifact = compile_example();
    let machine = Machine::new(&artifact);
    let stranger = key(2);
    verify_failure(machine.prepare(Handoff::Adjacent, 0x10, &stranger), 0);
    verify_failure(machine.prepare(Handoff::Gap, 0x10, &machine.owner), 0);

    let handoff = machine.prepare(Handoff::Adjacent, 0x10, &machine.owner).unwrap();
    let pending = CovenantOutput::from_tx(&handoff, 0).unwrap();
    let service = CovenantOutput::from_tx(&handoff, 1).unwrap();
    let advance = |signer, call| machine.finish(verifier(machine.pending(TxContext::new(), &pending, signer), &service, call), 0);
    verify_failure(advance(&stranger, prove(PROOF, &BEFORE, true)), 0);

    let wrong_proof = [9; 4];
    verify_failure(advance(&machine.owner, prove(wrong_proof, &BEFORE, false)), 0);
    verify_failure(advance(&machine.owner, prove(wrong_proof, &BEFORE, true)), 1);
    verify_failure(advance(&machine.owner, prove(PROOF, &[9; 32], true)), 0);
}

#[test]
fn both_inputs_require_their_original_outpoint_pair() {
    let artifact = compile_example();
    let machine = Machine::new(&artifact);
    let handoff = machine.prepare(Handoff::TwoPairs, 0x10, &machine.owner).unwrap();
    let other_handoff = machine.prepare(Handoff::Adjacent, 0x20, &machine.owner).unwrap();
    let pending = CovenantOutput::from_tx(&handoff, 0).unwrap();
    let service = CovenantOutput::from_tx(&handoff, 1).unwrap();
    let same_origin = CovenantOutput::from_tx(&handoff, 3).unwrap();
    let other_origin = CovenantOutput::from_tx(&other_handoff, 1).unwrap();
    assert_eq!(same_origin.outpoint.transaction_id, service.outpoint.transaction_id);
    assert_ne!(same_origin.outpoint.index, service.outpoint.index);
    assert_ne!(other_origin.outpoint.transaction_id, service.outpoint.transaction_id);
    assert_eq!(other_origin.outpoint.index, service.outpoint.index);
    let consume = |context| machine.pending(context, &pending, &machine.owner);
    let provide = |context, service| verifier(context, service, prove(PROOF, &BEFORE, true));
    let valid = machine.finish(provide(consume(TxContext::new()), &service), 0).unwrap();

    for substitute in [&other_origin, &same_origin] {
        assert_eq!(substitute.utxo.covenant_id, service.utxo.covenant_id);
        assert_eq!(substitute.utxo.script_public_key, service.utxo.script_public_key);
        verify_failure(machine.finish(provide(consume(TxContext::new()), substitute), 0), 0);

        // Run the verifier independently since the builder stops at the first failed input.
        let mut wrong_pair = valid.clone();
        wrong_pair.inputs[1].previous_outpoint = substitute.outpoint;
        wrong_pair.finalize();
        assert_eq!(
            execute_input_with_covenants(&wrong_pair, vec![pending.utxo.clone(), substitute.utxo.clone()], 1),
            Err(TxScriptError::VerifyError)
        );
    }

    verify_failure(machine.finish(consume(provide(TxContext::new(), &service)), 1), 0);
    verify_failure(machine.finish(consume(TxContext::new()), 0), 0);
    verify_failure(machine.builder.build(&provide(TxContext::new(), &service)), 0);
}
