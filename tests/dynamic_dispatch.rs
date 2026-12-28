use argent::artifact::{
    Artifact, ArtifactValue,
    dispatch::{DispatchBus, DispatchError, DispatchStatement},
};
use argent::builder::{ArtifactBundle, BuilderError, EntryCall, TxBuilder, TxContext, args, execute_input_with_covenants, state};
use kaspa_consensus_core::{
    Hash,
    tx::{CovenantBinding, Transaction, TransactionOutpoint, UtxoEntry},
};
use kaspa_txscript::{parse_script, pay_to_script_hash_script, script_builder::ScriptBuilder};

fn example(name: &str) -> Artifact {
    let dir = tempfile::tempdir().unwrap();
    argent::build_file(format!("examples/dispatch/{name}.ag"), dir.path()).unwrap();
    let artifact: Artifact = serde_json::from_slice(&std::fs::read(dir.path().join("artifact.json")).unwrap()).unwrap();
    artifact.check_consistency().unwrap();
    for actor in artifact.argent.actors.keys() {
        let file = format!("sil/{actor}.sil");
        let generated = std::fs::read_to_string(dir.path().join(&file)).unwrap();
        let pinned = std::fs::read_to_string(std::path::Path::new("examples/dispatch").join(&file)).unwrap();
        assert_eq!(generated, pinned, "stale dispatch example: {file}");
    }
    artifact
}

fn id(byte: u8) -> Hash {
    Hash::from_bytes([byte; 32])
}

fn point(byte: u8) -> TransactionOutpoint {
    TransactionOutpoint::new(id(byte), 0)
}

fn assert_input_failure(result: Result<Transaction, BuilderError>, index: usize) {
    assert!(matches!(result, Err(BuilderError::InputScript { input_index, .. }) if input_index == index), "{result:?}");
}

fn all_inputs(tx: &Transaction, entries: &[UtxoEntry]) {
    for index in 0..entries.len() {
        execute_input_with_covenants(tx, entries.to_vec(), index).unwrap_or_else(|error| panic!("input {index}: {error}"));
    }
}

fn replace_bus(tx: &Transaction, index: usize, original_len: usize, push: &[u8]) -> Transaction {
    let mut tx = tx.clone();
    let script = &mut tx.inputs[index].signature_script;
    script.splice(..original_len, push.iter().copied());
    tx
}

fn push(bytes: &[u8]) -> Vec<u8> {
    ScriptBuilder::new().add_data(bytes).unwrap().drain()
}

#[test]
fn fee_policies_share_one_caller_and_bind_the_leading_push() {
    let pair = example("pair");
    let flat = example("flat");
    let imbalance = example("imbalance");
    assert_eq!(pair.argent.dispatch_methods, flat.argent.dispatch_methods);
    assert_eq!(pair.argent.dispatch_methods, imbalance.argent.dispatch_methods);
    assert_eq!(pair.argent.actors["Pair"].entries["swap"].dispatch_bus, None);
    assert!(flat.argent.actors.values().all(|actor| actor.entries.values().all(|entry| entry.dispatch_bus.is_some())));

    let bundle = ArtifactBundle::new(&pair).unwrap().with_artifact(&flat).unwrap().with_artifact(&imbalance).unwrap();
    let builder = TxBuilder::from_bundle(&bundle).unwrap();
    let reserves = state! { a: 1_000, b: -500 };
    let quote = |fee| DispatchStatement::new(vec![ArtifactValue::Object(reserves.clone()), true.into(), 100.into()], fee);
    let call = |amount| EntryCall::new("swap").args(args![reserves.clone(), true, amount]);
    let flat_state = state! { bps: 30 };
    let different_state = state! { volatility_bps: 38, minimum_amount: 50 };
    let pair_state = |provider| state! { fees_id: provider, max_fee_bps: 40 };
    let pair_utxo = |provider| builder.covenant_utxo("Pair", pair_state(provider), 2_000, 0, false, Some(id(1))).unwrap();
    let flat_utxo = builder.covenant_utxo("flat_app::Flat", flat_state.clone(), 1_000, 0, false, Some(id(2))).unwrap();
    let imbalance_utxo =
        builder.covenant_utxo("imbalance_app::Imbalance", different_state.clone(), 1_000, 0, false, Some(id(3))).unwrap();

    let method = &flat.argent.dispatch_methods[0];
    let layout = method.layout().unwrap();
    let bus = method.encode(&quote(30)).unwrap();
    assert_eq!(layout.push_header, [65]);
    assert_eq!(
        layout.method_id.as_slice(),
        argent::codec::decode_hex("819b8ebf9699407741452634de31f029cf7e1ed0d44812fa692f83087b89b3e3").unwrap()
    );
    assert_eq!(
        &bus[32..],
        &[232, 3, 0, 0, 0, 0, 0, 0, 244, 1, 0, 0, 0, 0, 0, 128, 1, 100, 0, 0, 0, 0, 0, 0, 0, 30, 0, 0, 0, 0, 0, 0, 0]
    );

    for provider_first in [false, true] {
        let caller = |tx: TxContext<'static>| tx.actor_input("Pair", pair_state(id(2)), call(100), point(1), pair_utxo(id(2)), 0);
        let service = |tx: TxContext<'static>| {
            tx.actor_input(
                "flat_app::Flat",
                flat_state.clone(),
                EntryCall::new("settle").args_with(|_, _| args![7]).statement(quote(30)),
                point(2),
                flat_utxo.clone(),
                0,
            )
        };
        let (context, index, entries) = if provider_first {
            (caller(service(TxContext::new())), 0, vec![flat_utxo.clone(), pair_utxo(id(2))])
        } else {
            (service(caller(TxContext::new())), 1, vec![pair_utxo(id(2)), flat_utxo.clone()])
        };
        let tx = builder
            .build(&context.payload(b"foreign payload".to_vec()).actor_output(
                "flat_app::Flat",
                flat_state.clone(),
                CovenantBinding::new(index as u16, id(2)),
                1_000,
            ))
            .unwrap();
        all_inputs(&tx, &entries);
        assert_eq!(tx.payload, b"foreign payload");
        let frame = push(&bus);
        assert!(tx.inputs[index].signature_script.starts_with(&frame));
        assert_eq!(tx.inputs[index].signature_script[frame.len()], 0x57);
        let last = parse_script::<
            kaspa_consensus_core::tx::PopulatedTransaction,
            kaspa_consensus_core::hashing::sighash::SigHashReusedValuesUnsync,
        >(&tx.inputs[index].signature_script)
        .last()
        .unwrap()
        .unwrap();
        assert_eq!(pay_to_script_hash_script(last.get_data()), flat_utxo.script_public_key);

        let mut wrong_arg = bus.clone();
        wrong_arg[32] ^= 1;
        let mut wrong_method = bus.clone();
        wrong_method[0] ^= 1;
        let mut true_alias = bus.clone();
        true_alias[48] = 0x02;
        let mut negative_zero = bus.clone();
        negative_zero[layout.result_offset..].copy_from_slice(&[0, 0, 0, 0, 0, 0, 0, 0x80]);
        for (payload, reader) in [(&true_alias, index), (&negative_zero, 1 - index)] {
            let aliased = replace_bus(&tx, index, frame.len(), &push(payload));
            execute_input_with_covenants(&aliased, entries.clone(), reader).expect("reader accepts the native alias");
            assert!(execute_input_with_covenants(&aliased, entries.clone(), 1 - reader).is_err());
        }
        let mut second = bus.clone();
        second.extend(&bus);
        let mut noncanonical = vec![0x4c, bus.len() as u8];
        noncanonical.extend(&bus);
        for framed in [push(&wrong_arg), push(&wrong_method), push(&second), noncanonical, push(&bus[..bus.len() - 1]), vec![0]] {
            let malformed = replace_bus(&tx, index, frame.len(), &framed);
            assert!(execute_input_with_covenants(&malformed, entries.clone(), 1 - index).is_err());
        }
        for framed in [push(&wrong_method), push(&second), push(&bus[..bus.len() - 1]), vec![0]] {
            let malformed = replace_bus(&tx, index, frame.len(), &framed);
            assert!(execute_input_with_covenants(&malformed, entries.clone(), index).is_err());
        }
    }

    let variable = |answer, max_fee_bps, amount: i64| {
        let pair_state = state! { fees_id: id(3), max_fee_bps: max_fee_bps };
        let pair_utxo = builder.covenant_utxo("Pair", pair_state.clone(), 2_000, 0, false, Some(id(1))).unwrap();
        let statement = DispatchStatement::new(vec![reserves.clone().into(), true.into(), amount.into()], answer);
        builder.build(&TxContext::new().actor_input("Pair", pair_state, call(amount), point(1), pair_utxo, 0).actor_input(
            "imbalance_app::Imbalance",
            different_state.clone(),
            EntryCall::new("apply").args(args![2]).statement(statement),
            point(3),
            imbalance_utxo.clone(),
            0,
        ))
    };
    variable(45, 45, 100).unwrap();
    assert_input_failure(variable(45, 40, 100), 0);
    assert_input_failure(variable(30, 40, 100), 1);
    assert_input_failure(variable(40, 40, 0), 0);
    assert_input_failure(
        builder.build(&TxContext::new().actor_input("Pair", pair_state(id(2)), call(100), point(1), pair_utxo(id(2)), 0)),
        0,
    );

    for (entry, state, actor, input) in [
        ("admin", flat_state, "flat_app::Flat", flat_utxo),
        (
            "retire",
            state! { marker: 7 },
            "flat_app::Sibling",
            builder.covenant_utxo("flat_app::Sibling", state! { marker: 7 }, 1_000, 0, false, Some(id(2))).unwrap(),
        ),
    ] {
        let tx = builder
            .build(&TxContext::new().actor_input(
                actor,
                state.clone(),
                EntryCall::new(entry).args(args![7]),
                point(2),
                input.clone(),
                0,
            ))
            .unwrap();
        assert_eq!(&tx.inputs[0].signature_script[..2], &[0x00, 0x57]);
        let forged = replace_bus(&tx, 0, 1, &push(&bus));
        assert!(execute_input_with_covenants(&forged, vec![input.clone()], 0).is_err());
        let result = builder.build(
            &TxContext::new().actor_input("Pair", pair_state(id(2)), call(100), point(1), pair_utxo(id(2)), 0).actor_input(
                actor,
                state,
                EntryCall::new(entry).args(args![7]),
                point(2),
                input,
                0,
            ),
        );
        assert_input_failure(result, 0);
    }
    assert!(matches!(flat.argent.actors["Sibling"].entries["assist"].dispatch_bus, Some(DispatchBus::Empty)));
}

#[test]
fn service_abi_covers_leaders_and_delegates_with_hidden_suffixes() {
    let flat = example("flat");
    let builder = TxBuilder::new(&flat).unwrap();
    let marker = state! { marker: 7 };
    let entries =
        ["Coordinator", "Sibling"].map(|actor| builder.covenant_utxo(actor, marker.clone(), 1_000, 0, false, Some(id(7))).unwrap());
    let tx = builder
        .build(&TxContext::new().actor_input("Coordinator", marker.clone(), "retire", point(6), entries[0].clone(), 0).actor_input(
            "Sibling",
            marker,
            EntryCall::new("assist").args(args![7]),
            point(7),
            entries[1].clone(),
            0,
        ))
        .unwrap();
    all_inputs(&tx, &entries);
    assert_eq!(tx.inputs[0].signature_script[0], 0);
    assert_eq!(&tx.inputs[1].signature_script[..2], &[0, 0x57]);
    let delegate = &flat.argent.actors["Sibling"].entries["assist"];
    let sil_entry = flat.sil_abi.contract("Sibling").unwrap().entry("assist").unwrap();
    assert_eq!(delegate.authored_params(sil_entry).unwrap()[0].name, "check");
    assert_eq!(delegate.authored_start(), 1);
    assert_eq!(delegate.hidden_params.len(), 2);
    assert_eq!(sil_entry.params.len(), 4);

    // Same value, different raw first push. Both generated paths enforce the physical framing.
    for index in 0..2 {
        let tx = replace_bus(&tx, index, 1, &[0x4c, 0]);
        assert!(execute_input_with_covenants(&tx, entries.to_vec(), index).is_err());
    }

    let mut invalid = flat.clone();
    invalid.argent.actors.get_mut("Sibling").unwrap().entries.get_mut("assist").unwrap().dispatch_bus = None;
    assert!(invalid.check_structure_consistency().is_err());
    let mut invalid = flat.clone();
    invalid.sil_abi.contracts.get_mut("Sibling").unwrap().entries.get_mut("assist").unwrap().params.swap(0, 1);
    assert!(invalid.check_structure_consistency().is_err());
    let report = argent::inspect::inspect_artifact(&flat).unwrap();
    let assist = report
        .actors
        .iter()
        .find(|actor| actor.name == "Sibling")
        .unwrap()
        .entries
        .iter()
        .find(|entry| entry.name == "assist")
        .unwrap();
    assert_eq!(assist.arguments, ["check: int"]);
    assert_eq!(assist.generated_arguments[0], "gen__dispatch_bus: byte[] (empty dispatch bus, 1 serialized bytes)");
}

fn portable_inline(name: &str, source: &str) -> Artifact {
    let artifact = argent::compile_inline(name, source).unwrap();
    serde_json::from_slice(&serde_json::to_vec(&artifact).unwrap()).unwrap()
}

#[test]
fn serve_block_checks_the_result_and_preserves_assignments_to_entry_locals() {
    let artifact = portable_inline(
        "serve-block.ag",
        r#"
        state Reserves { int a; int b; }
        interface SwapFee { fn quote(Reserves reserves, bool a_to_b, int amount) -> int; }
        state FeeState { int base; }
        actor Provider owns FeeState implements SwapFee {
            entry quote(int after) emits none {
                int earlier = base;
                {
                    earlier = earlier + 1;
                }
                serve SwapFee::quote as |r, a_to_b, amount| => {
                    int x = r.a;
                    if (!a_to_b) { x = r.b; }
                    earlier = earlier + amount;
                    return x + earlier;
                };
                require(earlier == after);
            }
        }
        "#,
    );
    let builder = TxBuilder::new(&artifact).unwrap();
    let fee_state = state! { base: 7 };
    let utxo = builder.covenant_utxo("Provider", fee_state.clone(), 1_000, 0, false, Some(id(41))).unwrap();
    let compose = |a_to_b: bool, answer, after: i64| {
        let reserves = state! { a: 100, b: 200 };
        let statement = DispatchStatement::new(vec![reserves.into(), a_to_b.into(), 5.into()], answer);
        let entry = EntryCall::new("quote").args(args![after]).statement(statement);
        builder.build(&TxContext::new().actor_input("Provider", fee_state.clone(), entry, point(41), utxo.clone(), 0))
    };
    for (direction, answer) in [(true, 113), (false, 213)] {
        let tx = compose(direction, answer, 13).unwrap();
        all_inputs(&tx, std::slice::from_ref(&utxo));
        assert_input_failure(compose(direction, answer + 1, 13), 0);
        assert_input_failure(compose(direction, answer, 8), 0);
    }
}

#[test]
fn dispatch_condition_uses_the_selected_covenants_reply() {
    let artifact = portable_inline(
        "dispatch-condition.ag",
        r#"
        interface Gate { fn open(int ticket) -> bool; }
        state CallerState { cov_id peer; }
        state ProviderState { bool ready; }
        actor Caller owns CallerState {
            entry choose(int ticket, bool expected) emits none {
                if (Gate::open(peer, ticket)) { require(expected); }
                else { require(!expected); }
            }
            entry later(int ticket, bool expected) emits none {
                int current = ticket;
                current = current + 1;
                if (Gate::open(peer, current)) { require(expected); }
                else { require(!expected); }
            }
        }
        actor Provider owns ProviderState implements Gate {
            entry answer() emits none { serve Gate::open as |ticket| => ready && ticket > 0; }
        }
        "#,
    );
    let builder = TxBuilder::new(&artifact).unwrap();
    let caller = state! { peer: id(41) };
    let caller_utxo = builder.covenant_utxo("Caller", caller.clone(), 1_000, 0, false, Some(id(40))).unwrap();
    for ready in [false, true] {
        let provider = state! { ready: ready };
        let provider_utxo = builder.covenant_utxo("Provider", provider.clone(), 1_000, 0, false, Some(id(41))).unwrap();
        let compose = |entry: &str, ticket: i64, expected: bool, answer: bool| {
            let call = EntryCall::new(entry).args(args![6, expected]);
            let serve = EntryCall::new("answer").statement(DispatchStatement::new(vec![ticket.into()], answer));
            builder.build(
                &TxContext::new().actor_input("Caller", caller.clone(), call, point(40), caller_utxo.clone(), 0).actor_input(
                    "Provider",
                    provider.clone(),
                    serve,
                    point(41),
                    provider_utxo.clone(),
                    0,
                ),
            )
        };
        for (entry, ticket) in [("choose", 6), ("later", 7)] {
            all_inputs(&compose(entry, ticket, ready, ready).unwrap(), &[caller_utxo.clone(), provider_utxo.clone()]);
            assert_input_failure(compose(entry, ticket, !ready, ready), 0);
            assert_input_failure(compose(entry, ticket, !ready, !ready), 1);
        }
        // The provider accepts either positive ticket. Only the caller can reject the stale argument.
        assert_input_failure(compose("later", 6, ready, ready), 0);
    }
}

#[test]
fn dispatch_in_entries_follows_branches_and_short_circuits() {
    let artifact = portable_inline(
        "dispatch-scope.ag",
        r#"
        interface Gate { fn open() -> bool; }
        state CallerState { cov_id peer; }
        state ProviderState { bool ready; }
        actor Provider owns ProviderState implements Gate {
            entry answer() emits none { serve Gate::open as || => ready; }
        }
        fn passthrough(bool value) -> bool { return value; }
        fn plain_check() -> bool {
            require(false);
            return true;
        }
        actor Caller owns CallerState {
            entry branch(bool run) emits none {
                if (run) { require(Gate::open(peer)); }
            }
            entry either(bool skip) emits none { require(skip || passthrough(Gate::open(peer))); }
            entry eager() emits none { require(true || plain_check()); }
            entry both(bool run) emits none { bool opened = run && Gate::open(peer); require(opened == run); }
        }
        "#,
    );
    let builder = TxBuilder::new(&artifact).unwrap();
    let caller = state! { peer: id(41) };
    let utxo = builder.covenant_utxo("Caller", caller.clone(), 1_000, 0, false, Some(id(40))).unwrap();
    let provider = state! { ready: true };
    let provider_utxo = builder.covenant_utxo("Provider", provider.clone(), 1_000, 0, false, Some(id(41))).unwrap();
    let spend = |entry| TxContext::new().actor_input("Caller", caller.clone(), entry, point(40), utxo.clone(), 0);
    // Ordinary Sil expressions keep their existing evaluation rules.
    assert_input_failure(builder.build(&spend(EntryCall::new("eager"))), 0);
    for (name, skip) in [("branch", false), ("either", true), ("both", false)] {
        let skipped = builder.build(&spend(EntryCall::new(name).args(args![skip]))).unwrap();
        all_inputs(&skipped, std::slice::from_ref(&utxo));
        let required = || spend(EntryCall::new(name).args(args![!skip]));
        assert_input_failure(builder.build(&required()), 0);
        let tx = builder
            .build(&required().actor_input(
                "Provider",
                provider.clone(),
                EntryCall::new("answer").statement(DispatchStatement::new(vec![], true)),
                point(41),
                provider_utxo.clone(),
                0,
            ))
            .unwrap();
        all_inputs(&tx, &[utxo.clone(), provider_utxo.clone()]);
    }
}

#[test]
fn dispatch_preserves_scalar_bytes_through_both_scripts() {
    let artifact = portable_inline(
        "dispatch-bytes.ag",
        r#"
        interface ByteEcho { fn echo(byte arg) -> byte; }
        interface Unused { fn check() -> bool; }
        interface UnusedInvalidLayout { fn check(byte[] arg) -> bool; }
        state ProviderState { int marker; }
        state CallerState { cov_id provider; }
        actor Provider owns ProviderState implements ByteEcho {
            entry echo() emits none { serve ByteEcho::echo as |arg| => arg; }
        }
        actor Caller owns CallerState {
            entry check(byte arg) emits none {
                byte result = ByteEcho::echo(provider, arg);
                require(result == arg);
            }
        }
        app ByteDispatch { actor Caller; actor Provider; }
        "#,
    );
    let builder = TxBuilder::new(&artifact).unwrap();
    let caller = state! { provider: id(52) };
    let provider = state! { marker: 1 };
    let caller_utxo = builder.covenant_utxo("Caller", caller.clone(), 1_000, 0, false, Some(id(51))).unwrap();
    let provider_utxo = builder.covenant_utxo("Provider", provider.clone(), 1_000, 0, false, Some(id(52))).unwrap();
    let entries = [caller_utxo, provider_utxo];
    let [method] = artifact.argent.dispatch_methods.as_slice() else { panic!("only the used interface should be emitted") };
    let layout = method.layout().unwrap();
    for value in [0x00u8, 0x01, 0x7f, 0x80, 0xff] {
        let statement = DispatchStatement::new(vec![value.into()], value);
        let payload = method.encode(&statement).unwrap();
        assert_eq!(&payload[layout.method_id.len()..], &[value, value]);
        let tx = builder
            .build(
                &TxContext::new()
                    .actor_input(
                        "Caller",
                        caller.clone(),
                        EntryCall::new("check").args(args![value]),
                        point(51),
                        entries[0].clone(),
                        0,
                    )
                    .actor_input(
                        "Provider",
                        provider.clone(),
                        EntryCall::new("echo").statement(statement),
                        point(52),
                        entries[1].clone(),
                        0,
                    ),
            )
            .unwrap_or_else(|error| panic!("byte {value:02x}: {error}"));
        all_inputs(&tx, &entries);
        let frame = push(&payload);
        assert!(tx.inputs[1].signature_script.starts_with(&frame));

        for offset in [layout.method_id.len(), layout.result_offset] {
            let mut changed = payload.clone();
            changed[offset] ^= 0x80;
            let tx = replace_bus(&tx, 1, frame.len(), &push(&changed));
            for input_index in 0..entries.len() {
                assert!(
                    execute_input_with_covenants(&tx, entries.to_vec(), input_index).is_err(),
                    "byte {value:02x}, offset {offset}, input {input_index}"
                );
            }
        }
    }
}

#[test]
fn dispatch_reads_native_bool_and_int_aliases() {
    let artifact = portable_inline(
        "dispatch-aliases.ag",
        r#"
        state Value { bool flag; int amount; }
        interface Echo { fn echo(Value value) -> Value; }
        state CallerState { cov_id peer; }
        actor Provider owns Value implements Echo {
            entry answer() emits none { serve Echo::echo as |value| => value; }
        }
        actor Caller owns CallerState {
            entry check(bool expected) emits none {
                Value result = Echo::echo(peer, Value { flag: expected, amount: 0 });
                require(result.flag == expected);
                require(result.amount == 0);
            }
        }
        app Aliases { actor Caller; actor Provider; }
        "#,
    );
    let builder = TxBuilder::new(&artifact).unwrap();
    let caller = state! { peer: id(52) };
    let provider = state! { flag: false, amount: 0 };
    let entries = vec![
        builder.covenant_utxo("Caller", caller.clone(), 1_000, 0, false, Some(id(51))).unwrap(),
        builder.covenant_utxo("Provider", provider.clone(), 1_000, 0, false, Some(id(52))).unwrap(),
    ];
    let method = &artifact.argent.dispatch_methods[0];
    let layout = method.layout().unwrap();
    for expected in [false, true] {
        let value = ArtifactValue::Object(state! { flag: expected, amount: 0 });
        let statement = DispatchStatement::new(vec![value.clone()], value);
        let payload = method.encode(&statement).unwrap();
        let frame = push(&payload);
        let tx = builder
            .build(
                &TxContext::new()
                    .actor_input(
                        "Caller",
                        caller.clone(),
                        EntryCall::new("check").args(args![expected]),
                        point(51),
                        entries[0].clone(),
                        0,
                    )
                    .actor_input(
                        "Provider",
                        provider.clone(),
                        EntryCall::new("answer").statement(statement),
                        point(52),
                        entries[1].clone(),
                        0,
                    ),
            )
            .unwrap();
        assert!(tx.inputs[1].signature_script.starts_with(&frame));

        for (start, reader) in [(layout.method_id.len(), 1), (layout.result_offset, 0)] {
            // The final byte of the eight-byte amount carries its sign.
            for (byte_offset, byte, accepted) in [(0, 0x02, expected), (0, 0x80, !expected), (8, 0x80, true)] {
                let offset = start + byte_offset;
                let mut changed = payload.clone();
                changed[offset] = byte;
                let tx = replace_bus(&tx, 1, frame.len(), &push(&changed));
                for (input, succeeds) in [(reader, accepted), (1 - reader, false)] {
                    let result = execute_input_with_covenants(&tx, entries.clone(), input);
                    assert_eq!(
                        result.is_ok(),
                        succeeds,
                        "flag {expected}, offset {offset}, byte {byte:#04x}, input {input}: {result:?}"
                    );
                }
            }
        }
    }
}

#[test]
fn synthetic_receipt_is_shared_by_independent_callers() {
    let receipt = example("receipt");
    let log = example("output_log");
    let observer = portable_inline(
        "observer.ag",
        r#"
        interface CairoOutput { fn verify(byte[5] program, byte[32] claim) -> bool; }
        interface OtherOutput { fn verify(byte[5] program, byte[32] claim) -> bool; }
        state ObserverState { cov_id receipt; }
        actor Observer owns ObserverState {
            entry read(byte[32] expected) emits none { require(CairoOutput::verify(receipt, "cairo", expected)); }
            entry wrong(byte[32] expected) emits none { require(OtherOutput::verify(receipt, "cairo", expected)); }
        }
        app ObserverApp { actor Observer; }
    "#,
    );
    let bundle = ArtifactBundle::new(&log).unwrap().with_artifact(&receipt).unwrap().with_artifact(&observer).unwrap();
    let builder = TxBuilder::from_bundle(&bundle).unwrap();
    let digest = vec![0x67; 32];
    let log_state = state! { zk_service: id(13) };
    let observer_state = state! { receipt: id(13) };
    let receipt_state = state! { target: id(10), output_digest: digest.clone() };
    let log_utxo = builder.covenant_utxo("OutputLog", log_state.clone(), 2_000, 0, false, Some(id(10))).unwrap();
    let observer_utxo =
        builder.covenant_utxo("observer_app::Observer", observer_state.clone(), 2_000, 0, false, Some(id(11))).unwrap();
    let receipt_utxo = builder.covenant_utxo("receipt_app::Receipt", receipt_state.clone(), 2_000, 0, false, Some(id(13))).unwrap();
    let statement = |digest: Vec<u8>| DispatchStatement::new(vec![b"cairo".to_vec().into(), digest.into()], true);
    let method = &receipt.argent.dispatch_methods[0];
    assert_eq!(log.argent.dispatch_methods, receipt.argent.dispatch_methods);
    let mut frame = vec![70];
    frame.extend(method.layout().unwrap().method_id);
    frame.extend(b"cairo");
    frame.extend(&digest);
    frame.push(1);
    assert_eq!(frame, push(&method.encode(&statement(digest.clone())).unwrap()));

    let apply = |digest: Vec<u8>| EntryCall::new("redeem").statement(statement(digest));
    let context = |answer: Vec<u8>| {
        TxContext::new()
            .actor_input(
                "OutputLog",
                log_state.clone(),
                EntryCall::new("record").args(args![answer.clone()]),
                point(10),
                log_utxo.clone(),
                0,
            )
            .actor_input("receipt_app::Receipt", receipt_state.clone(), apply(answer), point(13), receipt_utxo.clone(), 0)
    };
    let baseline = builder.build(&context(digest.clone())).unwrap();
    all_inputs(&baseline, &[log_utxo.clone(), receipt_utxo.clone()]);
    assert!(baseline.inputs[1].signature_script.starts_with(&frame));
    let with_payload = builder.build(&context(digest.clone()).payload(b"unrelated proof data".to_vec())).unwrap();
    assert_eq!(with_payload.payload, b"unrelated proof data");
    assert!(with_payload.inputs[1].signature_script.starts_with(&frame));
    all_inputs(&with_payload, &[log_utxo.clone(), receipt_utxo.clone()]);
    assert_input_failure(builder.build(&context(vec![0x68; 32])), 1);

    let share = |entry, expected| {
        builder.build(&context(digest.clone()).actor_input(
            "observer_app::Observer",
            observer_state.clone(),
            EntryCall::new(entry).args(args![expected]),
            point(11),
            observer_utxo.clone(),
            0,
        ))
    };
    let shared = share("read", digest.clone()).unwrap();
    all_inputs(&shared, &[log_utxo.clone(), receipt_utxo.clone(), observer_utxo.clone()]);
    assert_input_failure(share("read", vec![0x68; 32]), 2);
    assert_input_failure(share("wrong", digest.clone()), 2);

    let missing_target = builder.build(
        &TxContext::new()
            .actor_input(
                "observer_app::Observer",
                observer_state,
                EntryCall::new("read").args(args![digest.clone()]),
                point(11),
                observer_utxo,
                0,
            )
            .actor_input("receipt_app::Receipt", receipt_state.clone(), apply(digest.clone()), point(13), receipt_utxo.clone(), 0),
    );
    assert_input_failure(missing_target, 1);

    for (call, message) in [
        (EntryCall::new("redeem"), "requires a dispatch statement"),
        (apply(digest.clone()).statement(statement(digest.clone())), "more than one dispatch statement"),
        (
            EntryCall::new("redeem").statement(DispatchStatement::new(vec![5.into(), digest.clone().into()], true)),
            "does not match fixed schema",
        ),
    ] {
        let result = builder.build(&TxContext::new().actor_input(
            "receipt_app::Receipt",
            receipt_state.clone(),
            call,
            point(13),
            receipt_utxo.clone(),
            0,
        ));
        assert!(result.unwrap_err().to_string().contains(message));
    }
    let unexpected = builder.build(&TxContext::new().actor_input(
        "OutputLog",
        log_state,
        EntryCall::new("record").args(args![digest.clone()]).statement(statement(digest)),
        point(10),
        log_utxo.clone(),
        0,
    ));
    assert!(unexpected.unwrap_err().to_string().contains("does not accept a dispatch statement"));

    let units = script_units(&baseline, vec![log_utxo, receipt_utxo]);
    println!(
        "receipt co-spend: {} estimated bytes, {} script units (caller {}, receipt {})",
        kaspa_consensus_core::mass::transaction_estimated_serialized_size(&baseline),
        units.iter().sum::<u64>(),
        units[0],
        units[1]
    );
}

fn script_units(tx: &Transaction, entries: Vec<UtxoEntry>) -> Vec<u64> {
    use kaspa_consensus_core::{hashing::sighash::SigHashReusedValuesUnsync, mass::ScriptUnits, tx::PopulatedTransaction};
    use kaspa_txscript::{EngineCtx, TxScriptEngine, caches::Cache, covenants::CovenantsContext};
    let populated = PopulatedTransaction::new(tx, entries.clone());
    let covenants = CovenantsContext::from_tx(&populated).unwrap();
    let reused = SigHashReusedValuesUnsync::new();
    let cache = Cache::new(100);
    tx.inputs
        .iter()
        .zip(&entries)
        .enumerate()
        .map(|(index, (input, utxo))| {
            let mut vm = TxScriptEngine::from_transaction_input_with_script_units_limit(
                &populated,
                input,
                index,
                utxo,
                EngineCtx::new(&cache).with_reused(&reused).with_covenants_ctx(&covenants),
                argent::builder::covenant_engine_flags(),
                ScriptUnits(u64::MAX),
            );
            vm.execute().unwrap();
            vm.used_script_units().0
        })
        .collect()
}

#[test]
fn fixed_framing_thresholds_false_answers_and_leader_input_resolution() {
    let widths = [75, 76, 255, 256, 65_535, 65_536];
    let mut interface = "interface Probe {".to_string();
    let mut verifier = "actor Verify owns Marker implements Probe {".to_string();
    let mut caller = "actor Caller owns Peer {".to_string();
    for (slot, width) in widths.into_iter().enumerate() {
        let n = width - 33;
        interface.push_str(&format!("fn m{slot}(byte[{n}] raw) -> bool;"));
        verifier.push_str(&format!(
            "entry e{slot}(byte[] noise) emits none {{
            require(noise.length >= 0);
            serve Probe::m{slot} as |raw| => false;
        }}"
        ));
        caller.push_str(&format!(
            "entry e{slot}(byte[{n}] raw, bool check) emits none {{
            require(!check || !Probe::m{slot}(peer, raw));
        }}"
        ));
    }
    interface.push('}');
    verifier.push('}');
    caller.push('}');
    let provider = portable_inline(
        "probe-provider.ag",
        &format!("{interface} state Marker {{ int n; }} {verifier} app Provider {{ actor Verify; }}"),
    );
    let consumer = portable_inline(
        "probe-consumer.ag",
        &format!("{interface} state Peer {{ cov_id peer; }} {caller} app Consumer {{ actor Caller; }}"),
    );
    let bundle = ArtifactBundle::new(&consumer).unwrap().with_artifact(&provider).unwrap();
    let builder = TxBuilder::from_bundle(&bundle).unwrap();
    let provider_state = state! { n: 1 };
    let provider_utxo = builder.covenant_utxo("provider::Verify", provider_state.clone(), 1_000, 0, false, Some(id(21))).unwrap();
    let caller_state = state! { peer: id(21) };
    let caller_utxo = builder.covenant_utxo("Caller", caller_state.clone(), 1_000, 0, false, Some(id(22))).unwrap();
    let untrusted_utxo = UtxoEntry { covenant_id: Some(id(23)), ..provider_utxo.clone() };

    for (slot, (width, header)) in widths
        .into_iter()
        .zip([&[75][..], &[0x4c, 76], &[0x4c, 255], &[0x4d, 0, 1], &[0x4d, 255, 255], &[0x4e, 0, 0, 1, 0]])
        .enumerate()
    {
        let method = provider.argent.dispatch_methods.iter().find(|method| method.method == format!("m{slot}")).unwrap();
        let layout = method.layout().unwrap();
        assert_eq!(layout.push_header, header);
        assert_eq!(layout.statement_len, width);
        let raw = vec![0xef; width - 33];
        let entry = format!("e{slot}");
        let serve = |answer, noise| {
            EntryCall::new(entry.clone()).args(args![noise]).statement(DispatchStatement::new(vec![raw.clone().into()], answer))
        };
        let build = |answer, noise, input| {
            builder.build(
                &TxContext::new()
                    .actor_input(
                        "Caller",
                        caller_state.clone(),
                        EntryCall::new(entry.clone()).args(args![raw.clone(), true]),
                        point(22),
                        caller_utxo.clone(),
                        0,
                    )
                    .actor_input("provider::Verify", provider_state.clone(), serve(answer, noise), point(21), input, 0),
            )
        };
        let tx = build(false, vec![], provider_utxo.clone()).unwrap();
        let mut payload = method.encode(&DispatchStatement::new(vec![raw.clone().into()], false)).unwrap();
        let frame = push(&payload);
        assert_eq!(&tx.inputs[1].signature_script[..frame.len()], &frame);
        let entries = vec![caller_utxo.clone(), provider_utxo.clone()];
        all_inputs(&tx, &entries);

        for arg_len in [raw.len() - 1, raw.len() + 1] {
            let arg = vec![0xef; arg_len];
            let statement = DispatchStatement::new(vec![arg.clone().into()], false);
            assert!(matches!(method.encode(&statement), Err(DispatchError::Value(_))), "width {width}, argument length {arg_len}");

            // Bypass the encoder and use a canonical push for the wrong-sized argument.
            let mut malformed = layout.method_id.to_vec();
            malformed.extend(arg);
            malformed.push(0); // false
            let invalid = replace_bus(&tx, 1, frame.len(), &push(&malformed));
            for index in 0..entries.len() {
                assert!(
                    execute_input_with_covenants(&invalid, entries.clone(), index).is_err(),
                    "input {index} accepted {} bytes, expected {width}",
                    malformed.len()
                );
            }
        }

        if slot == 0 {
            assert_input_failure(build(true, vec![], provider_utxo.clone()), 0);
            assert_input_failure(build(false, vec![], untrusted_utxo.clone()), 0);

            *payload.last_mut().unwrap() = 0x80;
            let aliased = replace_bus(&tx, 1, frame.len(), &push(&payload));
            execute_input_with_covenants(&aliased, entries.clone(), 0).expect("caller reads 0x80 as false");
            assert!(execute_input_with_covenants(&aliased, entries, 1).is_err());

            let mut two_services = tx.clone();
            let mut input = tx.inputs[1].clone();
            input.previous_outpoint = point(24);
            two_services.inputs.push(input);
            let two_same_ids = vec![caller_utxo.clone(), provider_utxo.clone(), provider_utxo.clone()];
            execute_input_with_covenants(&two_services, two_same_ids.clone(), 0).expect("caller reads the first provider");
            execute_input_with_covenants(&two_services, two_same_ids.clone(), 1).expect("first provider may serve");
            assert!(execute_input_with_covenants(&two_services, two_same_ids.clone(), 2).is_err());
            let invalid_leader = replace_bus(&two_services, 1, frame.len(), &[0]);
            assert!(execute_input_with_covenants(&invalid_leader, two_same_ids, 0).is_err());
            all_inputs(&two_services, &[caller_utxo.clone(), provider_utxo.clone(), untrusted_utxo.clone()]);

            let too_large = build(false, vec![1; silverscript_abi::MAX_SIGNATURE_SCRIPT_LEN - width], provider_utxo.clone());
            assert!(too_large.is_err());
        }
    }
}

#[test]
fn rejects_invalid_dispatch_source_at_compile_time() {
    let compile = |source| argent::compile_inline("invalid-dispatch.ag", source);
    let interface = "interface Quote { fn get(int input) -> bool; }";
    let serve = "serve Quote::get as |value| => value == 1;";
    let actor = |body: &str| {
        format!("{interface} state S {{ int n; }} actor A owns S implements Quote {{ entry e() emits none {{ {body} }} }}")
    };
    let caller = |body: &str| format!("{interface} state S {{ cov_id id; }} actor A owns S {{ entry e() emits none {{ {body} }} }}");
    for (source, message) in [
        (actor(&format!("{serve} {serve}")), "only one serve"),
        (actor(&format!("return; {serve}")), "must serve unconditionally"),
        (actor(&format!("for (i, 0, 1, 1) {{ {serve} }}")), "unconditional"),
        (actor(&format!("if (n > 0) {{ {serve} }}")), "unconditional"),
        (actor(&format!("if (n > 0) {serve}")), "unconditional"),
        (actor("serve Quote::get as || => true;"), "serve `Quote::get` expects 1 binders"),
        (actor("serve Quote::get as |argument| => argument;"), "serve result expects"),
        (actor("require(n > 0);"), "has no serve"),
        (actor(serve).replace(" implements Quote", ""), "must implement `Quote`"),
        (caller("require(Quote::other(id, 1));"), "unknown method"),
        (caller("require(id.get(1));"), "unsupported method call `get`"),
        (caller("require(Quote::get(1, 1));"), "dispatch covenant ID argument"),
        (caller("require(Quote::get(id, true));"), "expects `int`, got `bool`"),
        (caller("require(Quote::get(id));"), "covenant ID"),
        (caller("require(Quote::get());"), "covenant ID"),
        (caller("(bool answer) = Quote::get(id, 1);"), "bind the dispatch result to a local before destructuring"),
        ("interface Quote { fn get(byte[] bytes) -> bool; }".into(), "fixed-layout"),
        ("interface Quote { fn get(int a, byte[] bytes) -> bool; }".into(), "fixed-layout"),
        ("interface Quote { fn get(int a) -> byte[]; }".into(), "fixed-layout"),
        (
            "state Inner { byte[] data; } state Outer { Inner nested; } interface Quote { fn get(Outer data) -> bool; }".into(),
            "field `data`",
        ),
        ("interface Quote { fn get(byte[1000000] data) -> bool; }".into(), "script size limit"),
    ] {
        let error = compile(source).unwrap_err();
        assert!(error.message.contains(message), "expected {message:?}, got {error}");
        assert!(error.location.is_some() || error.message.contains("actor `A`"), "{error}");
    }

    let error = compile(format!(
        "{interface} state S {{ int n; }}
        actor Leader owns S {{ entry retire() consumes {{ partner: A }} emits none {{}} }}
        actor A owns S implements Quote {{
            delegate answer() consumes {{ leader: Leader }} {{ {serve} }}
        }}"
    ))
    .unwrap_err();
    assert!(error.message.contains("a delegate cannot `serve Quote::get`"), "{error}");
    assert!(error.location.is_some(), "{error}");

    let error = compile(
        "state Inner { int n; } state Reply { Inner nested; }
        interface Quote { fn get() -> Reply; } state S { cov_id peer; }
        actor A owns S { entry fingerprint() emits none { require(digest(Quote::get(peer)) == digest(Quote::get(peer))); } }"
            .into(),
    )
    .unwrap_err();
    assert!(error.message.contains("A::fingerprint") && error.message.contains("cannot lower authored state digest"), "{error}");
}

#[test]
fn dispatch_calls_must_use_their_result_and_match_argument_types() {
    for (body, expected) in [
        ("Gate::check(peer, true);", &["dispatch", "result"][..]),
        ("for (i, 0, 1, 1) { require(Gate::check(peer, i)); }", &["dispatch argument", "expects `bool`, got `int`"]),
    ] {
        let source = format!(
            "interface Gate {{ fn check(bool ready) -> bool; }}
             state S {{ cov_id peer; }}
             actor A owns S {{ entry check() emits none {{ {body} }} }}"
        );
        let error = argent::compile_inline("dispatch-argument.ag", &source).unwrap_err();
        assert!(expected.iter().all(|part| error.message.contains(part)), "{body}: {error}");
        assert!(error.location.is_some(), "{error}");
    }
}

#[test]
fn dispatch_identifiers_use_reserved_name_rules() {
    for (case, source, reserved) in [
        ("interface", "interface self { fn check() -> bool; }", "self"),
        ("method", "interface Gate { fn tx() -> bool; }", "tx"),
        ("parameter", "interface Gate { fn check(bool gen__ready) -> bool; }", "gen__ready"),
        (
            "serve binder",
            "interface Gate { fn check(bool ready) -> bool; }
             state S { int n; }
             actor A owns S implements Gate { entry e() emits none { serve Gate::check as |self| => self; } }",
            "self",
        ),
    ] {
        let error = argent::compile_inline("dispatch-reserved.ag", source).unwrap_err();
        assert!(error.message.contains("reserved") && error.message.contains(reserved), "{case}: {error}");
    }
}

#[test]
fn dispatch_calls_are_rejected_in_helpers_and_constants() {
    for (case, declarations, actor_helper, condition) in [
        ("global function", "fn helper(cov_id target) -> bool { return Gate::open(target); }", "", "helper(peer)"),
        ("actor function", "", "fn helper() -> bool { return Gate::open(peer); }", "helper()"),
        (
            "constant",
            "const bool READY = Gate::open(byte[32](0x0101010101010101010101010101010101010101010101010101010101010101) as cov_id);",
            "",
            "READY",
        ),
    ] {
        let source = format!(
            "interface Gate {{ fn open() -> bool; }}
             {declarations}
             state S {{ cov_id peer; }}
             actor A owns S {{ {actor_helper} entry e() emits none {{ require({condition}); }} }}"
        );
        let error = argent::compile_inline("dispatch-entry-only.ag", &source).unwrap_err();
        assert!(
            error.message.contains("Gate::open") && error.message.contains("only allowed inside an entry body"),
            "{case}: {error}"
        );
        assert!(error.location.is_some(), "{error}");
    }
}

#[test]
fn dispatch_result_drives_a_successor_while_serving_and_observing() {
    let artifact = portable_inline(
        "dispatch-successor.ag",
        r#"
        state Quote { int amount; bool approved; }
        interface Pricing { fn quote() -> Quote; }
        interface Gate { fn open(Quote expected) -> bool; }
        state CallerState { cov_id pricing_id; }
        actor Provider owns Quote implements Pricing {
            entry read() emits none { serve Pricing::quote as || => state(self); }
        }
        actor Finished owns Quote { entry close() emits none {} }
        actor Caller owns CallerState implements Gate {
            entry combined(bool direct)
            consumes { optional_peer: Provider[0..=1] }
            observes pricing by self.pricing_id { inputs { provider: Provider, } }
            emits next: Finished {
                Quote reply = Pricing::quote(pricing.inputs.provider.cov_id);
                require(digest(Pricing::quote(pricing.inputs.provider.cov_id)) == digest(reply));
                serve Gate::open as |expected| =>
                    digest(expected) == digest(reply) && reply.approved && reply.amount == pricing.inputs.provider.amount;
                require(next.value == self.value);
                if (direct) {
                    become next <- Finished(Pricing::quote(pricing.inputs.provider.cov_id));
                } else {
                    become next <- Finished(reply);
                }
            }
        }
        app Composition { actor Provider; actor Caller; actor Finished; }
        "#,
    );
    let builder = TxBuilder::new(&artifact).unwrap();
    let caller = state! { pricing_id: id(43) };
    let quote = state! { amount: 17, approved: true };
    let caller_utxo = builder.covenant_utxo("Caller", caller.clone(), 1_000, 0, false, Some(id(42))).unwrap();
    let provider_utxo = builder.covenant_utxo("Provider", quote.clone(), 1_000, 0, false, Some(id(43))).unwrap();
    let compose = |direct, amount, expected_amount, open| {
        let expected = state! { amount: expected_amount, approved: true };
        builder.build(
            &TxContext::new()
                .actor_input(
                    "Caller",
                    caller.clone(),
                    EntryCall::new("combined").args(args![direct]).statement(DispatchStatement::new(vec![expected.into()], open)),
                    point(42),
                    caller_utxo.clone(),
                    0,
                )
                .actor_input(
                    "Provider",
                    quote.clone(),
                    EntryCall::new("read").statement(DispatchStatement::new(vec![], ArtifactValue::Object(quote.clone()))),
                    point(43),
                    provider_utxo.clone(),
                    0,
                )
                .actor_output("Finished", state! { amount: amount, approved: true }, CovenantBinding::new(0, id(42)), 1_000),
        )
    };
    for direct in [true, false] {
        let tx = compose(direct, 17, 17, true).unwrap();
        all_inputs(&tx, &[caller_utxo.clone(), provider_utxo.clone()]);
        assert_input_failure(compose(direct, 18, 17, true), 0);
    }
    assert_input_failure(compose(true, 17, 17, false), 0);
    assert_input_failure(compose(true, 17, 18, true), 0);
}

#[test]
fn independent_services_and_structural_result_in_one_transaction() {
    let source = r#"
        state Inner { bool ok; byte[2] data; }
        state Reply { int adjustment; Inner nested; }
        interface Oracle { fn adjustment() -> Reply; }
        interface Gate { fn open() -> bool; }
        state Memory { int adjustment; }
        actor OracleService owns Memory implements Oracle {
            entry read() emits none {
                Inner inner = Inner { ok: true, data: byte[2](0xabcd) };
                serve Oracle::adjustment as || => Reply { adjustment: adjustment, nested: inner };
            }
        }
        actor GateService owns Memory implements Gate {
            entry read() emits none { serve Gate::open as || => adjustment == 0; }
        }
        app Services { actor OracleService; actor GateService; }
    "#;
    let provider = portable_inline("result-provider.ag", source);
    let consumer = portable_inline(
        "result-consumer.ag",
        r#"
        state DifferentInner { bool valid; byte[2] payload; }
        state DifferentReply { int amount; DifferentInner details; }
        interface Oracle { fn adjustment() -> DifferentReply; }
        interface Gate { fn open() -> bool; }
        state ConsumerState { cov_id oracle; cov_id gate; }
        actor Consumer owns ConsumerState {
            entry combined() emits none {
                require(gate.co_spent());
                bool open = Gate::open(gate);
                require(open);
                DifferentReply reply = Oracle::adjustment(oracle);
                require(reply.amount == -123 && reply.details.valid);
                require(reply.details.payload == byte[2](0xabcd));
            }
        }
        app ConsumerApp { actor Consumer; }
    "#,
    );
    let layouts =
        |artifact: &Artifact| artifact.argent.dispatch_methods.iter().map(|method| method.layout().unwrap()).collect::<Vec<_>>();
    assert_eq!(layouts(&consumer), layouts(&provider));
    let bundle = ArtifactBundle::new(&consumer).unwrap().with_artifact(&provider).unwrap();
    let builder = TxBuilder::from_bundle(&bundle).unwrap();
    let caller = state! { oracle: id(34), gate: id(35) };
    let oracle = state! { adjustment: -123 };
    let gate = state! { adjustment: 0 };
    let caller_utxo = builder.covenant_utxo("Consumer", caller.clone(), 1_000, 0, false, Some(id(33))).unwrap();
    let oracle_utxo = builder.covenant_utxo("services::OracleService", oracle.clone(), 1_000, 0, false, Some(id(34))).unwrap();
    let gate_utxo = builder.covenant_utxo("services::GateService", gate.clone(), 1_000, 0, false, Some(id(35))).unwrap();
    let result = |adjustment| {
        ArtifactValue::Object(state! {
            adjustment: adjustment,
            nested: state! { ok: true, data: vec![0xab, 0xcd] },
        })
    };
    let compose = |adjustment| {
        builder.build(
            &TxContext::new()
                .actor_input(
                    "services::OracleService",
                    oracle.clone(),
                    EntryCall::new("read").statement(DispatchStatement::new(vec![], result(adjustment))),
                    point(34),
                    oracle_utxo.clone(),
                    0,
                )
                .actor_input("Consumer", caller.clone(), "combined", point(33), caller_utxo.clone(), 0)
                .actor_input(
                    "services::GateService",
                    gate.clone(),
                    EntryCall::new("read").statement(DispatchStatement::new(vec![], true)),
                    point(35),
                    gate_utxo.clone(),
                    0,
                ),
        )
    };
    let tx = compose(-123).unwrap();
    all_inputs(&tx, &[oracle_utxo.clone(), caller_utxo.clone(), gate_utxo.clone()]);
    assert_input_failure(compose(-122), 0);

    let method = provider.argent.dispatch_methods.iter().find(|method| method.interface == "Oracle").unwrap();
    let oracle_frame = push(&method.encode(&DispatchStatement::new(vec![], result(-123))).unwrap());
    assert!(tx.inputs[0].signature_script.starts_with(&oracle_frame));

    // Zero still fails the consumer's check for -123.
    let mut negative_zero = method.encode(&DispatchStatement::new(vec![], result(0))).unwrap();
    negative_zero[method.layout().unwrap().result_offset + 7] = 0x80;
    let forged = replace_bus(&tx, 0, oracle_frame.len(), &push(&negative_zero));
    assert!(execute_input_with_covenants(&forged, vec![oracle_utxo, caller_utxo, gate_utxo], 1).is_err());
}

#[test]
fn portable_abi_binds_the_leading_bus_to_the_declared_method() {
    let artifact = portable_inline(
        "dispatch-abi.ag",
        r#"
        state S { int flag; }
        interface Gate { fn open() -> bool; }
        interface Latch { fn closed() -> bool; }
        actor Service owns S implements Gate, Latch {
            entry accept() emits none { serve Gate::open as || => flag != 0; }
            entry reject() emits none { serve Latch::closed as || => flag == 0; }
        }
        "#,
    );
    artifact.check_consistency().unwrap();
    let methods = &artifact.argent.dispatch_methods;
    let [first, second] = methods.as_slice() else { panic!("expected two distinct dispatch methods") };
    assert!(first.layout().unwrap().method_id < second.layout().unwrap().method_id);
    let mut reordered = artifact.clone();
    reordered.argent.dispatch_methods.reverse();
    assert!(reordered.check_structure_consistency().unwrap_err().to_string().contains("unique and sorted"));
    let contract = artifact.sil_abi.contract("Service").unwrap();
    let report = argent::inspect::inspect_artifact(&artifact).unwrap();
    for (ordinal, method) in methods.iter().enumerate() {
        let entry = if method.method == "open" { "accept" } else { "reject" };
        let name = format!("gen__dispatch_bus_{ordinal}");
        assert_eq!(contract.entry(entry).unwrap().params[0].name, name);
        let inspected = report.actors[0].entries.iter().find(|inspected| inspected.name == entry).unwrap();
        assert_eq!(
            inspected.generated_arguments[0],
            format!("{name}: byte[] (serve {}::{}, 34 serialized bytes)", method.interface, method.method)
        );
    }

    let other = methods.iter().find(|method| method.method == "closed").unwrap();
    let check_rejected = |mutated: &Artifact| {
        let error = mutated.check_structure_consistency().unwrap_err().to_string();
        assert!(error.contains("Service::accept") && error.contains("declared dispatch bus name"), "{error}");
    };
    for role in [DispatchBus::Empty, DispatchBus::Serve { method: other.clone() }] {
        let mut mutated = artifact.clone();
        mutated.argent.actors.get_mut("Service").unwrap().entries.get_mut("accept").unwrap().dispatch_bus = Some(role);
        check_rejected(&mutated);
    }

    let with_accept_parameter = |name| {
        let mut mutated = artifact.clone();
        mutated.sil_abi.contracts.get_mut("Service").unwrap().entries.get_mut("accept").unwrap().params[0].name = name;
        mutated
    };
    let open = methods.iter().find(|method| method.method == "open").unwrap();
    let hex_id = blake3::Hash::from(open.layout().unwrap().method_id).to_hex();
    for name in [
        contract.entry("reject").unwrap().params[0].name.clone(),
        "gen__dispatch_bus_2".to_string(),
        format!("gen__dispatch_bus_{hex_id}"),
    ] {
        check_rejected(&with_accept_parameter(name));
    }
}

#[test]
fn open_verifier_migrates_to_closed_service_without_changing_caller() {
    let old = portable_inline(
        "prior.ag",
        r#"
        interface CairoOutput { fn verify(byte[5] profile, byte[32] digest) -> bool; }
        state PriorState { byte[32] certified; byte[32] destination; }
        actor Prior owns PriorState implements CairoOutput {
            entry redeem() emits none {
                serve CairoOutput::verify as |profile, claim| => claim == certified && byte[](profile) == byte[]("cairo");
            }

            entry upgrade_and_serve() emits next: dyn script {
                require(next.value == self.value);
                require(blake3(next.scriptPubKey) == destination);
                serve CairoOutput::verify as |profile, claim| => claim == certified && byte[](profile) == byte[]("cairo");
                unsafe become next;
            }

            entry upgrade() emits next: dyn script {
                require(next.value == self.value);
                require(blake3(next.scriptPubKey) == destination);
                if (self.value > 1) unsafe become next;
                else { unsafe become next; }
            }
        }
        #[open_lineage]
        app Previous { actor Prior; }
        "#,
    );
    let new = example("receipt");
    let caller = example("output_log");
    assert!(old.argent.open_lineage && !new.argent.open_lineage);
    assert_eq!(old.argent.dispatch_methods, new.argent.dispatch_methods);
    let bundle = ArtifactBundle::new(&caller).unwrap().with_artifact(&old).unwrap().with_artifact(&new).unwrap();
    let builder = TxBuilder::from_bundle(&bundle).unwrap();
    let cid = id(13);
    let digest = vec![0x67; 32];
    let log_state = state! { zk_service: cid };
    let next_state = state! { target: id(10), output_digest: digest.clone() };
    let destination = builder.script_public_key_for_actor("receipt_app::Receipt", next_state.clone()).unwrap();
    let mut hasher = blake3::Hasher::new();
    hasher.update(&destination.version.to_be_bytes());
    hasher.update(destination.script());
    let old_state = state! { certified: digest.clone(), destination: hasher.finalize().as_bytes().to_vec() };
    let prior = builder.covenant_utxo("Previous::Prior", old_state.clone(), 1_000, 0, false, Some(cid)).unwrap();
    let log_utxo = builder.covenant_utxo("OutputLog", log_state.clone(), 2_000, 0, false, Some(id(10))).unwrap();
    let read = |outpoint, claim: Vec<u8>| {
        TxContext::new().actor_input(
            "OutputLog",
            log_state.clone(),
            EntryCall::new("record").args(args![claim]),
            outpoint,
            log_utxo.clone(),
            0,
        )
    };
    let answer = |claim: Vec<u8>| {
        EntryCall::new("redeem").statement(DispatchStatement::new(vec![b"cairo".to_vec().into(), claim.into()], true))
    };

    // V1 can serve normally, migrate by itself, or do both on the same spend.
    let before = builder
        .build(&read(point(10), digest.clone()).actor_input(
            "Previous::Prior",
            old_state.clone(),
            answer(digest.clone()),
            point(13),
            prior.clone(),
            0,
        ))
        .unwrap();
    all_inputs(&before, &[log_utxo.clone(), prior.clone()]);
    let reply_and_upgrade = |claim: Vec<u8>, target| {
        let request = read(point(10), claim.clone());
        let serve =
            EntryCall::new("upgrade_and_serve").statement(DispatchStatement::new(vec![b"cairo".to_vec().into(), claim.into()], true));
        builder.build(&request.actor_input("Previous::Prior", old_state.clone(), serve, point(13), prior.clone(), 0).actor_output(
            "receipt_app::Receipt",
            target,
            CovenantBinding::new(1, cid),
            1_000,
        ))
    };
    let both = reply_and_upgrade(digest.clone(), next_state.clone()).unwrap();
    all_inputs(&both, &[log_utxo.clone(), prior.clone()]);
    let output = &both.outputs[0];
    assert_eq!(output.covenant, Some(CovenantBinding::new(1, cid)));
    assert_eq!(output.script_public_key, destination);
    // The caller accepts the proposed claim, while V1 enforces both its truth and the migration destination.
    assert_input_failure(reply_and_upgrade(vec![0x68; 32], next_state.clone()), 1);
    assert_input_failure(reply_and_upgrade(digest.clone(), state! { target: id(11), output_digest: digest.clone() }), 1);
    let binding = CovenantBinding::new(0, cid);
    let migration = builder
        .build(&TxContext::new().actor_input("Previous::Prior", old_state, "upgrade", point(13), prior.clone(), 0).actor_output(
            "receipt_app::Receipt",
            next_state.clone(),
            binding,
            1_000,
        ))
        .unwrap();
    all_inputs(&migration, &[prior]);
    assert_eq!(migration.inputs[0].signature_script[0], 0);
    assert_eq!(migration.outputs[0].script_public_key, output.script_public_key);
    assert_eq!(migration.outputs[0].covenant, Some(binding));
    let receipt = UtxoEntry::new(output.value, output.script_public_key.clone(), 0, false, Some(cid));
    // The first log input was consumed during migration. Use another UTXO of the same caller.
    let after = |claim: Vec<u8>| {
        builder.build(&read(point(11), claim.clone()).actor_input(
            "receipt_app::Receipt",
            next_state.clone(),
            answer(claim),
            TransactionOutpoint::new(both.id(), 0),
            receipt.clone(),
            0,
        ))
    };
    all_inputs(&after(digest).unwrap(), &[log_utxo.clone(), receipt.clone()]);
    assert_input_failure(after(vec![0x68; 32]), 1);
}
