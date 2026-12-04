use super::*;

#[test]
fn sweeps_a_typed_unbound_inbox_alongside_a_covenant_continuation() {
    let artifact = inline_artifact(
        "unbound-actor-io",
        r#"
            state InboxStorage { virtual deposit; }
            state Deposit { int serial; }
            state InboxState expands InboxStorage { deposit: Deposit; }
            actor Inbox owns InboxState {
                entry sweep(int expected_serial) emits none {
                    require(self.deposit.serial == expected_serial);
                }
            }

            state WalletState { int marker; }
            actor Wallet owns WalletState {
                entry keep() emits next: Wallet {
                    require(next.value == self.value);
                    become next <- self;
                }
            }
            app Test { actor Inbox; actor Wallet; }
        "#,
    );
    let builder = TxBuilder::new(&artifact).expect("artifact is consistent");
    let inbox = |serial| state! { deposit: state! { serial: serial } };
    let wallet = state! { marker: 1 };
    let covenant_id = Hash::from_bytes([0x31; 32]);
    let outpoint = |id| TransactionOutpoint::new(TransactionId::from_bytes([id; 32]), 0);
    let payout = ScriptPublicKey::new(0, vec![OpTrue].into());

    let deposit = builder
        .build(
            &TxContext::new()
                .input(outpoint(0x32), UtxoEntry::new(1_000, payout.clone(), 0, false, None), Vec::new(), 0)
                .unbound_actor_output("Inbox", inbox(7), 900),
        )
        .expect("the deposit creates a typed actor output without a covenant binding");
    let output = &deposit.outputs[0];
    assert_eq!(output.covenant, None);
    assert_eq!(output.script_public_key, builder.script_public_key_for_actor("Inbox", inbox(7)).unwrap());
    let inbox_outpoint = TransactionOutpoint::new(deposit.id(), 0);
    let inbox_utxo = UtxoEntry::new(output.value, output.script_public_key.clone(), 0, false, None);
    let wallet_utxo = builder.covenant_utxo("Wallet", wallet.clone(), 2_000, 0, false, Some(covenant_id)).unwrap();
    let wallet_binding = CovenantBinding::new(1, covenant_id);

    let sweep = |state, serial, utxo| {
        builder.build(
            &TxContext::new()
                .unbound_actor_input("Inbox", state, EntryCall::new("sweep").args(args![serial]), inbox_outpoint, utxo, 0)
                .actor_input("Wallet", wallet.clone(), "keep", outpoint(0x33), wallet_utxo.clone(), 0)
                .output(payout.clone(), None, 800)
                .actor_output("Wallet", wallet.clone(), wallet_binding, 2_000),
        )
    };

    // Only the authored argument is supplied: the builder must also encode the expansion witness.
    let tx = sweep(inbox(7), 7, inbox_utxo.clone()).expect("the unbound sweep and bound continuation both execute");
    assert_eq!(tx.outputs[0], TransactionOutput::new(800, payout.clone()));
    assert_eq!(tx.outputs[1].covenant, Some(wallet_binding));

    let error = sweep(inbox(8), 7, inbox_utxo.clone()).expect_err("a different Inbox state does not match the deposit script");
    assert!(matches!(error, BuilderError::ActorInputScriptMismatch { input_index: 0, .. }), "{error}");

    let error = sweep(inbox(7), 8, inbox_utxo.clone()).expect_err("the typed argument must satisfy the Inbox script");
    assert!(matches!(error, BuilderError::InputScript { input_index: 0, .. }), "{error}");

    let bound_inbox = UtxoEntry { covenant_id: Some(covenant_id), ..inbox_utxo };
    let error = sweep(inbox(7), 7, bound_inbox).expect_err("the unbound input method rejects a covenant binding");
    assert!(matches!(error, BuilderError::UnexpectedActorInputCovenantId { input_index: 0, .. }), "{error}");

    let unbound_wallet = UtxoEntry { covenant_id: None, ..wallet_utxo };
    let error = builder
        .build(
            &TxContext::new()
                .unbound_actor_input("Wallet", wallet.clone(), "keep", outpoint(0x34), unbound_wallet, 0)
                .unbound_actor_output("Wallet", wallet, 2_000),
        )
        .expect_err("an unbound actor output does not satisfy the entry's required continuation");
    assert!(matches!(error, BuilderError::InputScript { input_index: 0, .. }), "{error}");
}

#[test]
fn unbound_actor_observes_a_covenant_and_spawns_from_its_state() {
    let artifact = inline_artifact(
        "unbound-observe-spawn",
        r#"
            state InboxState { cov_id source_id; }
            state SourceState { int amount; }
            state ReceiptState { int credited; }

            actor Inbox owns InboxState {
                entry claim()
                observes source by self.source_id {
                    inputs { item: Source, }
                }
                spawns launch by receipt_id {
                    outputs { created: Receipt, }
                }
                emits none {
                    ReceiptState receipt = ReceiptState { credited: source.inputs.item.amount + 2 };
                    unrestricted(launch.outputs.created.value);
                    require launch.outputs become { created <- Receipt(receipt), };
                }
            }
            actor Source owns SourceState {
                entry close() emits none { require(amount > 0); }
            }
            actor Receipt owns ReceiptState {
                entry keep() emits next: Receipt {
                    unrestricted(next.value);
                    become next <- self;
                }
            }
            app Test { actor Inbox; actor Source; actor Receipt; }
        "#,
    );
    let builder = TxBuilder::new(&artifact).expect("artifact is consistent");
    let source_id = Hash::from_bytes([0x41; 32]);
    let source = state! { amount: 7 };
    let inbox = state! { source_id: source_id };
    let source_utxo = builder.covenant_utxo("Source", source.clone(), 1_000, 0, false, Some(source_id)).unwrap();
    let inbox_utxo = builder.covenant_utxo("Inbox", inbox.clone(), 2_000, 0, false, None).unwrap();
    let source_outpoint = TransactionOutpoint::new(TransactionId::from_bytes([0x42; 32]), 2);
    let inbox_outpoint = TransactionOutpoint::new(TransactionId::from_bytes([0x43; 32]), 3);

    // Neither the observation's template witnesses nor the spawn's output index are caller arguments.
    let claim = |credited| {
        builder.build(
            &TxContext::new()
                .actor_input("Source", source.clone(), "close", source_outpoint, source_utxo.clone(), 0)
                .unbound_actor_input("Inbox", inbox.clone(), "claim", inbox_outpoint, inbox_utxo.clone(), 0)
                .output(ScriptPublicKey::new(0, vec![OpTrue].into()), None, 100)
                .actor_genesis_output(1, "spawn::launch", "Receipt", state! { credited: credited }, 2_000),
        )
    };
    let tx = claim(9).expect("the unbound Inbox authenticates the source and validates its spawned receipt");
    let output = &tx.outputs[1];
    let expected_id = covenant_id(inbox_outpoint, [(1, output)].into_iter());
    assert_eq!(output.covenant, Some(CovenantBinding::new(1, expected_id)));

    let err = claim(10).expect_err("the receipt must contain the amount derived from the observed source");
    assert!(matches!(err, BuilderError::InputScript { input_index: 1, .. }), "{err}");
}
