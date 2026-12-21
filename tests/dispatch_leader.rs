use argent::artifact::dispatch::DispatchStatement;
use argent::builder::{BuilderError, EntryCall, TxBuilder, TxContext, args, execute_input_with_covenants, state};
use kaspa_consensus_core::{Hash, tx::TransactionOutpoint};
use kaspa_txscript_errors::{CovenantsError, TxScriptError};

fn id(byte: u8) -> Hash {
    Hash::from_bytes([byte; 32])
}

fn point(byte: u8) -> TransactionOutpoint {
    TransactionOutpoint::new(id(byte), 0)
}

fn quote(answer: i64) -> DispatchStatement {
    DispatchStatement::new(vec![10.into()], answer)
}

#[test]
fn delegates_read_the_serving_leader_with_required_and_ranged_peers() {
    let artifact = argent::compile_inline(
        "dispatch-coordinated.ag",
        r#"
        interface Fee { fn quote(int amount) -> int; }
        state LeaderState { int fee; }
        state PeerState { int adjustment; }

        actor Leader owns LeaderState implements Fee {
            entry fixed() consumes { peer: Peer } emits none {
                serve Fee::quote as |amount| => amount + fee + peer.adjustment;
            }
            entry ranged() consumes { peers: Peer[1..=2] } emits none {
                serve Fee::quote as |amount| => amount + fee + peers.length;
            }
            entry optional() consumes { peers: Peer[0..=2] } emits none {
                serve Fee::quote as |amount| => amount + fee + peers.length;
            }
        }
        actor Peer owns PeerState {
            delegate check(int expected) consumes { leader: Leader } {
                require(Fee::quote(leader.cov_id, 10) == expected);
            }
        }
        "#,
    )
    .unwrap();
    let builder = TxBuilder::new(&artifact).unwrap();
    let leader = state! { fee: 7 };
    let peer = state! { adjustment: 3 };
    let leader_utxo = builder.covenant_utxo("Leader", leader.clone(), 1_000, 0, false, Some(id(1))).unwrap();
    let peer_utxo = builder.covenant_utxo("Peer", peer.clone(), 1_000, 0, false, Some(id(1))).unwrap();

    for (entry, peers, answer) in
        [("fixed", 1, 20), ("ranged", 1, 18), ("ranged", 2, 19), ("optional", 0, 17), ("optional", 1, 18), ("optional", 2, 19)]
    {
        let mut context = TxContext::new().actor_input(
            "Leader",
            leader.clone(),
            EntryCall::new(entry).statement(quote(answer)),
            point(1),
            leader_utxo.clone(),
            0,
        );
        for outpoint in 2..2 + peers {
            context = context.actor_input(
                "Peer",
                peer.clone(),
                EntryCall::new("check").args(args![answer]),
                point(outpoint),
                peer_utxo.clone(),
                0,
            );
        }
        builder.build(&context).unwrap_or_else(|error| panic!("{entry} with {peers} peers: {error}"));
    }
}

#[test]
fn independent_service_uses_covenant_slot_zero_and_rejects_self_reads() {
    let artifact = argent::compile_inline(
        "dispatch-independent.ag",
        r#"
        interface Fee { fn quote(int amount) -> int; }
        state ServiceState { int fee; }
        actor Service owns ServiceState implements Fee {
            entry offer(bool consult_self) emits none {
                serve Fee::quote as |amount| => amount + fee;
                if (consult_self) { require(Fee::quote(self.cov_id, 10) == 17); }
            }
            entry read(cov_id service_id) emits none {
                require(Fee::quote(service_id, 10) == 17);
            }
            entry retire() emits none {}
        }
        "#,
    )
    .unwrap();
    let builder = TxBuilder::new(&artifact).unwrap();
    let service = state! { fee: 7 };
    let service_id = id(1);
    let utxo = |id| builder.covenant_utxo("Service", service.clone(), 1_000, 0, false, Some(id)).unwrap();
    let server = utxo(service_id);
    let caller = utxo(id(2));
    let read = || {
        TxContext::new().actor_input(
            "Service",
            service.clone(),
            EntryCall::new("read").args(args![service_id]),
            point(2),
            caller.clone(),
            0,
        )
    };
    let offer = |context: TxContext<'static>, consult_self| {
        context.actor_input(
            "Service",
            service.clone(),
            EntryCall::new("offer").args(args![consult_self]).statement(quote(17)),
            point(1),
            server.clone(),
            0,
        )
    };
    let mut tx =
        builder.build(&offer(read(), false).actor_input("Service", service.clone(), "retire", point(3), server.clone(), 0)).unwrap();

    let error = builder.build(&offer(TxContext::new(), true)).unwrap_err();
    assert!(matches!(error, BuilderError::InputScript { input_index: 0, source: TxScriptError::VerifyError }), "{error:?}");

    let error = builder.build(&read()).unwrap_err();
    assert!(
        matches!(error, BuilderError::InputScript {
            input_index: 0,
            source: TxScriptError::CovenantsError(CovenantsError::InvalidCovInIndex(id, 0)),
        } if id == service_id),
        "{error:?}"
    );

    // Move another member of the service covenant into slot zero, ahead of the offer.
    tx.inputs.swap(0, 2);
    let entries = vec![server.clone(), server, caller];
    assert_eq!(execute_input_with_covenants(&tx, entries.clone(), 1), Err(TxScriptError::VerifyError));
    assert_eq!(execute_input_with_covenants(&tx, entries, 2), Err(TxScriptError::VerifyError));
}
