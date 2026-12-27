//! Positive compiler regressions for interactions between the input-group,
//! delegation and authorization checks. All programs must build end to end.

use argent::artifact::{
    CardinalityArtifact::{One, Range},
    EmitArtifact, EntryKindArtifact,
};

const BATCH: &str = r#"
const int ZERO = 0;
const int LIMIT = 3;
state BatchState { int nonce; }
state NoteState { int amount; }

actor Batch owns BatchState {
    entry settle() consumes { @peers } emits @successors

    // A consumes-free entry on an actor named as a leader.
    entry retire() emits none {}
}

actor Note owns NoteState {
    delegate approve() consumes { batch: Batch } {
        require(batch.nonce >= 0);
    }

    // This actor can also run ordinary entries. Only the first two can
    // authorize zero continuations and need the extra position check.
    entry close() emits none {}
    entry redeem() emits receipts: Receipt[ZERO..=LIMIT] {
        for (i, 0, receipts.length, LIMIT) {
            unrestricted(receipts[i].value);
        }
        become receipts <- Receipt[]();
    }
    entry renew() emits next: Note {
        require(next.value == self.value);
        become next <- self;
    }
}

actor Receipt {
    entry claim() emits none { require(self.value > 0); }
}

app Payments { actor Batch; actor Note; actor Receipt; }
"#;

#[test]
fn coordinated_entries_accept_independent_peer_and_successor_shapes() {
    let optional = Range { minimum: 0, maximum: 3 };
    let required = Range { minimum: 1, maximum: 3 };

    // Ranged consumes generate an authentication loop before the output
    // count and Rule 5 checks. A fixed peer on either side changes the offset.
    let peers = [
        ("one", "note: Note", &[One][..]),
        ("pair", "left: Note, right: Note", &[One, One]),
        ("optional", "notes: Note[ZERO..=LIMIT]", &[optional]),
        ("mixed", "front: Note, notes: Note[1..=LIMIT], back: Note", &[One, required, One]),
    ];
    let successors = [
        ("close", "none {}", &[][..]),
        ("renew", "next: Batch { unrestricted(next.value); become next <- self; }", &[One]),
        (
            "split",
            r#"
            { next: Batch, proof: Receipt } {
                unrestricted(next.value);
                unrestricted(proof.value);
                become { next <- self, proof <- Receipt() };
            }
        "#,
            &[One, One],
        ),
        (
            "optional",
            r#"
            proofs: Receipt[ZERO..=LIMIT] {
                for (i, 0, proofs.length, LIMIT) {
                    unrestricted(proofs[i].value);
                }
                become proofs <- Receipt[]();
            }
        "#,
            &[optional],
        ),
        (
            "mixed",
            r#"
            { first: Receipt, more: Receipt[1..=LIMIT], last: Receipt } {
                unrestricted(first.value);
                unrestricted(last.value);
                for (i, 0, more.length, LIMIT) {
                    unrestricted(more[i].value);
                }
                become { first <- Receipt(), more <- Receipt[](), last <- Receipt() };
            }
        "#,
            &[One, required, One],
        ),
    ];

    for (inputs, consumes, expected_inputs) in peers {
        for (outputs, emits, expected_outputs) in successors {
            let label = format!("batch-{inputs}-{outputs}.ag");
            let source = BATCH.replace("@peers", consumes).replace("@successors", emits);
            let app = argent::compile_inline(&label, source).unwrap_or_else(|error| panic!("{label} failed with {error}"));
            app.check_consistency().unwrap_or_else(|error| panic!("{label} failed artifact checks with {error}"));
            let entry = &app.argent.actors["Batch"].entries["settle"];
            let outputs = match &entry.emits {
                EmitArtifact::None => &[][..],
                EmitArtifact::Outputs { outputs } => outputs,
                EmitArtifact::DynamicScript { .. } => panic!("unexpected dynamic output in {label}"),
            };
            assert_eq!(entry.consumes.iter().map(|i| i.cardinality).collect::<Vec<_>>(), expected_inputs, "{label}");
            assert_eq!(outputs.iter().map(|o| o.cardinality).collect::<Vec<_>>(), expected_outputs, "{label}");
            assert_eq!(app.argent.actors["Note"].entries["approve"].kind, EntryKindArtifact::Delegate);
        }
    }
}

#[test]
fn qualified_variants_use_their_resolved_actor_names() {
    let dir = tempfile::tempdir().unwrap();
    let app = dir.path().join("main.ag");
    std::fs::write(
        dir.path().join("pieces.ag"),
        r#"
state BoardState { int ply; }
actor Pawn owns BoardState { entry inspect() emits none { require(ply >= 0); } }
actor Knight owns BoardState { entry inspect() emits none { require(ply >= 1); } }
"#,
    )
    .unwrap();
    std::fs::write(
        &app,
        r#"
import "./pieces.ag" as pieces;
actor enum MoveActor { pieces::Pawn; pieces::Knight; }
actor Mux owns pieces::BoardState {
    entry choose(MoveActor target) emits next: MoveActor {
        pieces::BoardState next_board = { ply: ply + 1 };
        unrestricted(next.value);
        become next <- target(next_board);
    }
}
app Test { actor Mux; actor pieces::Pawn; actor pieces::Knight; }
"#,
    )
    .unwrap();
    let artifact = argent::build_file(&app, dir.path().join("build")).unwrap();
    assert_eq!(artifact.argent.actor_enums["MoveActor"].variants, ["Pawn", "Knight"]);
}
