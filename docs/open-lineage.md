# Open lineage

An app can opt into handing its covenant ID to a runtime-selected locking script. An ordinary entry declares the handoff as its single emitted role.

```ag
entry upgrade(datasig authorization) emits next: dyn script {
    require(tx.version == 1);
    require(next.value == self.value);

    int i = this.activeInputIndex;
    byte[32] digest = blake3(byte[](
        byte[]("ArgentVault/upgrade/v1")
        + tx.inputs[i].outpointTxId
        + (tx.inputs[i].outpointIndex as byte[8])
        + next.scriptPubKey
    ));
    require(checkMsgSig(authorization, digest, owner));
    unsafe become next;
}
```

Declare `#[open_lineage]` immediately before the `app`. A handoff belongs to an
ordinary entry without `consumes`. Every terminal branch must end with
`unsafe become next;`. The role exposes the read-only fields `next.value`
as an integer and `next.scriptPubKey` as bytes. It has no actor state.
The entry must syntactically use `next.value` somewhere in its body.
`unrestricted(next.value)` counts for an intentionally unconstrained value.
Ranges and mixed emit groups are unsupported for `dyn script`.

## On-chain behavior

Argent requires `OpAuthOutputCount(this.activeInputIndex) == 1` and binds both fields to the result of `OpAuthOutputIdx(this.activeInputIndex, 0)`. That index can occur anywhere in the transaction's output order. Only a continuation authorized by this input under its current covenant ID counts. The check applies separately to each input. Typed entries in the same app continue to enforce their declared successor scripts and state.

The unsafe tail delegates destination policy to the authored code. In this example the owner signs the exact versioned script public key of the initialized successor and the outpoint of the spending vault coin. The value equality enforces full balance preservation independently of the signature. A separate input can fund fees and change without a new vault signature.

## Lineage trust

The genesis authority and every migration authority are responsible for the
whole lineage under the covenant ID, including surviving UTXOs. At genesis and at each
handoff, verify that the scripts are well formed and that their state is
initialized correctly. This includes authored fields, trusted actor handles,
and compiler-owned commitments and routing state such as direct template
hashes and family commitments. For an Argent successor, check the script and
its initialized state against the intended artifact.

A migration must preserve the assumptions that surviving peers, observers,
and dependent protocols make about the lineage. For example, a covenant
running a ZK verifier can migrate to a new verifier under the same ID. The
migration authority must preserve the protocol's proof acceptance and state
continuity requirements and account for any outputs still running V1.
Observers follow V1 or V2 independently with the corresponding actor and
state layout. A common covenant ID alone gives them no version information.
An observed group still uses a single app.

## Peer authentication

The executing script establishes its own template and state, so `self`
remains available as usual. A typed output to the active actor is checked
against that executing template and the required successor state.

Open apps use the ordinary `consumes`, `delegate`, and `observes` rules and
optimizations. In particular, a singleton same-actor peer read can use
`readInputState` for a single input or range. This shortcut assumes
the selected peers use the expected template and layout. Coordination
also assumes that participating inputs enforce the ordinary leader and
delegate rules. The genesis and migration authorities must preserve
these assumptions for the UTXOs used together.

In a multi-actor app, generated template proofs check peer observations,
including ranges, against the expected template and physical state layout.
`readInputStateWithTemplate` assumes trusted, well-formed peers. It gives no
guarantee about arbitrary adversarial peer scripts.
Local actor identification and typed cross-actor outputs also rely on the
expected templates. When the expected template comes from route state, the
trust anchor is the active actor's initialized commitment. Generated code
loads direct template hashes from that state and checks supplied route
tables against its family commitments before using them. A typed output
can reuse a peer's template only after the peer proves it against the
expected template. For statically linked actors, the expected template is
pinned by the linked artifact. A base template proof fixes the program and
physical state layout while leaving the instance's state contents open.

Open ICC handles likewise require an authenticated anchor when the entry
relies on a particular actor's identity. The handle can come from trusted
initialized state or from an entry argument checked against an authorized
handle. A scoped handle inferred from an observed input can establish
template preservation across an observed transition. Establishing that it
names an intended actor requires a separate trust anchor.

Covenant membership proves descent and locates candidate peers. Open
descendants can execute different programs under the same ID, and consensus
attaches no openness bit to that ID.

## Artifact and runtime

Open and closed apps use Argent artifact schema version 1. The
`argent.open_lineage` flag is `true` in open apps, including those with
only typed entries. Closed apps omit the flag, which defaults to `false`.
A dynamic entry's `emits` carries the `dynamic_script` kind and role name.
The manifest and `argentc inspect` show the role. Source app bundles
preserve the flag and emit kind on imported artifacts. The flag contributes to
artifact identity. Actor interface fingerprints continue to describe the
actor's interface and template without including the flag explicitly.
`argentc genesis verify` prints `lineage: open` after the `checked:` line for an
open Argent app verified from a proof package or from source and a bootstrap.

Older readers reject the unknown `dynamic_script` emit kind. An older
reader may parse an open artifact with only typed entries. Its normal
artifact ID verification fails because it omits the flag when recomputing
the ID.

Use `TxContext::actor_output(actor, state, binding, value)` for a typed
destination in the builder's artifact bundle. The destination can be in any
app, whether open or closed, and its state can be deferred with `state_with`.
This applies when the authorizing input calls a `dyn script` entry. A one-time
handoff can target a V2 app with only typed entries and no lineage marker.
Ordinary typed continuations use actors from the authorizing input's app.

Use `TxContext::output(spk, Some(binding), value)` when supplying the
destination's complete versioned script public key directly. Both forms
use the global index of the spending input and its covenant ID in
`binding`. The builder executes the handoff entry in the VM.

See the [two-generation vault example](../examples/open_lineage/README.md).
