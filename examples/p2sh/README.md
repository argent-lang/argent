# Calling a verifier by its script

A large verifier can cost more to pass on than the state it validates.
[paired.ag](paired.ag) splits one transition into two transactions. The
first transaction funds a small state actor and a fixed verifier. The
second supplies the verifier's redeem script once, when it executes.

## Keep a particular verifier with its state

```text
X prepares                              Y advances
Ready ──┬──► X[7] Pending      ────────► input 1 ──► Ready(new_root)
        └──► X[8] BigVerifier  ────────► input 5
```

1. `Ready.prepare` checks the owner's approval and the scripts of both
   outputs. A sponsor funds the verifier. The two calls to
   `OpAuthOutputIdx` translate the declared output slots into **global
   output positions in X**. The verifier must immediately follow the state.
2. `Pending.advance` checks the owner's signature again. Its `consumes`
   clause authenticates the verifier input as `v`. The entry compares the
   two outpoints, calls `Verification::verify(v, ...)` and requires a true
   answer before continuing with the new root.
3. `BigVerifier.prove` independently checks that the leader spent the
   preceding output. Its `serve` expression checks a toy hash transition.
   The verifier needs neither the owner's key nor a reference to the
   `Pending` template.

For input indices `p` and `v` in Y, **both scripts** enforce the same
ordered relationship.

```ag
require(OpOutpointTxId(p) == OpOutpointTxId(v));
require(OpOutpointIndex(v) == OpOutpointIndex(p) + 1);
```

Y may interleave unrelated inputs. Its covenant slots locate the two
participants in this example. The comparison concerns the outputs they
spend in X. Changing the order of the `emits` or `consumes` roles also
requires updating the corresponding slot numbers.

Checking only the verifier's script would let the state spend with an
identical verifier from a different pair. Checking only the state side
would allow someone to spend the verifier alone. Keep the reciprocal
checks on every path that must preserve this relationship, including
any recovery path. The creator is responsible for establishing both
scripts correctly in the first place.

## Allow any instance of a trusted verifier

[unbound.ag](unbound.ag) stores the expected `p2sh` in the caller's state.
The spender supplies an absolute transaction input index. Binding that
index authenticates the complete locking script. The verifier can be
funded separately and need not belong to a covenant.

Use this form when another UTXO running exactly the same code is an
acceptable substitute. Anyone could supply a verifier input. The caller
decides which script to trust.

The executable tests are [paired](../../tests/p2sh_paired.rs) and
[unbound](../../tests/p2sh_unbound.rs).

```sh
cargo test --test p2sh_paired --test p2sh_unbound
```
