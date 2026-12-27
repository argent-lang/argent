# Translation checks for Argent

Start with [Review.lean](verification/Review.lean). Its single list of claims,
`Argent.Guarantees`, is the specification for this crate. You can read the
comments and the claims without following any proof tactics. Look up unfamiliar
terms in [Semantics.lean](verification/Semantics.lean). For instance,
`Groups.allowed` describes when another input may spend alongside this one.

**This is partial verification.** A failed check stops the build. A successful
build establishes only the covered obligations, subject to the assumptions
below. Other code can still be mistranslated.

## What happens during a build

1. The [compiler adapter](../../src/compiler/codegen/compile/validator.rs)
   matches each selected actor and entry to its final, retained SilverScript
   (Sil) syntax tree. It derives obligations from declarations and resolver
   bindings. It reads the generated guards, operand identities and control
   flow from Sil. The validator never edits Sil.
2. The [Rust core](src/lib.rs) checks small descriptions of those facts,
   called projections. It has no Cargo dependencies. For example, the Rule 5
   projection tracks which local holds the active covenant ID and whether
   the two counts below must agree. It forgets unrelated computations.
3. The [artifact check](../../src/compiler/codegen/compile/coverage.rs)
   matches app membership, open lineage, entry roles and the delegate list
   to the model. Artifact consistency checks compare all local script frames. The compiler
   also [checks enum selectors](../../src/compiler/codegen/compile/routes.rs)
   against the completed route tables and the Sil that selects a successor.
   For [fixed actors](../../src/compiler/codegen/compile/fixed.rs), it
   compares embedded in-app script constants to the final target bytecode's
   versioned P2SH and checks the local binding used by consuming entries.
   This comparison is part of the trusted adapter. Linked apps are outside it.

The developer runs Lean separately. [verify.sh](verification/verify.sh)
extracts the **current Rust core** through Charon and Aeneas, builds Lean
modules in a fresh directory, then checks
[`Argent.verified`](verification/Soundness.lean). The proof applies to all
inputs of those extracted functions. Building an Argent app does not require Lean.

## Follow Rule 5 through the code

Start at `check_actor` in the [compiler adapter](../../src/compiler/codegen/compile/validator.rs).
It pairs each Argent entry with exactly one Sil entry and runs the checks.
For Rule 5, follow [`rule5::check`](../../src/compiler/codegen/compile/validator/rule5.rs)
to see which facts the compiler extracts, then [`rule5::validate`](src/rule5.rs)
to see what the Rust core accepts. The [`ownership` claim](verification/Review.lean)
states what that acceptance implies. [`Rule5.onlyLeader`](verification/Rule5.lean)
proves it.

[Rule 5](../../docs/security-invariants/leader-delegate-input-groups.md)
applies whenever an ordinary entry declares `consumes`, including a range
that happens to be empty. The generated check is equivalent to

```sil
byte[32] gen__cov_id = OpInputCovenantId(this.activeInputIndex);
require(OpCovOutputCount(gen__cov_id) == OpAuthOutputCount(this.activeInputIndex));
```

List one authorizing input for each continuation of the covenant. With input
7 at the front of this covenant's group, the list `[7, 7]` passes. The list
`[7, 11]` fails because input 7 owns only one of two continuations. The proof
works for any list, including an empty one. Genesis outputs are separate.

Now suppose input 11 runs a delegate and authenticates the actor at input 7.
Which entry could input 7 have run? Another delegate would have to differ
from itself. A solo entry requires a group of size one. That leaves a
coordinated entry, so Rule 5 applies. See `leaderIntegrity` and the
[concrete witness](verification/Transition.lean) with these two inputs.

## What to review

| Area | Checked | Still assumed or outside this check |
| --- | --- | --- |
| [Actor frames](../../docs/security-invariants/template-frame-identity.md) | No complete script fits two local actors, allowing any bytes in the state span. | Correct frame extraction, script authentication and well-formed state. |
| Delegation and grouping | Leadership, position, size, stable singleton slots, ranged peer traversal, delegate exclusion and continuation ownership. | Truthful binding of actor identities, consensus grouping and one authorizer per continuation. |
| Outputs | Permitted continuation count and singleton ordinals, including handles on either side of a range. | State expressions, conditional and ranged successors, and full value and authorization semantics. |
| Routing | Enum order, table offsets, bounds and slice width. The adapter checks the output local and then/else nesting for each selector. | Branch conditions, table contents, packing, openings and preservation across transitions. |
| Dispatch | The first SigScript push matches the expected header and bus, including empty pushes. A serving entry checks the full method ID. | The codec's method ID and width, caller lookup, argument decoding, lambda and answer. |
| Expressions | Scalar parameter slots and supported pure expressions in the initial run of top-level `require` statements, including `co_spent` and `.value` on `self` and the current covenant's singleton `consumes` and `emits` handles. | Requirements outside that fragment, user-defined functions and arbitrary control flow. |

For a top-level `become` with a statically known local actor, the
[successor adapter](../../src/compiler/codegen/compile/validator/successor.rs)
also requires a matching check on the named singleton output. For example,
`become next <- self` requires equality with the active input's script.
This check is in the trusted adapter. It leaves the state argument of a
constructed successor unverified.

The expression checker compares both trees in
`amount > 10 && (flag || guard.co_spent())` and the corresponding Sil with
`OpCovInputCount(guard) > 0`. Changing the outer `&&` to `||` fails even
if the count is correct. An unsupported **source** expression creates no
obligation. Once a source expression is in scope, a missing or unrecognized
target cannot discharge it. Extra generated restrictions can still reject
valid transactions. Tests for valid programs address that separate risk.

## Where trust begins

* The proof starts at the projections. Review the [adapter](../../src/compiler/codegen/compile/validator)
  and the [frame projection](../argent-artifact/src/template_frames.rs)
  alongside the claims. Parsing, resolution, type and physical layout,
  projection, invocation on every path, the Sil backend and VM are trusted.
  Loading an artifact separately checks internal consistency. It does not
  establish source provenance.
* A correctly launched covenant establishes its initial scripts, state
  encoding and route commitments. A same-covenant `readInputState*` relies on
  that well-formed state. It need not recheck each push opcode. Frame
  disjointness prevents confusion between local actors even when the state
  bytes vary. Proving that every transition preserves the correct physical
  layout and routing commitments remains open. An authorized open-lineage
  migration starts a new trust boundary.
* The replay assumes the pinned extractor, its Rust models, the selected
  target and the Lean kernel. It checks that the expected generated bodies
  are present. It rejects proof dependencies beyond Lean's `propext`,
  `Classical.choice` and `Quot.sound`. These checks do not verify the
  extraction toolchain or a shipped compiler binary.

## Replay on x86-64 Linux

Install Rustup, Git, Python 3, curl, tar, zstd, flock and sha256sum.
From the repository root, run the [setup script](verification/setup.sh)
once to install Aeneas `6aaefc2`, Rust nightly `2026-11-25` and Lean `4.36.0`
in `${XDG_CACHE_HOME:-$HOME/.cache}/argent/aeneas-6aaefc2`. To use another
directory, export `AENEAS_HOME` before setup and replay.

```sh
crates/argent-validator/verification/setup.sh
crates/argent-validator/verification/verify.sh
```

For a full test run, example regeneration and proof replay, run
`./check.sh --verify`.

The ordinary Cargo tests and `./check.sh --full` work without Lean. They
include changed Sil trees that must be rejected, valid combinations of
consumes and emits shapes, and transactions executed by the VM. Inspect
tracked example diffs after regeneration.
