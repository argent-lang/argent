# Translation checks for Argent

Start at `program` in [Review.lean](verification/Review.lean). The first
question is whether the validator could skip a source entry. If `check::program`
succeeds, every selected actor has a retained Sil contract with the expected
name and entrypoint count. Each source entry has exactly one matching
entrypoint, and all eight checks ran on that same target. A check may have
no obligation for a particular source construct.

For a short review, read these three pieces in order.

1. [Review.lean](verification/Review.lean) lists the claims in
   `Argent.Guarantees`. Each field requires a proof. The first field covers
   the program traversal. The rest explain what acceptance guarantees.
2. [ReaderSpec.lean](verification/ReaderSpec.lean) defines
   `Gate.EntryVerified` and `Gate.ChecksPassed`. Follow one of the eight checks
   to its section to see the reader observations and execution assumptions.
   [Semantics.lean](verification/Semantics.lean) gives the underlying meanings,
   including Rule 5 and the meaning of an allowed transaction.
3. [check.rs](src/check.rs) is the Rust implementation. Read `program`,
   `actor` and `check_entry`, then inspect the reader methods that supply the
   facts used by the claim you care about.

**This is partial verification.** A failed check stops the build. A successful
build establishes only the covered obligations, subject to the assumptions
below. Other code can still be mistranslated.

## What happens during a build

1. The [compiler](../../src/compiler/codegen/compile/validator.rs) passes the
   selected program and its retained SilverScript (Sil) contracts to
   [`check::program`](src/check.rs). The [reader traits](src/ast.rs) belong to
   this dependency-free crate. Their [implementations](../../src/compiler/codegen/compile/validator/reader.rs)
   borrow one node at a time. A call exposes a callee and its arguments.
   The reader never has to say whether this is the right call.
2. `program` reconstructs the dispatch and leader roles from declarations and
   resolver bindings. [`check_entry`](src/check.rs) matches each source entry to
   exactly one Sil entry and runs the per-entry checks. Those checks walk the
   syntax and derive small descriptions called projections. For example, the
   Rule 5 projection tracks one covenant ID binding and two output counts.
3. Once the artifact exists, [coverage](src/check/coverage.rs) checks app
   membership, open lineage, entry roles and delegate lists.
   [Routes](src/check/routes.rs) checks enum selectors against the route
   tables and Sil. [Fixed scripts](src/check/fixed.rs) checks in-app script
   constants against the final bytecode's versioned P2SH and checks the
   bindings used by consuming entries. [Frame validation](src/check/frames.rs)
   also runs when checking artifact consistency independently of compilation.

The normal compiler runs Rust. Separately, [verify.sh](verification/verify.sh)
starts Charon at five production functions and passes the reachable code to
Aeneas. Lean checks the generated definitions and the proof of
[`Argent.verified`](verification/Soundness.lean) in a fresh directory.
No proof helper has a separate extraction root.

| Rust entry point | What Lean checks |
| --- | --- |
| `check::program` | Coverage of selected actors and entries, role reconstruction and the eight per-entry checks. The individual claims specify each check's scope. |
| `check::coverage::check` | Agreement between the selected app and the artifact, including actor and entry coverage, lineage and delegate lists. |
| `check::frames::verify` | Traversal of the supplied frames, span bounds and pairwise disjointness. |
| `check::fixed::check` | Every required fixed consume has a live binding to a checked P2SH constant in its own contract. See [FixedSpec.lean](verification/FixedSpec.lean) for the full actor and consume traversal. |
| `check::routes::check` | The complete traversal checks selector coverage, variant order and table slots. [RouteSpec.lean](verification/RouteSpec.lean) lists the source and retained access scans. |

## Follow Rule 5 through the code

Start at `check_entry` in [check.rs](src/check.rs). It passes the declaration and the
entire retained body to [`check::rule5::check`](src/check/rule5.rs).
Read `source` for the obligation, `project` and `count` for the Sil patterns,
then [`rule5::validate`](src/rule5.rs) for the order and binding checks.

[Review.lean](verification/Review.lean) states the property twice.
`ownership` starts with a list of projected statements.
`readerOwnership` starts with a declaration and a body. Its
[proof](verification/ReaderRule5.lean) connects the extracted reader
traversal to the [original proof](verification/Rule5.lean). Read
`ReaderRule5.Execution` in [Semantics.lean](verification/Semantics.lean)
for the assumptions about what happens when the recognized statements run.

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
| Routing | Enum order, table offsets, bounds and slice width. The validator checks the output local and then/else nesting for each selector. | Branch conditions, table contents, packing, openings and preservation across transitions. |
| Dispatch | The first SigScript push matches the expected header and bus, including empty pushes. A serving entry checks the full method ID. | The codec's method ID and width, caller lookup, argument decoding, lambda and answer. |
| Expressions | Scalar parameter slots and supported pure expressions in the initial run of top-level `require` statements, including `co_spent` and `.value` on `self` and the current covenant's singleton `consumes` and `emits` handles. | Requirements outside that fragment, user-defined functions and arbitrary control flow. |

For a top-level `become` with a statically known local actor, the
[successor check](src/check/successor.rs)
also requires a matching check on the named singleton output. For example,
`become next <- self` requires equality with the active input's script.
The check leaves the state argument of a constructed successor unverified.

The expression checker compares both trees in
`amount > 10 && (flag || guard.co_spent())` and the corresponding Sil with
`OpCovInputCount(guard) > 0`. Changing the outer `&&` to `||` fails even
if the count is correct. An unsupported **source** expression creates no
obligation. Once a source expression is in scope, a missing or unrecognized
target cannot discharge it. Extra generated restrictions can still reject
valid transactions. Tests for valid programs address that separate risk.

## Where trust begins

* The compiler must call the checks on the actual inputs to the next stage
  and propagate errors. The `program` theorem starts at the call to
  `check::program` and quantifies over the declarations the reader supplies.
  It does not prove a source parser, a resolver or the call site itself.
* Each execution claim states the Sil behavior it relies on. The expression
  proof, for example, assumes the supported projections have the indicated
  runtime values. The successor claim shows that the reader finds a matching
  guard after the index binding. It leaves the correctness of that matcher
  and the origin of the template commitment for separate review.
* The [syntax reader](../../src/compiler/codegen/compile/validator/reader.rs),
  [model lookups](../../src/compiler/codegen/compile/validator/model.rs)
  and [artifact reader](../argent-artifact/src/template_frames.rs) must
  report the actual nodes, names, order and lengths faithfully. Repeated reads
  must agree. ID equality must be correct. The dispatch adapter supplies the
  complete sorted method table. The route adapter suggests an actor ordinal,
  which the validator checks against the artifact name at that position. Parsing,
  resolution, physical layout, the dispatch codec, P2SH encoding, the Sil
  backend and VM are trusted.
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
  `Classical.choice` and `Quot.sound`. The pinned Aeneas version also emits
  an unused declaration for `Bool.Insts.CoreCmpPartialEqBool.ne` and warns
  about external definitions. No audited root or claim may depend on that
  declaration. The extraction toolchain and shipped binary remain trusted.

## Replay on x86-64 or ARM64 Linux

Aeneas, Charon and Lean run on the host. On both architectures Charon
extracts the validator for `x86_64-unknown-linux-gnu` so the proofs use
the same Rust target. Setup installs that target's standard library.
Use a separate tool cache for each host architecture.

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
