# One translation check for Argent

Rule 5 asks whether an ordinary entry that declares `consumes` closes its
covenant's continuation group. The declaration matters even when the actual
number consumed is zero.

Start with [the Rust checker](src/lib.rs). It is a dependency-free crate. The
compiler uses it only in a test. Normal builds behave exactly as before.

## Read one example

[Counter.merge](../../tests/fixtures/emit/single_actor_self_consume/app.ag)
consumes another Counter. Its [generated Sil](../../tests/fixtures/emit/single_actor_self_consume/Counter.sil)
contains these two statements with other work between them.

```sil
byte[32] gen__cov_id = OpInputCovenantId(this.activeInputIndex);
// ...
require(OpCovOutputCount(gen__cov_id) == OpAuthOutputCount(this.activeInputIndex));
```

The [test adapter](../../src/compiler/codegen/compile/validator.rs) pairs entries
by name and projects the actual AST into a short list of statements. It reads
the source declaration directly, independently of the output planner.

```text
Ordinary { consumes: true }
    BindCovenant { active_input: true }
    Unrelated ...
    RequireEq(Covenant, Authorized)     -> accept
```

The Rust loop remembers whether the local denotes the active input's covenant.
It accepts when the equality is reached with that binding intact. A different
input, an unsupported statement before the check, or a missing check leads to
rejection unless another supported guard already establishes the property.
The pilot deliberately accepts only one spelling and operand order. A false
result can mean unsupported. For delegates and ordinary entries without
consumes, true means this rule imposes no obligation.

## What Lean checks

[Soundness.lean](verification/Soundness.lean) imports the Rust implementation
freshly extracted by Charon and Aeneas. Read `value`, `runs`, `sound` and
`onlyLeader` first. The private `scan` proof handles the loop and slice bounds.

For arbitrary projected statements and counts, if the checker accepts an
ordinary entry declaring consumes and the projected code can run successfully,
the total number of continuations equals the active input's authorized count.
Representing each continuation by its one authorizer, every other input then
has count zero. Genesis outputs and other covenants are outside this list.

The model allows unknown operands to take any value and assumes nothing about
execution beyond unsupported control flow. There is no backend trait here.
The meaning of the two counts lives in Lean. The Rust code only recognizes
evidence about them and never executes a transaction.

**Trusted boundary.** The proof starts at the projected entry and statements.
It assumes the adapter faithfully represents the selected source and target,
including the meaning of the tracked local, primitive operations and straight-line
execution. It relies on the extraction toolchain, its models and Lean. It does
not verify parsing, projection, SilverScript compilation, the VM, the rest of
Argent or the other delegation rules.

## Replay from the Argent root

```sh
cargo test --locked -p argent-validator
cargo test --locked --lib rule_5_translation -- --nocapture
crates/argent-validator/verification/verify.sh
```

The adapter test checks the retained and reparsed Counter contract. It then
checks five altered versions. Only the test mutations use text replacement.
On x86-64 Linux, run [setup.sh](verification/setup.sh) before replay.
Cargo tests alone do not run Lean.
