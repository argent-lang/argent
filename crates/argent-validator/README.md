# Two translation checks for Argent

Rule 5 asks whether an ordinary entry that declares `consumes` closes its
covenant's continuation group. The declaration matters even when the actual
number consumed is zero.

Start with [the Rust checker](src/lib.rs). It is a dependency-free crate. The
compiler checks Rule 5 on every lowered app. The expression example is test-only.

## Rule 5 in one entry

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
input, an possible rebind or early return before the check, or a missing check leads to
rejection unless another supported guard already establishes the property.
The pilot deliberately accepts only one spelling and operand order. A false
result can mean unsupported. For delegates and ordinary entries without
consumes, true means this rule imposes no obligation.

### What Lean checks for Rule 5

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

## Preserving a whole expression

The [second test](../../src/compiler/codegen/compile/validator/expression.rs)
starts from the authored AST of a single entry with parameters and one
requirement. It compares that requirement with the one after the generated
output count guard in both the retained and reparsed Sil.

```ag
require(amount > 10 && (flag || guard.co_spent()));
```

```sil
require(amount > 10 && (flag || OpCovInputCount(guard) > 0));
```

The [Rust checker](src/expression.rs) walks both expression trees together.
Ordinary nodes must agree in operator, operand order, parameter slot and
literal value. At `co_spent` it checks the count, the comparison and the
literal zero, then recursively checks the receiver. Changing the outer
`&&` to `||` fails even if the count expression is perfect.

[Expressions.lean](verification/Expressions.lean) gives the two sides
independent definitions. For a given covenant, the source asks whether
its list of transaction inputs is nonempty. Sil compares the length with
zero. The lemma `coSpent` proves these agree. The theorem `Expressions.sound`
uses induction on the source expression to lift that fact through the
surrounding code. It covers every accepted pair of projected expressions
and every assignment of parameter values and transaction inputs.

The shared operators other than `>` can be any pure functions with the same
meaning on both sides. The model includes a failure value and ignores costs.
The adapter checks parameter names, order and types. It rejects unsupported
syntax instead of treating unknown subexpressions as equal. This example
covers the expression only. Checking the generated output guard, locals,
side effects and control flow are separate tasks.

## Trusted boundary

Each proof starts at the projected Rust values.
It assumes the adapter faithfully represents the selected source and target,
including the meaning of the tracked local, primitive operations and straight-line
execution. It relies on the extraction toolchain, its models and Lean. It does
not verify parsing, projection, SilverScript compilation, the VM, the rest of
Argent or the other delegation rules.

## Replay from the Argent root

```sh
cargo test --locked -p argent-validator
cargo test --locked --lib rule_5_translation -- --nocapture
cargo test --locked --lib co_spent_translation -- --nocapture
crates/argent-validator/verification/verify.sh
```

Both tests check retained and reparsed contracts, then try altered versions.
Only the test mutations use text replacement.
On x86-64 Linux, run [setup.sh](verification/setup.sh) before replay.
Cargo tests alone do not run Lean.
