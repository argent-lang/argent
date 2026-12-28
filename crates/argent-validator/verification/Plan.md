# Translation validation plan

**Release criterion.** Derive the [required property](spec/README.md) from one
successful build and one successful transaction, under an explicit list of
external assumptions. A rejected translation cannot be published by that
build. This criterion is still open.

## Current result

[Review.lean](Review.lean) states the claims. [Soundness.lean](Soundness.lean)
constructs `Argent.verified` from the extracted checkers. Each rule's
**Lean correspondence** names the fields and links to their definitions. Each field
has its own hypotheses. Their conjunction does not yet prove that a single
compiler invocation satisfies all of them.

* **[Build](spec/README.md).** The compiler invokes checks over the resolved app,
  retained contracts and artifact. The proofs cover entry matching, the
  exact prologue/body boundary, signatures, schemas, helper coverage,
  witnesses, imports and agreement with supplied backend results.
* **[Entries](spec/Entries.md).** The proofs cover group and delegate guards,
  continuation ownership, counts, positions and body coverage. Execution
  results apply to the modeled guards and supported leading requirements.
* **[Authored code](spec/Expressions.md).** Statement, expression, field, state
  and digest proofs share [one relation](PreservationSpec.lean). Accepted
  helper bodies satisfy the recursive walk. Ordinary entry steps use it
  directly. [Whole suffix replay](AuthRunSpec.lean) combines branches,
  scopes, services and output checks. Its route proof preserves the
  store outside private temporaries and supplies each prescribed coin
  check given the live index bindings and physical operand semantics.
* **[Dispatch](spec/Dispatch.md).** The proofs cover receiver selection, frame
  checks, decoding and answer placement. [Service execution](ServeRunSpec.lean) replays
  the lambda and proves fallthrough to the answer check. The [reply proof](ReplySpec.lean)
  identifies the server input and transfers the caller's arguments and
  result to this source execution under a shared schema.
* **[Routing](spec/Routing.md).** The proofs cover actor separation, selectors,
  destination fields and provider recipes. [Route execution](RouteExecSpec.lean)
  reaches each output check, including every range iteration.
  [Per-declaration coverage](RouteCoverSpec.lean) requires the live
  prelude bindings and agreement of physical state and template operands.
  [Lineage replay](RouteStepSpec.lean) derives checked operations for all
  authorized slots from normally completed source runs, terminal coverage,
  the checked partition, ledger lookups and operand agreement. Authorized
  migrations still require fresh roots. The [entry proof](EntryRunSpec.lean)
  supplies those runs by splitting whole Sil executions at their checked
  cursors under explicit store and local semantics assumptions.

## Review checkpoint

Start with [`EntryRun.Sound`](EntryRunSpec.lean). For a fixed root, a
normal execution of each retained entry with continuations supplies a
source replay. [`RouteStep.slot`](RouteStep.lean) works backwards from
each authorized ledger slot to a reached route and a checked operation
on that coin. [`TypedStep.preserves`](Lineage.lean) then preserves the
live set. Read the premises of [`EntryRun.Laws`](EntryRunSpec.lean)
and [`RouteStep.Evidence`](RouteStepSpec.lean) before reading the proofs.

Two results supply parts of these premises. Their use at the corresponding
program points in the same build is still open.

* [`liveOutputs`](OutputReadySpec.lean) recovers the partition and live
  handle bindings from the output checks, guard execution and prelude run.
  For example, in [`Batch.distribute`](../../../tests/fixtures/emit/entry_range_outputs/app.ag),
  suppose the authorized outputs are at transaction indices 1, 3, 6 and 9.
  The [retained code](../../../tests/fixtures/emit/entry_range_outputs/Batch.sil)
  must bind `first` to 1, count two `next` items at 3 and 6, and bind
  `last` to 9. This illustrates the general result under its premises.
* [`fixedAtUse`](FixedEnvSpec.lean) carries an initial constant through its
  script alias to nested uses. It requires agreement of the plans and
  entry fallthrough. Connect the initial value to the checked artifact.

## Proof obligations in dependency order

1. **Generated helpers · proved under local execution laws.** The
   [range proof](RangeUseSpec.lean) connects the checked operand to the
   unique guard. The [digest proof](DigestUseSpec.lean) resolves a visible
   call and evaluates the checked body against the same source layout as
   inline packing. Both use the [production checker](../src/check/helpers.rs).
   The next step must supply the actual operands, count binding, call
   location and reader agreement from the surrounding program.
2. **Prove execution preserves values.** [Expression induction](EvaluationSpec.lean)
   now covers [all access forms](AccessRunSpec.lean) in one transaction
   model. Establish the prelude invariants, semantic rules and call results
   at each reachable program point. [Statement execution](CheckedRunSpec.lean)
   now covers ordinary checked statements and blocks, including local
   updates, requirements, branches, loops and returns. [Nested calls](CallTreeSpec.lean)
   now replay on the unique checked helper under those local laws.
   Derive the service payload at each live site and the caller's
   dispatch frame observations from the same transaction.
3. **Supply the [routing step](RouteStepSpec.lean).** Establish active
   input openings, instantiate the output results above and prove
   [physical operand agreement](RouteCoinSpec.lean) at each use.
   Include reused selectors, state encoding and decoding of routing
   fields. Account for frontend terminal coverage and Sil entry
   fallthrough. Keep genesis and handoffs explicit.
4. **Join the build.** Quantify once over the app, selected contracts,
   backend results and artifact. Account for every reader and layout
   premise. Verify the selection and order of checks or identify the
   precise call sites that remain trusted. Publish one top-level theorem
   and its external assumptions for review. Sil-to-opcode compilation
   remains outside this target.

## How to spend the next verification effort

* **Integration.** Close one complete entry first. Use the checked
  [prefix and suffix](CompleteSpec.lean) to supply the same function,
  cursor, stores and transaction to [entry replay](EntryRunSpec.lean).
  Start with one typed successor. Then exercise the range fixture above.
* **Dispatch.** Derive the observations in [`Reply.Sound`](ReplySpec.lean)
  from caller and server executions in that transaction. The service
  input, bus bytes and reached lambda must coincide.
* **Physical state.** Derive [`RouteCoin.Layout`](RouteCoinSpec.lean) from
  the checked state layout and the values actually passed to validation.
  Recover the width and decoded fields for the chosen actor, including
  generated fields. A successful lock comparison alone cannot supply them.
* Prove shared relations once. A new access rule should return its operand
  obligations to the existing traversal. Avoid duplicating the traversal
  or proving a second, test-only implementation.
* Use one production extraction for parallel work. Cache it by Rust inputs,
  extraction roots, flags and toolchain. Rebuild changed Lean modules and
  their dependents locally. Require a clean replay for release.

From the repository root run `./check.sh --full` and
`bash crates/argent-validator/verification/verify.sh` with the pinned
toolchain. Review the generated-body and axiom checks in
[Soundness.lean](Soundness.lean). The proof applies to the extracted Rust.
The compiler adapters, extraction tools and the [external assumptions](spec/README.md#assumptions)
remain review boundaries.

Keep [mutation tests](../../../src/compiler/codegen/compile/validator/tests)
for rejection of bad translations. Separately build a corpus of valid apps
to detect unexpected rejections. Preserve full combinations and seeds.
Minimize only a copy of a failing case. Corpus coverage measures compiler
usability and is independent of the soundness criterion.
