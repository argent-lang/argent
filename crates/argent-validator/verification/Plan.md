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
  continuation ownership, counts, positions and body coverage.
  [Rules 4 and 5](OutputRulesSpec.lean) follow together from one
  selected VM event under reader and primitive laws. [Group execution](GroupRulesSpec.lean)
  also derives the ordinary entry's group position, fixed size and
  exclusion of ordinary substitutes for delegates. [Rule 2](DelegatePairSpec.lean)
  joins a delegate to the coordinating entry at the first covenant input.
  [Input closure](InputClosureSpec.lean) covers every consumed slot
  in the same transaction, including empty ranges and singletons on
  either side. The selected actors, delegate targets and continuation
  guards agree under the target execution laws. [Fixed input reads](InputSiteSpec.lean)
  recover the checked artifact lock from the unique local declaration.
  [Template operands](DelegateTargetSpec.lean) remain an assumption.
* **[Authored code](spec/Expressions.md).** Statement, expression, field, state
  and digest proofs share [one relation](PreservationSpec.lean). Accepted
  helper bodies satisfy the recursive walk. Ordinary entry steps use it
  directly. [Whole suffix replay](AuthRunSpec.lean) combines branches,
  scopes, services and output checks. Its route proof preserves the
  store outside private temporaries and supplies each prescribed coin
  check given the live index bindings and physical operand semantics.
* **[Dispatch](spec/Dispatch.md).** The proofs cover receiver selection, frame
  checks, decoding and answer placement. [One codec pass](CodecProgramSpec.lean)
  covers every selected actor and declared entry. A [checked root call](LiveCallSpec.lean)
  selects an input and reads its script. The [joint proof](JointCallSpec.lean)
  uses the provider's own checked build and covenant view. A bus-enabled
  provider at this input must serve the same selector. For aligned schemas
  its [source replay](ServedTraceSpec.lean) computes the caller's result.
* **[Routing](spec/Routing.md).** The proofs cover actor separation, selectors,
  destination fields and provider recipes. [Route execution](RouteExecSpec.lean)
  reaches each output check, including every range iteration.
  For a [singleton in the current frame](spec/Routing.md#inline-state-in-the-current-frame),
  [one source trace](InlineTraceSpec.lean) relates the authorized coin
  to the encoding of the authored expression in its actual store.
  For local typed outputs, [whole-entry replay](PathRunSpec.lean)
  recovers the same count, slots and live index bindings at each reached
  route. [Checked history](CheckedHistorySpec.lean) carries the invariant
  and the matched executions through a sequence of transactions under
  one build. Authorized migrations require fresh roots.

## Review checkpoint

Start with [`CheckedHistory.Sound`](CheckedHistorySpec.lean)
and its [mathematical statement](spec/Routing.md#checked-local-history).
One accepted build covers every checkpoint up to the first
[declared dynamic call](DynamicExitSpec.lean). At each
[transaction](CheckedTransactionSpec.lean), including the handoff,
every tracked spend [replays its authored statements](ExitReplaySpec.lean)
using the same record as the input checks.

Read [`CheckedSpend.Execution`](CheckedSpendSpec.lean) for the assumptions
that depend on an input. [`TypedSite.Laws`](TypedSiteSpec.lean) lists the
remaining obligations on a typed exit. The count operations and initial
target stack already come from the same record as the input checks.
The [prefix scan](IncomingSpec.lean) and [its execution](PrefixGlobalsSpec.lean)
preserve the initial value of every retained parameter and contract field.
The VM's installation of these values and the remaining generated bindings
still need to be connected to the source entry.
[`LocalBuild.Sound`](LocalBuildSpec.lean) gives the separate induction over
a typed segment. It takes the per-spend laws of
[`ScriptRun.SpendsWith`](ScriptRunSpec.lean).

1. [The backend proof](BackendRootSpec.lean) connects each selected
   contract to the artifact's embedded frame. [The VM event](ScriptRunSpec.lean)
   identifies the spend, script and function position. [Disjoint frames](RootFramesSpec.lean)
   and the previous invariant supply a successful decode. [Physical reads](PhysicalReadSpec.lean)
   recover the routing fields directly by offset.
2. [`Invoked.Selected`](InvokedSpec.lean) identifies the retained actor and
   function position. Both [production checks](SelectionSpec.lean) yield
   the same [source declaration and cursor](EntryPathSpec.lean) before
   any transaction is chosen. [`PathRun.Laws`](PathRunSpec.lean) lists
   the local interpreter and source obligations.
3. [`EntryOutputs.Sound`](EntryOutputsSpec.lean) gets the guards, partition
   and bindings from the normal run. [`BuildStep.Aligned`](BuildStepSpec.lean)
   relates the transport adapter's global row to the local declaration.
   [`RouteStep.slot`](RouteStep.lean) recovers a checked operation on each
   actual authorized coin. [Field spans](PhysicalSpanSpec.lean) yield
   the state width and decoded fields from the individual payloads.
   [`TypedStep.preserves`](Lineage.lean) closes the step.

The [`Foo.bump` source](../../../tests/fixtures/runtime/displaced_counter/app.ag)
is shared by two tests. The [compiler test](../../../src/compiler/codegen/compile/validator/tests/body.rs)
checks the route and layout, then changes the initializer or the validation
argument. The [VM test](../../../src/builder/tests.rs) spends count 4
with argument 5. It reconstructs the locks for 8 and 9 directly from the
spent script. The VM accepts the lock for 9 at authorized output 1 and
rejects swapping it with the lock for 8 at unrelated output 0.
[Slot selection](DisplacedSpec.lean)
allows arbitrarily many unrelated outputs.
[`Bump.FromEntry`](BumpSpec.lean) specializes the transaction proof to the
[displaced case](spec/Routing.md#a-counter-at-output-one). Given the body
shape, initial fields, source expression and codec laws, a matched spend
requires the lock for count 9. Instantiating the accepted build, readers
and execution laws on the actual compiled fixture remains open.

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
   The [service payload](ServiceBusSpec.lean) comes from the matched
   input's SigScript. Derive the [caller premises](LiveCallSpec.lean)
   at each reached expression from the enclosing run and this build.
3. **Discharge the [typed step premises](BuildStepSpec.lean).** Show that
   the VM exposes the active script and reads its fields faithfully.
   Derive [physical operand agreement](RouteCoinSpec.lean) from the
   executed arguments, including reused selectors, field encodings,
   and generated fields. [Terminal coverage](TerminalGateSpec.lean)
   and [entry fallthrough](NoWriteRunSpec.lean) follow from acceptance.
   In the transaction proof, [direct routes](DirectSiteSpec.lean)
   use the active script or the fixed destination's artifact lock at
   every executed index. The remaining static facts are recipe agreement
   and the mapping from actor uses to unique generated names.
4. **Join the build.** Quantify once over the app, selected contracts,
   backend results and artifact. Account for every reader and layout
   premise. Verify the selection and order of checks or identify the
   precise call sites that remain trusted. Publish one top-level theorem
   and its external assumptions for review. Sil-to-opcode compilation
   remains outside this target.

## How to spend the next verification effort

* **Integration.** Instantiate the local history proof on one actual
  typed successor. Record the retained code, actor order, state bytes,
  output index and runtime operations. Follow with
  [`Batch.distribute`](../../../tests/fixtures/emit/entry_range_outputs/app.ag)
  for a range with singletons on both sides. Include the zero-length case
  where permitted.
* **Dispatch.** [A call as a top-level condition](BranchCallSpec.lean)
  uses the current store after any number of preceding statements.
  [Ordinary statements](StatementCallSpec.lean) and [logical paths](LogicalReadsSpec.lean)
  cover root calls and nested Boolean operands. [One operand](SourcePointSpec.lean)
  uses the [actual retained invocation](ReaderCallSpec.lean) and
  [source call rules](SourceCallsSpec.lean). [Entry readers](EntryReadersSpec.lean)
  derive the call rules for these cases from the selected contract, the
  codec pass and common interpreter laws. Extend caller coverage through
  arbitrary expressions, branches, loops and helpers. Connect resolved
  methods to the inventory and covenant input order to the transaction.
* **Physical state.** [Unwrapped current-frame state](InlineStateSpec.lean)
  covers direct identifiers and scalar initializers. The [actor pass](ShellProgramSpec.lean)
  and [reached storage proof](ShellHitSpec.lean) give the layout for that
  same actor under projection and source encoding laws.
  Derive the remaining [materialized operands](DirectDemandSpec.lean)
  for wrappers, arrays, template reads and selectors. Verify assignments that
  name generated bindings separately, including observed virtual fields.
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
