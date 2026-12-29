# Entry execution

A covenant can spend several inputs in one transaction. Some act
independently. Others form a single transition in which one input leads
and the rest participate. The [six rules](../../../../docs/security-invariants/leader-delegate-input-groups.md)
below distinguish these cases.

Fix a transaction $T$ and a covenant ID $C$. In transaction order, let
$I_C$ list the input indices carrying $C$ and $O_C$ the indices of its
continuation outputs. Genesis outputs are separate. Put $\ell=I_C[0]$
and let $i\in I_C$ be the executing input. These are absolute indices.
For example, $\ell$ can be input 7.

The ledger gives each continuation exactly one authorizer. Write

$$
a:O_C\to I_C,\qquad
U_i=\lbrace o\in O_C\mid a(o)=i\rbrace,\qquad
O_C=\bigsqcup_{i\in I_C} U_i .
$$

Keep transaction order when indexing $U_i$. An ordinary entry authorizes
its own $U_i$. An ordinary entry with `consumes` coordinates the group,
even when its range can be empty. A delegate names a leader actor.
An actor can both lead delegates and declare delegates of its own.

Each execution claim in [Review.lean](../Review.lean) assumes acceptance of
the relevant checks and successful execution under the specified guard
semantics. Applying it to a transaction requires faithful observations
of its indices, counts and actor identities.

## Rule 1 · Actor identity

For every input handle $h$ with declared actor $t_h$ and selected slot $k$
in its covenant $D$, require

$$
\mathrm{actor}(T,I_D[k])=t_h.
$$

Authenticate the expected template or fixed script as specified in
[routing](Routing.md). A template check relies on the lineage invariant
for correct state encoding. The same script can expose several entrypoints.
Rules 2, 3 and 6 constrain which of them can run together.

**Lean correspondence** · `readerPeers`, `readerDelegate`, `frameIdentity`.
[Actor reads](../ReaderSpec.lean) · [Frame separation](../Semantics.lean)

## Rule 2 · Delegate shape

A delegate at $d$ naming leader actor $t$ requires

$$
|I_C|\ge 2,\quad d\ne\ell,\quad
\mathrm{actor}(T,\ell)=t,\quad U_d=\varnothing .
$$

The source disallows `become` and `spawns` in a delegate. Given the
checked alternatives for the authenticated input at slot zero, it must
run a coordinated entry. A delegate cannot run first and a solo entry
cannot admit $d$.

**Lean correspondence** · [`delegatePair`](../DelegatePairSpec.lean).
Use one accepted build and one faithful VM view of $T$. Project the
ledger onto $C$, preserving absolute indices. Only spends of $C$ are
tracked. Genesis outputs have no continuation authorizer. Assume the live
set is initialized, the frame and lock binding assumptions hold, and
**every** tracked input has a `Valid` execution in the same run table.
Write $e_j$ for the matched entry at $j$ and $t(e,j)$ for the actor
resolved at consume ordinal $j$ of $e$. A successful delegate implies

$$
\mathrm{owner}(e_\ell)=t(e_d,0),\qquad
\mathrm{coordinated}(e_\ell),\qquad U_\ell=O_C.
$$

* [`delegateAccess`](../DelegateRulesSpec.lean) follows the binding of
  $\ell$ to the executed check and proves $d\ne\ell$, $|I_C|\ge 2$ and
  $|U_d|=0$. The check uses the handle from this source entry.
* [`delegateTarget`](../DelegateTargetSpec.lean) and
  [`peerIdentity`](../PeerIdentitySpec.lean) identify the actor in the
  other execution. A fixed self comparison uses the active lock. A
  plain state read suffices only when the admitted app has one actor.
  A different fixed actor needs its live script alias. A template read
  needs the retained state width and the route field or table slot
  supplying the live digest. The [local proof](../DelegateTargetSpec.lean)
  uses both operand facts at the reached statement. The [transaction
  proof](Routing.md#fixed-input-reads) derives the fixed script.
* [`delegateRole`](../DelegateRoleSpec.lean) finds a reference at ordinal
  zero on the named leader. [`leaderEntry`](../LeaderEntrySpec.lean)
  excludes a delegate at $\ell$ by the index inequality and a solo entry
  by the group size. Rule 5 then gives $U_\ell=O_C$.

## Rule 3 · Input group closure

Let $n_j$ be the actual cardinality of declaration $j$, counting from zero.
A singleton has $n_j=1$. At most one range $r$ is allowed. For a
coordinated entry with $q$ singletons, require

$$
i=\ell,\quad |I_C|=1+\sum_j n_j,\quad
L_r\le n_r=|I_C|-1-q\le R_r\quad\text{if a range exists}.
$$

For member $s$ of declaration $j$, define its slot by

$$
k_b(j,s)=b+\sum_{h\lt j} n_h+s,\qquad 0\le s\lt n_j .
$$

Use $b=1$ for consumed inputs. This visits every position after the
leader exactly once. An empty range consumes no slot. Singletons after
it still occupy the next available positions.

An ordinary entry without `consumes` on an actor named as a leader
requires $|I_C|=1$. Other ordinary entries can batch subject to Rule 6
and the [server position rule](Dispatch.md#server-position).

[`inputOrder`](../InputOrderSpec.lean) constructs $I_C$ by keeping
the absolute transaction index of each input carrying $C$. For a
tracked input $i$ it proves $\exists!p,\ I_C[p]=i$. The
[syntax proof](../GroupShapeSpec.lean) identifies the operands of
`OpCovInputCount` and `OpCovInputIdx`. [`executedGroups`](../GroupTraceSpec.lean)
uses this same list to justify the observed group size and position.
[`groupSource`](../GroupSourceSpec.lean) derives the position rule and
fixed group size from the source declaration. For a range, the position
rule holds even if the range is empty. Bounds on its size require the
separate range check.

### Closure for all consumed inputs

Fix a coordinated entry $e_\ell$. Write $m$ for its declaration count.
Without a range, $K_j=\{j+1\}$ for declaration $j$. With a range at
$r$ of actual length $n=|I_C|-m$, its positions and those of the
surrounding singletons are

$$
K_j=
\begin{cases}
\{j+1\} & j\lt r,\\
\{r+1,\ldots,r+n\} & j=r,\\
\{j+n\} & j\gt r .
\end{cases}
$$

The middle set is empty for $n=0$. Suppose a range `B` lies between
singletons `A` and `C`. Two `B` inputs put `C` at position 4. No `B`
inputs put `C` at position 2. These are positions within $I_C$, even if unrelated
transaction inputs separate the members.

For each $1\le k\lt |I_C|$ there is exactly one $j$ with $k\in K_j$.
Let $u=I_C[k]$ and write $D_u$ when the actor at $u$ declares a delegate.
Under the execution assumptions of Rule 2,

$$
\begin{aligned}
\mathrm{owner}(e_u)&=t(e_\ell,j),\qquad U_u=\varnothing,\\
D_u &\Rightarrow \mathrm{kind}(e_u)=\mathrm{Delegate}\\
&\quad\land\ t(e_u,0)=\mathrm{owner}(e_\ell).
\end{aligned}
$$

[`inputClosure`](../InputClosureSpec.lean) proves the two directions
with one table of VM events. Each record fixes the function, runtime
and initial and final stores. Uniqueness of intermediate traces is
not required.
The coordinator owns all continuations.
Each peer's actor is identified from its checked input. Rule 6 excludes
an ordinary substitute on a peer with delegates, then Rule 2 identifies
the coordinator from that peer's own check.

* [Fixed groups](../SingletonPairsSpec.lean) use one lookup per handle.
  A singleton can name a stateful actor.
* [Ranged groups](../RangeGroupSpec.lean) derive $n$ and both bounds
  from the executed count, including bounds given by named constants.
  [Singleton lookups](../RangeSidesSpec.lean) count from the front or end.
  The [loop](../PeerScheduleSpec.lean) visits $0$ through $n-1$.
  [Each iteration](../RangeItemsSpec.lean) checks the absolute input
  at position $r+1+s$. [Slot coverage](../PeerPartitionSpec.lean)
  proves uniqueness and excludes gaps.

The proof assumes agreement of the actor table, the target semantics
of group lookups, arithmetic and loops, and [live template operands](../DelegateTargetSpec.lean).
The [fixed input proof](../InputSiteSpec.lean) supplies the script at each
executed singleton and range check. For a template check in a range
with minimum zero, the lengths may come from named bindings or directly
from the prefix and suffix. Each executed check still reads the generated
template tag.

**Lean correspondence** · `readerGroup`, `inputGroup`, `soloLeader`,
`readerPeers`, `peerSlots`, `peerRange`, `peerTraversal`, `aroundRange`.
[Group checks](../ReaderGroups.lean) · [Slots and traversal](../Semantics.lean)

## Rule 4 · Authorized outputs

For an ordinary entry, measure $N=|U_i|$ with `OpAuthOutputCount(i)`.
With $q$ singleton outputs, require

$$
\begin{cases}
N=0 & \text{for no continuations},\\
N=1 & \text{for a dynamic handoff},\\
N=q & \text{for fixed declarations only},\\
L_r\le N-q\le R_r & \text{with a range}.
\end{cases}
$$

For fixed counts compare the active input's count directly to the
literal. Both range bounds must use the same count binding. Map each
member to $U_i[k_0(j,s)]$ via `OpAuthOutputIdx`. Validate its
[successor](Routing.md) at that output. Independent inputs can therefore
enforce different output counts in one batch.

For a typed list, let $m$ be the number of current output declarations
in the checked prelude. Let $G(r)$ be the resolved ordinal of route
$r$ for a current output, and $m$ for a foreign or missing route.
The [validator](../../src/check/body.rs) checks each $g<m$ on the last
statement. A `become` must contain a route with $G(r)=g$. A block must
end that way, and both arms of an `if` must do so. For $m=0$ this
condition is vacuous. Duplicating one name cannot cover another.

The [static proof](../TerminalGateSpec.lean) derives this coverage from
acceptance. The [execution proof](../TerminalSpec.lean) uses the same
$G$ on the taken arm. On normal exit, the [trace](../AuthTraceSpec.lean)
$H$ records the source route and incoming store for each reached local
check. Thus

$$
\forall g < m,\quad \exists (r,s)\in H,\quad G(r)=g.
$$

The [reader](../../../../src/compiler/codegen/compile/validator/body.rs)
must report the resolved ordinals faithfully. The check establishes
coverage, not uniqueness. The [entry check](#entry-fallthrough)
rules out an early return before the route.

The [slot scan](../ScanSlotsSpec.lean) recovers the source read at each
collected index, counting from the end for trailing singletons.
The [path proof](../TracePathsSpec.lean) locates the reached route in
the entry's ordered transport inventory. The [partition](../SlotPartitionSpec.lean)
$U_0,\ldots,U_{m-1}$ lists authorized **ordinals** by declaration.
Fixed declarations give singletons. A range gives a consecutive list,
possibly empty. Their concatenation is $[0,\ldots,N-1]$, so every
authorized ordinal has a group and an offset in that group.
For each group the source requests the absolute transaction indices
obtained by mapping `OpAuthOutputIdx(i, ·)` over its ordinals. Every
lookup is defined by the ledger. The [mapping](../IndexMapSpec.lean)
therefore preserves group lengths and offsets, including an empty range.

At the authored boundary, a singleton's generated index must hold
the absolute ledger position. A range's generated count must hold
$N-(m-1)$, where $m$ is the declaration count. The
[prelude proof](../OutputEnvSpec.lean) executes the checked initializer,
uses the stable binding scan to rule out intervening writes and derives
both values. For a leader with an explicit list, the two readers must
agree on the names, order and which handle, if any, is a range.
[`outputDeclarations`](../DeclaredOutputsSpec.lean) derives the range
position and declared count from the checked forms. The all-singleton
case uses $m$ as the sentinel.

[`liveOutputs`](../OutputReadySpec.lean) obtains the partition at that
entry. [`pathExecution`](../PathRunSpec.lean) uses a normal run of the
whole body. It [recovers the guards](../GuardTraceSpec.lean) and restricts
the suffix to stores [reached after this prefix](../SuffixScopeSpec.lean).
[Nested preservation](../NoWriteRunSpec.lean) carries the indices to each
use, including later iterations. The [source demand](../SourceSlotsSpec.lean)
computes its indices independently from declaration order and the ledger.
The [replay](../EntryOutputsSpec.lean) proves agreement at the reached
local routes. Foreign outputs still require their own binding evidence.

[`guardPrimitives`](../GuardPrimitivesSpec.lean) derives the guards
from individual Sil operations. At each top-level declaration the
[entry stack](../EntryFrame.lean) is empty, so the two comparisons
read the count just installed. Integer equality here concerns the
count and its literal. Other equalities can compare byte strings.
[`leaderCountCases`](../EmptyGuardSpec.lean) gives the two cases
without typed handles, including $N=1$ at an open handoff.

For an output at absolute position $j$, count every preceding payment
when computing $j$, even if it has no authorizer. [`ledgerPositions`](../LedgerProjectionSpec.lean)
proves this lookup agrees with filtering by the active input's spent
outpoint, assuming distinct spent outpoints. For example, with $b$
unrelated payments before a single successor $u$ and any number after,
[`displacedSuccessor`](../DisplacedSpec.lean) gives $U_i[0]=b$ and
$T.\mathrm{outputs}[b]=u$.

**Lean correspondence** · `scannedSingletons`, `scannedRange`, `scannedOutputs`,
`slotReads`, `nestedPreservation`, `outputBindings`, `orderedGroups`, `absoluteIndices`, `tracedRoutes`, `outputPartition`, `authoredTrace`, [`terminalGate`](../TerminalGateSpec.lean), [`namedOutputs`](../TerminalSpec.lean),
`readerOutputs`, `outputCount`, `exactOutputGuard`,
`outputSlots`, `readerSuccessor`. [Count and direct guards](../ReaderSpec.lean) ·
[Output slots](../Semantics.lean) · [Route traversal](../BodyRouteSpec.lean)

## Rule 5 · Continuation ownership

For a coordinated entry the required property is

$$
\forall o\in O_C,\quad a(o)=\ell .
$$

Rule 3 puts the active input first. Bind $C$ to that input's covenant ID
and check `OpCovOutputCount(C) == OpAuthOutputCount(this.activeInputIndex)`.
The partition above gives

$$
|O_C|=|U_\ell|
\ \Longrightarrow
\sum_{i\in I_C,\ i\ne\ell}|U_i|=0
\ \Longrightarrow
\forall i\in I_C,\ i\ne\ell\Rightarrow U_i=\varnothing .
$$

Each summand is nonnegative. If the authorizers are $[7,7]$ and the
leader is 7, both counts are 2. For $[7,11]$ they are 2 and 1, so the
guard fails. With no continuations the property holds vacuously.

**Lean correspondence** · `ownership` uses the [projected guard](../Rule5.lean).
`readerOwnership` uses the [retained Sil nodes](../ReaderRule5.lean).
[`executedOwnership`](../OwnershipTraceSpec.lean) obtains the comparison
from the actual run. [`leaderAuthorizer`](../CoordinatedInputSpec.lean)
maps the authorizing outpoints back to absolute input positions.

### Joint execution of Rules 4 and 5

Fix one checked build, one matching input script and one normal VM
execution at position $i$. Under the [reader and VM laws](../OutputRulesSpec.lean),
`entryPayments` recovers a source entry $e$ for the invoked function.
On that same run it proves

$$
\begin{aligned}
&\mathrm{CountAllowed}(e,|U_i|)\\
&{}\land \bigl(\mathrm{Coordinated}(e)\Rightarrow
  \forall o\in O_C,\ a(o)=i\bigr).
\end{aligned}
$$

The count is zero for a delegate and follows Rule 4 for a leader.
This includes a dynamic handoff's count. With the input operations
above, [`entryGroups`](../GroupRulesSpec.lean) also proves
$\mathrm{Coordinated}(e)\Rightarrow i=\ell$. The
[routing proof](Routing.md#checked-local-history) addresses the scripts
and state of typed successors.

## Rule 6 · Zero-continuation position

Let $m(e)$ be the minimum permitted by Rule 4. For an otherwise batchable
ordinary entry $e$ on an actor that declares a delegate, require

$$
m(e)=0\ \Longrightarrow\ i=\ell .
$$

This includes spawn-only entries and a range with minimum zero and no
fixed outputs. A spawn creates a new covenant.

Suppose a later input of a coordinated group tried an ordinary entry on
such an actor. If $m(e)\gt 0$, Rule 5 forbids the required continuation.
If $m(e)=0$, the position guard forbids that slot. Rule 3 already
excludes ordinary entries that must lead or run alone. This eliminates
ordinary substitutes without identifying a unique delegate entry.

**Lean correspondence** · `readerGroup`, `inputGroup`, `noOrdinarySubstitute`.
[Position checks](../ReaderGroups.lean) · [Combined claims](../Review.lean).
In [`entryGroups`](../GroupRulesSpec.lean), let $D_i$ mean the actor
selected at $i$ declares at least one delegate. The same ledger and
execution used for Rule 4 give

$$
i\ne\ell\ \land\ D_i\ \land\
(\forall o\in O_C,\ a(o)=\ell)
\ \Longrightarrow\ \mathrm{kind}(e_i)=\mathrm{Delegate}.
$$

The ownership premise follows by applying the coordinated case at
$\ell$. The actor selected at $i$ must still be authenticated against
the leader's requested handle.

## Checking the generated entry

Let $b$ mark the start of the authored body in a retained entry of length
$N$. The generated prefix has boundaries $0=p_0\le\cdots\le p_8=b$.
Each section takes $[p_j,p_{j+1})$ in order.

1. Dispatch and any explicit server position guard.
2. Template bindings.
3. Generated locals and their aliases, checked over the same interval.
4. Current inputs.
5. Observations.
6. State expansions.
7. Authorized outputs.
8. Spawns.

For the state expansions $X$ in this entry, let $F(x)$ be the list
of unpacked fields of $x$. [`expansionCursor`](../ExpansionCursorSpec.lean)
proves

$$
p_6 = p_5 + \sum_{x\in X}(1+|F(x)|).
$$

Each term counts one digest check and one statement per field.
This fixes the interval. Correct field decoding is a separate obligation.

A required stable local must have a top-level initializer of the expected
name and type before use. Every other statement must pass the preservation
test for that name. This prevents a later check from referring to a
different binding, assuming the test models Sil scope faithfully.

**Lean correspondence** · `prologue`, `currentLocals`, `currentInputs`,
`currentOutputs`, `binding`. [Boundaries](../PrefixSpec.lean) ·
[Current covenant](../CurrentSpec.lean) · [Stable bindings](../ReaderSpec.lean)

### Observations and spawns

For each observed covenant $D$, check the identity, bounds, slots and cache
writes against $I_D$ and $O_D$ separately, using $k_0$ on each side.
An observed input range with minimum zero cannot guarantee a template.

For a spawn with $n$ outputs at indices $j_0,\ldots,j_{n-1}$, check the
declared bounds and the ordered commitment

$$
\begin{aligned}
x&=\mathrm{header}(\mathrm{outpoint}(i),n)
\Vert\mathrm{record}(j_0)\Vert\cdots\Vert\mathrm{record}(j_{n-1}),\\
\mathrm{covID}(j_0)&=\mathrm{blake2bWithKey}(x,\texttt{CovenantID}).
\end{aligned}
$$

Each record encodes the output index, value, script version zero, length
35 and script bytes $[2,37)$. First indices increase strictly across
spawn groups. Within a group containing a range, the script also checks
that each successive index is greater than the previous one.

Why is the guard on $j_0$ sufficient? The ledger computes the genesis ID
from the authorizing outpoint and **all** outputs carrying that ID, in
ascending index order. Assuming the commitment binds its preimage, the
list used by the script must match the ledger's list exactly. This rules
out omissions, additions and reordering even for fixed groups without
pairwise index checks.

**Lean correspondence** · `observations`, `spawn`.
[Observation groups](../ObservedSpec.lean) · [Spawn encoding](../SpawnSpec.lean)

### Authored body

For $m$ source steps, require boundaries $b=q_0\le\cdots\le q_m=N$.
Step $j$ accounts for exactly $[q_j,q_{j+1})$. Two markers take no
statements, so $q_{j+1}=q_j$.

* `unrestricted(next.value)` acknowledges an intentionally unconstrained
  value. The [body checker](../../src/check/body.rs) matches the call name
  alone, without resolving the callee or inspecting the argument. The
  [frontend](../../../../src/compiler/model/outputs.rs) checks the argument
  and enforces output value awareness. This policy lies outside the
  translation guarantee.
* `unsafe become next` must name the declared dynamic output. The prelude
  already binds the single authorized continuation under Rule 4. Any
  restrictions on its script come from the authored code.

[`entryScope`](../EntryScopeSpec.lean) proves that the checker restores
the incoming lexical depth and all previously active declarations.
At execution time [block exit](../EntryLifetime.lean) must restore the
same names on both sides even when the statement counts differ.

[Execution across these spans](../SpanRunSpec.lean) composes local
proofs. If one span returns, both executions must return the same values
there. Only normal exit supplies the related stores for the next step.
The [composition proof](../SpanRun.lean) splits the retained execution at
the checked cursors.

For a normally completed sequence $X$ and retained statements $Y$,
let $c_i$ be the checked cursor at source position $i$. For every
$i\lt |X|$, [`spanFocus`](../SpanFocusSpec.lean) gives intermediate
stores satisfying

$$
\mathrm{Run}(X[0,i),\rho_0,\rho_i)
\land \mathrm{Run}(Y[0,c_i),\sigma_0,\sigma_i)
\land \rho_i \sim_{\Gamma_i} \sigma_i.
$$

The remainders execute from these same stores and finish in related
stores. A marker may leave the cursor unchanged. A single binding can
advance it by several statements.

For the [authored entry](../EntryFocusSpec.lean), `entryFocus` retains
the prelude run as well. If statement $i$ is an `if`, the proof recovers
the executed condition operand and the selected arm in $\sigma_i$.
The comparison uses the scope at $i$, including locals declared earlier.

Suppose the selected arm is an ordinary authored block $Y$.
For each $j<|Y|$, [the block proof](../ArmFocusSpec.lean) locates
the checked span at $j$ and recovers the related stores after both
prefixes of this block. These stores still include block-local names.
The retained span has an executed first statement if its length is
positive. The proof treats a nested `else if` separately from a block.

For a [Sil statement list](../EntryTreeSpec.lean) the proof covers ordinary
heads, markers, bindings and nested control. A loop reuses its checked
body on every iteration. The lexical depth bound counts syntax nesting
and places no bound on the number of iterations. This result applies
to service prefixes as well. It assumes local execution laws, the live
invariant and call preservation.

[Authored entry replay](../AuthRunSpec.lean) starts at the checked boundary
$b$. For related incoming stores, successful execution of the suffix
$S[b:]$ implies a source execution with the same return values or equal
global bindings on fallthrough. In an `if`, evaluation of the source
condition selects the arm that actually ran. Untaken arms contribute
no effects. A reached `become` executes every listed route in order.

### Replay at every exit

Let $X_e$ be the authored statements of the matched entry. Let $D_e$
be its source effects. For a leader declaring a typed list, use the
[declared indices](../SourceSlotsSpec.lean), [direct demands](Routing.md#direct-routes-in-a-typed-entry)
and the [authored inline state](Routing.md#inline-state-in-the-current-frame).
For a delegate, a leader with no local continuations or a dynamic handoff,
retain the original effects. A typed range with zero actual outputs
still uses the typed rule.

Given [entry setup](../PathRunSpec.lean) and the
[local operation laws](../ExitReplaySpec.lean), every matched normal
execution with final Sil store $\tau'$ has a source execution

$$
\exists \sigma',\quad (X_e,\sigma)\Downarrow_{D_e}\mathrm{next}(\sigma')
\land \forall l,\ G_{\sigma'}(l)=G_{\tau'}(l).
$$

Here $G$ is the named store. The input $\sigma$ has an empty local stack
and the named values left by the checked prefix.
Let $N$ be the union of the retained contract's field names and the
entry's parameter names, including hidden parameters. The
[prefix check](../../src/check/prefix.rs) [scans](../IncomingSpec.lean)
$S[:b]$ for writes to each name in $N$, including writes in nested
statements. For a [matched input](../CheckedSpendSpec.lean) with
initial Sil store $\tau_0$, [prefix preservation](../PrefixGlobalsSpec.lean)
gives

$$
\forall l\in N,\quad G_\sigma(l)=G_{\tau_0}(l).
$$

For example, a temporary introduced to hold an output index cannot
shadow an argument. This proves preservation of the incoming values.
Their initial installation and the generated bindings outside $N$
still require agreement with the source interpretation.

The [same replay](../EntryWindowSpec.lean)
witnesses fallthrough and agreement on all final named bindings.
[`exitReplay`](../ExitReplaySpec.lean) applies the
same suffix partition in all four cases. For example, an entry can
require a signature and then authorize a dynamic output. A valid
count alone would say nothing about that signature. Replay includes
the authored `require` even though `unsafe become` emits no statement.

### Entry fallthrough

Let $S$ be the whole retained entry body. The [complete check](../../src/check/complete.rs)
requires every statement to pass the [fallthrough scan](../../src/ast.rs)
with no protected name. The scan descends into blocks, both arms of
a conditional and loop bodies. A `return` fails the scan. A call can
return to its caller, so this restriction leaves helper bodies alone.

For coherent statement readers, [`entryFallthrough`](../NoWriteRunSpec.lean)
proves the following for any initial state $\sigma$ and successful
Sil outcome $o$.

$$
\mathrm{Scan}(S)\land\mathrm{Run}(S,\sigma,o)
\Longrightarrow
\exists \sigma',\quad o=\mathrm{next}(\sigma').
$$

A failed requirement gives no successful run. A successful run must
reach the end even when a loop executes several times. The
[VM proof](../ScriptRun.lean) applies this to the body at the selected
function position.

[`retainedLineage`](../EntryRunSpec.lean) starts with the **whole**
retained body and a normal exit. Its [proof](../EntryRun.lean) splits
that execution at $b$. In entry mode, starting with empty local stacks
and the checked entry scope, [`entryStack`](../EntryFrameSpec.lean)
reduces the required store relation to agreement on named reads after
$S[:b]$. Establishing those values still requires the input, argument
and prelude semantics. Under that agreement and the local execution laws,
the remaining run supplies the source trace used for [lineage](Routing.md#induction-boundary).
A reached service uses the payload at its own input. Its
[lambda](Dispatch.md) supplies both the answer and the store for
subsequent statements. Each reached route supplies its [ordered output
checks](Routing.md#retained-checks) from the executed span. This needs
the prelude's live bindings and the interpretation of the physical
state and template arguments.
[Scope restoration](../AuthLifetimeSpec.lean) assumes that declarations
inside route expansions introduce only private scratch names.

An ordinary Sil step takes one statement and `bind_input` takes four.
Typed `become` and foreign routes take the spans required by their
[successor checks](Routing.md#retained-checks). Recurse into child blocks,
including both conditional arms. Check [operands](Expressions.md) in scope
at each step, including inside routes and [service blocks](Dispatch.md).

**Lean correspondence** · `bodyPartition`, `bodyOperands`, `preservation`,
[`entryValues`](../EntryValueSpec.lean), [`entryStatements`](../EntryTreeSpec.lean),
[`authoredBody`](../AuthRunSpec.lean).
[Steps](../BodySpec.lean) · [Scopes](../OperandSpec.lean) · [Walk](../PreservationSpec.lean)

For the leading run of source `require` statements, keep the supported
projections $r_1,\ldots,r_k$. Skip unsupported expressions and stop at the
first other statement. Match target requirements in order. Each intervening
statement must fall through and preserve the parameter environment $\rho$.
Under the execution and projection laws, including correct amount reads,

$$
\mathrm{success}(T,i)\ \Longrightarrow
\forall j\in\lbrace 1,\ldots,k\rbrace,\quad
\mathrm{eval}_\rho(r_j)=\mathrm{true}.
$$

**Lean correspondence** · `readerRequirements`, `expressionValue`.
[Leading requirements](../ReaderSpec.lean) · [Modeled evaluation](../Semantics.lean)

**Open.** Derive these premises from full execution and preserve every
source requirement on every path, including expressions outside this model.
