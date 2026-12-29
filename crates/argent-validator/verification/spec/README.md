# Argent translation specification

The compiler proposes a translation. The validator compares it with the
resolved program. A build must stop if any required check fails. The useful
guarantee runs in one direction. A compiler may reject a valid program, but
an accepted translation must never authorize behavior the program forbids.

## 1. What we want to prove

Fix a build. Let $P$ be the resolved Argent app, $S$ its retained SilverScript
(Sil) syntax trees, $B$ the backend results and $A$ the runtime artifact.
Write $\mathrm{Accept}(P,S,B,A)$ when the [compiler checks](../../../../src/compiler/codegen/compile/validator.rs),
[artifact construction](../../../../src/compiler/codegen/artifact.rs) and
[final checks](../../../../src/compiler/codegen/emitter.rs) all succeed on
these same objects. Construction calls [`Artifact::check_consistency`](../../../argent-artifact/src/lib.rs),
which checks [actor frame separation](../../../argent-artifact/src/template_frames.rs).

Let $T$ be a complete transaction with its execution context, including
spent outputs and every input's SigScript. Each $T$ fixes the hidden
witnesses and any dispatch statements. Quantifying over all $T$ covers
hostile witnesses while caller and server still see the same bytes.

**Translation correctness for one step.** For entry $e$ at input $i$,
consider each covenant $C$ whose lineage $e$ trusts. Let $L_C$ be its
live outputs before $T$ and $R_C$ its current trust root. The
[lineage invariant](Routing.md#live-outputs) $I_{R_C}(L_C)$ must hold,
and every coin spent from $C$ must belong to $L_C$.

Write $\mathrm{ValidInputs}_e(T,i)$ when these conditions hold for every
such covenant. This assumes nothing about the new outputs.

For entry $e$ and its matching Sil entrypoint $f_e$, define

$$
\begin{aligned}
\mathrm{Preserves}(e,f_e)\iff{}&\forall T,i,x,\\
&\mathrm{ValidInputs}_e(T,i)\land\mathrm{SilSucceeds}(f_e,T,i,x)\\
&\quad\Longrightarrow\mathrm{ArgentPermits}(e,T,i,x).
\end{aligned}
$$

Here $x$ denotes the visible arguments. The premise requires that input
$i$ actually invokes $f_e$ with $x$ and succeeds. Permission includes
every restriction $e$ places on the outputs of $T$.
Conclusions involving other inputs, such as [dispatch agreement](Dispatch.md#agreement-and-limits),
also require those scripts to succeed in the same $T$ under the ledger rules.

**Release target · open.** Under the [assumptions](#assumptions), every
accepted build must admit a bijection $f$ from selected source entries to
retained entrypoints, matching owner and name as in §2. Formally,

$$
\begin{aligned}
\mathrm{Accept}(P,S,B,A)\ \Longrightarrow\ {}&
\mathrm{Agrees}(A,P,S,B)\\
&{}\land \exists f\in\mathrm{Matches}(P,S),\\
&\qquad\forall e,\ \mathrm{Preserves}(e,f_e).
\end{aligned}
$$

Here $\mathrm{Matches}$ is the set of these bijections. Agreement
means the artifact describes the same actors, layouts, calls, witnesses
and backend products specified below. One unauthorized spend would refute
preservation. Whether every permitted spend can succeed is a separate
question of availability.

**Lineage preservation.** Genesis supplies the initial invariant. Each
[typed step](Routing.md#induction-boundary) must preserve it. An authorized
handoff establishes it under a new root for the entire resulting live set.
Induction then supplies the input premise at every reachable step.
The [checked history proof](../CheckedHistorySpec.lean) carries this
invariant from any reachable checkpoint to the first declared handoff
under [explicit execution laws](Routing.md#checked-local-history).

**What Lean proves today.** [Each checked transaction](Routing.md#one-checked-transaction)
connects entry matching, input groups, output guards and local lineage.
The handoff transaction itself has a matched execution for every tracked
input. Approval of the new root stays external. [Review.lean](../Review.lean) lists the
individual claims. [Soundness.lean](../Soundness.lean) proves their
conjunction. [Remaining work](../Plan.md) includes deriving local operand
facts, relating source setup to the prelude, locating [dispatch calls](Dispatch.md#agreement-and-limits)
in the enclosing executions and establishing the full artifact correspondence.

Read [entry execution](Entries.md), [expressions](Expressions.md),
[dispatch](Dispatch.md) and [routing](Routing.md) for the behavioral rules.
Indices start at zero. $X\Vert Y$ concatenates lists or byte strings.
List equality preserves order and repetitions.

## 2. Actor and entry coverage

Checking two different functions of the same name against
different parts of the same rule would leave a gap.

For each selected actor $t$, let $E_t$ be its source entries and $F_t$ the
positions marked as entrypoints in $S_t$. Require the expected contract
name, $|E_t|=|F_t|$ and, for each $e=E_t[j]$,

$$
\left|\lbrace k\in F_t\mid
\mathrm{name}(S_t[k])=\mathrm{name}(e)\rbrace\right|=1.
$$

Resolution must return owner $t$ and slot $j$. All eight checks use the
unique target $f_e$ together with that declaration. They cover dispatch,
direct successors, leading expressions, peers, group shape, delegation,
output count and continuation ownership. A check may have no obligation
for a given entry.

If $n$ is the length of its body, the [full entry check](../../src/check/complete.rs)
requires a common boundary $b$ on that same function.

$$
0\le b\le n,\qquad
\mathrm{Prologue}(e,f_e,[0,b))
\ \land
\mathrm{Body}(e,f_e,[b,n)).
$$

No code can hide between these traversals. Combining them requires coherent
body readers, faithful actor equality and the same selected contract.

With unique source entry names per actor, these checks give a bijection
$E_t\to F_t$. Thus choosing any flagged target position $k\in F_t$
determines a source entry **before** the transaction is chosen. Its output
checks and authored suffix use that same retained body.

**Lean correspondence** · `program`, `entryCount`, `entryMatch`, `complete`,
[`selectedEntries`](../SelectedEntriesSpec.lean), [`checkedPaths`](../CheckedPathsSpec.lean)
and [`invokedEntry`](../InvokedSpec.lean). [Entry checks](../ReaderSpec.lean) ·
[Joined traversal](../CompleteSpec.lean) · [Reader assumptions](../SelectionSpec.lean)

## 3. Helpers and constants

Each authored helper must have a unique retained declaration with the
resolved name, parameter bindings, types and results. Let $\sigma_h$ bind
its parameters. Its **whole** body must satisfy the [statement relation](Expressions.md)
starting in $\sigma_h$, including nested blocks.

**Execution.** [Lookup](../HelperLookupSpec.lean) combines the function
and value checks on the same contract. A call to a resolved helper name
must select its checked body. With distinct parameter IDs, [binding
the arguments](../ParamRunSpec.lean) in each interpreter's own order
gives related initial frames when both read the same globals. Let $H_D(n,h,x,y)$ mean that
interpreter $D$ can call $h$ with arguments $x$ and return the list $y$
using at most $n$ nested authored calls, including $h$ itself.

$$
\\forall n,h,x,y,\\quad H_S(n,h,x,y)\\Longrightarrow H_P(n,h,x,y).
$$

At depth zero no authored call can run. At depth $n+1$, the [body
proof](../HelperRun.lean) uses the depth $n$ result for each nested
call. [Call forms](../CallFormsSpec.lean) keep arguments in order and
prevent a failed authored call from falling back to a primitive. The
[induction](../CallTreeSpec.lean) assumes shared primitives, the local
execution laws and live invariants at each depth. Those premises still
need to be established for the actual execution.

Conversely, each retained function must be an entry, an authored helper,
a declared dispatch helper, a required range helper or a referenced digest
helper. For every recognized digest call $c$,

$$
\mathrm{inEntry}(c)\ \land
\mathrm{arity}(c)=1\ \land
\left|\mathrm{helperMatches}(c)\right|=1.
$$

The [resolved declaration](../DigestCatalogSpec.lean) takes the authored
state type and returns one `byte[32]`. Its sole statement returns the
[digest](Expressions.md#digests) of its parameter. The caller's lookup
and the declaration check use the same slot of the same contract.

The [helper checker](../../src/check/helpers.rs) also checks generated bodies.
When a range is required, the contract must contain exactly one
`gen__checked_range_index`. Its parameters are two integers in index,
count order. The [fragment semantics](../HelperSpec.lean) reads their
actual names and evaluates the two guards and return. For every $k,c$,

$$
\mathrm{invoke}(k,c) =
\begin{cases}
k & 0 \le k \lt c,\\
\bot & \text{otherwise}.
\end{cases}
$$

Here $\bot$ means evaluation fails. [Helpers.lean](../Helpers.lean)
proves this equation for the unique retained function.

For each actor, the constant list must equal the concatenation of shared
constants, required imported templates, required fixed scripts and any
required current-template sizes. Check the initializers too. For bytecode
length $n$ and state span $[d,d+m)$ the two sizes are $d$ and $n-d-m$.
Both must fit the permitted nonnegative 31-bit range.

**Lean correspondence** · `helpers`, `helperValues`, `authoredCalls`, `preservation`,
`inventory`, `digestCatalog`, `rangeHelper`, `constants`. [Helper signatures and bodies](../ValueGateSpec.lean) ·
[Function origins](../InventorySpec.lean) · [Constant slots](../ConstantsSpec.lean)

## 4. State and public types

Let $G_t$ be the ordered generated routing fields and $D_t$ the ordered
storage fields after lowering the authored state. The physical layout is

$$
L_t=G_t\Vert D_t.
$$

For each selected actor slot $i$, let $t_i$ be its ID in $P$ and
$S[t_i]$ its retained contract. One [shell pass](../ShellProgramSpec.lean)
over the app must establish

$$
\forall i<|P.\mathrm{actors}|,\quad
\mathrm{Shell}(\mathrm{Read}(P,t_i,S[t_i])).
$$

The traversal obtains the ID and contract from the same tables as the
entry check. The reader projects the source, lowering plan, ordered
physical fields and retained constructor. Their fidelity to those
objects is an adapter assumption.

Constructor arguments, initialized contract fields and runtime fields must
agree slot by slot with $L_t$ under their respective naming and type rules.
For example, a generated template field precedes the user's balance in
storage but never becomes a member of the user's balance struct.

Preserve authored structs in the prescribed order. Follow them with exactly
the required named physical layouts in sorted order. For the merged Sil ABI,
let $U$ be the retained declarations and required aliases, $R$ the published
rows and $M(u,r)$ the exact layout and identity match. Require

$$
(\forall u\in U,\ \exists r\in R,\ M(u,r))
\ \land
(\forall r\in R,\ \exists u\in U,\ M(u,r)).
$$

All uses of a merged row must agree on its merge key. Equal field widths alone
do not justify merging distinct nominal types. Check the Argent schema
against its source declarations and storage representations as well.

**Lean correspondence** · `shellProgram`, `shell`, `schema`, `abi`.
[Actor layout](../ShellSpec.lean) · [Physical structs](../SchemaSpec.lean) ·
[Merged schemas](../StructsSpec.lean)

## 5. Calls and witness recipes

For each entry $e$, let $D$ be the optional dispatch parameter (zero or one
slot), $X$ the lowered authored parameters and $W$ the hidden witnesses.
Each slot includes its name and type. Require distinct names and

$$
\mathrm{params}_S(f_e)=\mathrm{params}_A(e)
=D\Vert X\Vert W.
$$

For an [authored argument](../EntryArgumentsSpec.lean) at position $j$,
the retained slot is $|D|+j$. Let $v$ be the VM's argument vector and
$x$ its visible part. The [checked prefix](Entries.md#replay-at-every-exit)
preserves every declared parameter. Given positional installation and
agreement of the signature and entry readers on those parameters, the
source reads

$$
G_{\mathrm{entry}}[X_j.\mathrm{name}]=v_{|D|+j}=x_j.
$$

The artifact's separate witness list must equal $W$. The retained entry
has no return slots or attributes. Dispatch metadata must match the
resolved signature according to the supplied reader.

Let $J$ index hidden arguments across entries and $R$ index recipes in the
checked inventory. The recorded recipe reference $\rho$ must be total and
onto.

$$
\rho:J\to R,\qquad \rho(J)=R,\qquad
\forall j\in J,\ \mathrm{Binds}(j,\rho(j)).
$$

A binding checks name, subject, purpose and permitted usage. Required
foreign template sites must supply both prefix and suffix, as bytes or
lengths according to use. Two slots can share a recipe. An orphan recipe
or a missing reference fails the check.

**Lean correspondence** · `signatures`, `entryArguments`, `witnesses`.
[Slot order](../SignatureSpec.lean) · [Recipe bindings](../WitnessSpec.lean)

## 6. App metadata and imports

Preserve the app name, open-lineage flag, selected actors, entry roles and
ordered delegate references. Each leader must list every delegate bound to
it in declaration order and no others. For each entry, compare the ordered
`consumes`, `emits`, `observes` and `spawns` descriptions, including group
identities, handle names, target actors and cardinality bounds.

Dependency identities must agree in order. Let $K$ be the distinct required
import keys $(\mathrm{app},\mathrm{actor})$. For the import map $I_A$ require

$$
\mathrm{dom}(I_A)=K,\qquad
\forall k\in K,\ I_A(k)=\mathrm{interface}_P(k).
$$

The interface includes state and fingerprint. Repeated references require
one row. Duplicate keys and empty groups are forbidden. This relies on
faithful identity comparisons, map lookups and counts.

**Lean correspondence** · `artifactCoverage`, `delegateRoles`, `interactions`,
`links`, `importKeys`. [Actor coverage](../ReaderSpec.lean) ·
[Interaction rows](../InteractionsSpec.lean) · [Import keys](../LinksSpec.lean)

## 7. Backend results

For each selected actor, the artifact must contain exactly its backend
bytecode and state span. Split the base script into prefix, state and suffix
as $p\Vert s\Vert q$. The span must fit. Its template
commitment is $H(p,q)$, using the supplied template hash operation.

A concrete context may fix the leading generated fields. Let $g$ be their
ordered encoded pushes in the concrete state, empty in the base case.
The bytes outside the state must remain $p$ and $q$. The receipt must use

$$
(\mathrm{prefix},\mathrm{suffix},\mathrm{hash})
=(p\Vert g,\ q,\ H(p\Vert g,q)).
$$

For example, fixing one field moves its encoded push into the committed
prefix. The proof checks agreement with the supplied backend results.
[`compiledFrames`](../BackendRootSpec.lean) connects the frame reader's
slot to the selected actor's retained contract via the ABI key and
the checked backend result. It assumes the base reader reports the actual
compilation of that contract. [`scriptExecution`](../ScriptRunSpec.lean)
requires that success on its frame at function position $k$ gives a
successful execution of the corresponding retained Sil body. This is
the Sil-to-opcode trust boundary. The statement readers must agree
on writes, nested bodies and returns. The [entry proof](Entries.md#entry-fallthrough)
derives normal exit from the validator's scan of that same body.

**Lean correspondence** · `backend`, `compiledFrames`, `embeddedInput`,
`scriptExecution`. [Base and context receipts](../BackendSpec.lean)

## Assumptions

* Parsing and resolution supply the intended program. The compiler invokes
  every required check on the same objects and propagates every failure.
  The frontend enforces [output value awareness](Entries.md#authored-body)
  and prevents [name capture in entries](Expressions.md#scope-and-statements).
* Readers expose the actual nodes, bindings, layouts, identities and results.
  Repeated reads agree. Any supplied layout or plan is a premise until
  checked independently. A generated name locates evidence. Its spelling alone
  cannot establish identity, scope or value.
* Extraction and its Rust models are faithful. The backend compiles the checked
  AST faithfully. The VM and ledger implement the assumed operations, ordering
  and authorization rules. Hash commitments bind the represented bytes.
* [Genesis and authorized migrations](Routing.md) establish the initial
  invariants. The source program itself may still contain a design error.
