# Routing and lineage

A typed continuation of covenant $C$ must lock to the declared actor
and carry the right templates for its next spend. Fix the resolved app
$P$, retained Sil $S$ and artifact $A$ of the [same build](README.md).

## Actor identity

For actor $t$, split bytecode $b_t$ in $A$ at state offset $a_t$ and
width $w_t$. Require $a_t+w_t\le |b_t|$ without overflow. The remaining
prefix and suffix form the frame $F_t=(p_t,q_t)$. Writing $\Vert$ for
concatenation, the set of possible redeem scripts is

$$
\mathcal R_t=\lbrace p_t\Vert s\Vert q_t\mid |s|=w_t\rbrace.
$$

Require $\mathcal R_t\cap\mathcal R_u=\varnothing$ for distinct local
actor positions $t,u$. No complete script can fit both frames, even with
arbitrary state bytes. State validity is a separate obligation.

**Lean correspondence** · `frameReader`, `frameSpan`, `frameIdentity`
in [Review](../Review.lean) cover [frame separation](../Semantics.lean)
and [artifact reads](../ReaderFrames.lean). For a local root,
[`localFrameIdentity`](../RootFramesSpec.lean) transfers this result to
the lineage plan. Each admitted actor must map to its own artifact slot
with the same static bytes and width. The two orders may differ.

## Fixed scripts

Let $K$ be the versioned P2SH construction and $N_t$ the number of physical
fields, including generated routing fields. For actor $u$ consuming or
becoming an in-app target $t$, define

$$
\mathrm{needsFixed}(u,t)\iff t\ne u\land N_t=0.
$$

When this holds, `consumes` and typed `become` require the target's script
constant. An explicit `bind_input(t, i)` with a fixed actor also requires
that constant. Repeated uses in one contract share a single declaration.

For every in-app fixed constant, check that the completed target artifact
has zero runtime fields and $w_t=0$. The constant's width and bytes must
match $K(b_t)$ exactly. This check includes targets used only for outputs
or dispatch. Linked scripts are checked against the supplied import bytes.

The prelude initializes a 37-byte script local from the constant.

* For a fixed consume, the local must be stable, unshadowed and initialized
  before binding the covenant ID. Matching the peer assumes faithful actor
  ID comparison.
* For a direct fixed successor, the local must precede the output index,
  which precedes the script check. The [route projection](../RouteOutputSpec.lean)
  uses that lock in `FixedOperands`.
* For fixed [`bind_input`](Dispatch.md#script-binding), the guard must
  reference the expected script local.

**Lean correspondence** · `constants`, `fixedProgram` cover the
[required slots](../ConstantsSpec.lean) and [in-app checks](../FixedSpec.lean).
`currentLocals` checks [script initializers](../CurrentSpec.lean).
`fixedPeer`, `fixedLocal`, `readerSuccessor` cover [bindings and guards](../ReaderSpec.lean).
For a declaration accepted by the stable binding scan,
[`installed`](../StableLocalSpec.lean) proves that successful execution
reaches its initializer and preserves its value at each later top-level
statement. The initializer check alone does not imply this property.

For fixed successors and `bind_input`, the separate [alias scan](../AliasScanSpec.lean)
protects the constant until initialization and the local everywhere else.
For a local $l$ copied from constant $c$ at position $p$, let $G_0$ be
the initial store. The two scans cover the same positions. At $p$
the declaration reads a bare identifier, so it cannot be a length
alias initialized by an `int` cast. Reading the same declaration fixes
both $l$ and $c$. The [constant scan](../ConstantLookupSpec.lean)
proves that $c$ has a unique declaration in this retained contract.
Given initialization from this declaration and faithful lookup,
[`fixedAtUse`](../FixedEnvSpec.lean) proves

$$
G_0[c]=K(b_t) \Longrightarrow
G_s[l]=K(b_t)
$$

at every reached site $s$ after the prelude, including inside a branch
or loop. [`entryFixed`](../EntryFixedSpec.lean) uses the selected
contract's two scans over the same interval. Their end precedes the
authored suffix by the [section bounds](Entries.md#checking-the-generated-entry).
The [write check](../AliasGuardSpec.lean) also uses entry fallthrough
because the alias scan alone permits a return.

For an in-app script, [`artifactLock`](../ArtifactLockSpec.lean) derives
the lock value from the fixed-script, backend and frame checks. Let
$C(u)$ be the generated script constant name for actor $u$ in $P$.
Assume $t$ is local and $\forall u\in P,\ C(u)=c\iff u=t$.
The fixed checker must have checked the unique declaration of $c$
against $t$. Its state span has width zero, so $b_t=p_t\Vert q_t$.
At every reached suffix statement,

$$
G_s[l]=K(p_t\Vert q_t).
$$

This uses agreement of the two artifact readers on bytecode and span
length, versioned P2SH encoding, and Sil initialization and lookup of
literal constants. For an executed [direct check](../RouteGuardSpec.lean)
of a fixed route naming $l$, the same proof gives

$$
\exists j,u,\quad \mathrm{Slot}(G_s,r,j) \land T.\mathrm{outputs}[j]=u
\land u.\mathrm{lockingScript}=K(p_t\Vert q_t).
$$

Here $r$ is the checked location for a singleton or one range iteration.
The guard uses the actual store of that iteration.

### Fixed input reads

A delegate can check its leader in the prelude. A leader can check a
peer inside a loop. Let $G_0,G_f$ be the initial and final stores of
the complete entry and $l$ the generated script local. Its declaration
is the only write. At every reached statement $s$, [this implies](../UniqueWriteSpec.lean)

$$
G_s[l]\in\{G_0[l],G_f[l]\}.
$$

Assume $G_0[l]$ is unbound. A [successful read](../FixedReadSpec.lean)
then gives $G_s[l]=G_f[l]=K(p_t\Vert q_t)$. This also rules out a
successful read before initialization. [`inputSite`](../InputSiteSpec.lean)
applies the result to either direction of the check for a distinct
fixed actor $t$. The resolved handle and the prelude must identify the
same local and unique constant for $t$. Literal initialization, lookup
and the byte-array cast must preserve the script bytes.

### Direct routes in a typed entry

Let $J(x)$ be the ordered output indices of local route $x$ in a
reached arm. Write $K_i$ for the active input lock and $K_j'$ for
output $j$'s lock. Under the [transaction assumptions](#one-checked-transaction),
every $j\in J(x)$ satisfies

$$
K_j' =
\begin{cases}
K_i & \text{exact self or active-script reuse},\\
K(p_t\Vert q_t) & \text{fixed destination }t.
\end{cases}
$$

An empty range imposes no lock comparison. A nonempty range uses
the same fixed script at every iteration, even when other locals change.

[`directDemand`](../DirectDemandSpec.lean) sets the source demand from
the resolved destination. [`directSite`](../DirectSiteSpec.lean) derives
the check at each live guard. The [body reader](../../../../src/compiler/codegen/compile/validator/body.rs)
and [transport reader](../../../../src/compiler/codegen/compile/validator/transport.rs)
must report the same recipe. For a fixed route the
[actor-use reader](../../../../src/compiler/codegen/compile/validator/current.rs)
must report the corresponding distinct fixed actor, script name and
unique constant name. Filtering those uses finds the declaration.
Its position need not equal the actor ordinal. No lock value is supplied
by these reader assumptions. Linked actors and dynamic hashes are
outside this result.

### Inline state in the current frame

Consider a local singleton whose storage and physical layouts both
preserve the source state. The retained call is `validateOutputState`
with no wrapper or selector. Let $G$ be the incoming source store and
$e$ the state expression. The [source rule](../DirectDemandSpec.lean)
requires

$$
\mathrm{Accept}(f,v,u)\iff
f=\mathrm{validateOutputState}\land u=[]\land(G\vdash e\Downarrow v).
$$

Here $v$ is the second operand and $u$ is the list of subsequent operands.
The first operand selects the output. [`inlineState`](../InlineStateSpec.lean)
connects that value to the source expression in two cases.

* `Inline` passes an identifier directly to the validation call.
* `Scalar` evaluates the checked expression in a generated declaration.
  The validation call reads that local in the resulting store. The
  [identifier law](../RouteSlotSpec.lean) and the declaration's write
  give the same value. No assumption about the local's value is needed.

For a coin passing this check, [`inlineCoin`](../InlineCoinSpec.lean)
uses the [Sil validation primitive](../RouteCoinSpec.lean) to conclude

$$
\exists v,b,\quad (G\vdash e\Downarrow v)\land\mathrm{Encode}(v,b)
\land K_j'=K(p_t\Vert b\Vert q_t).
$$

Here $t$ denotes the current actor. [`inlineTrace`](../InlineTraceSpec.lean)
fixes one trace for the entire typed exit. For each authorized coin at
ordinal $k$ it identifies a reached source route and store, a matching
transport row, and a demand item pointing to the absolute output $j$.
If two arms have identical recipes, [row membership](../TracePathsSpec.lean)
does not distinguish their occurrences in the table. In the
inline case, the value and bytes above refer to this same coin and store.

The [typed entry proof](../TypedSite.lean) selects the shell using the
same actor position, ID and retained contract as the executing input.
The transport row fixes this actor as its caller. The [shell check](../ShellProgramSpec.lean)
therefore supplies the layout check for every such inline singleton
on the successful execution path. Expression laws, agreement between the readers and
source field encoding remain external. This distinction matters for
`Foo.bump`. The route invariant alone omits the stored count.

### A counter at output one

The [`Foo.bump` program](../../../../tests/fixtures/runtime/displaced_counter/app.ag)
in the [VM test](../../../../src/builder/tests.rs) has one tracked
input, one funding input, an unrelated output at position 0 and the
authorized successor at position 1. Its source body is

```ag
unrestricted(next.value);
FooState next_state = { count: count + amount };
become next <- Foo(next_state);
```

[`inlineReturn`](../InlineReturnSpec.lean) recovers execution of the two
statements before the route. [`entryLet`](../EntryLetSpec.lean) preserves
the store through the marker and installs the initializer under
`next_state`. Its lookup at the route must return this value.

The [storage opening](../StorageOpeningSpec.lean) recovers the stored bytes
of the spent script under the input lineage invariant. For a single
eight-byte field the payload starts at $|p_{\mathrm{Foo}}|+1$. The
routing map has no entry for this field. Its value is still present in
the script. If the spent lock commits to a specified packing, binding of
the lock fixes the presented script. Its storage slices equal the packed
fields in order. This requires no additional on-chain header check.

[The initializer proof](../CounterTermSpec.lean) follows the resolved
record type, its single named child and both operands of the addition.
The left read is the active field and the right read is the entry
binding. Given their links to the incoming globals, the record schema
and the primitive evaluation rules, the only permitted field value is
their sum. For $0\le n<128$,
assume the counter codec emits $b(n)=[8,n,0,0,0,0,0,0,0]$. The leading
byte pushes the next eight bytes. For the [matched input](../BumpSpec.lean)
with this body and initial bindings `count` $=4$ and `amount` $=5$,

$$
K_1'=K(p_{\mathrm{Foo}}\Vert b(9)\Vert q_{\mathrm{Foo}}).
$$

[The spend proof](../CounterSpendSpec.lean) fixes the input coin, both
outputs and all SigScripts before selecting an entry. For a valid
execution of an accepted build with these fixture facts, it obtains
the match at input zero, the unique authorized position $[1]$, the
evaluated record and its bytes. This is conditional on the build and
execution laws. The VM test supplies an example execution outside
Lean. It does not discharge those laws.

If the locks for 8 and 9 differ, placing the lock for 8 at position 1
contradicts this result even if position 0 holds the lock for 9.
The implication starts from a matched execution. Constructing all
premises for the actual compiled fixture in Lean remains open.

## Selectors

Write $H(t)$ for the 32-byte hash of $F_t$. A family $f$ has ordered
members $(t_0,\ldots,t_{m-1})$ and table $B_f=H(t_0)\Vert\cdots\Vert H(t_{m-1})$.
For an enum $V$ of length $n\ge 2$, require $n\le m$ and $V_j=t_j$ for
every $0\le j\lt n$. For signed ordinal $j$, require these bounds and a
half-open byte slice.

$$
\begin{aligned}
\mathrm{admit}(j)&\iff 0\le j\lt n,\\
\mathrm{admit}(j)&\implies B_f[32j,32j+32)=H(V_j).
\end{aligned}
$$

Extra slots are outside this enum. For entries with selectors, check the
owner's unique family, state type, variant order, selector count and fixed
choice against $A$. Verify actor ordinals against name bytes and offsets
against table width. Compare selector uses in $P$ and $S$. The byte
equality assumes an authentic table and the checked access pattern.

**Lean correspondence** · `routeActor`, `routeProgram`, `routeOrder`,
`routeSelection` cover [metadata and use checks](../RouteSpec.lean)
and [slot bounds and offsets](../Routes.lean).
[`selectedTemplate`](../RouteChoiceSpec.lean) recovers the original ordinal
and the selected bytes from an executed fresh selector. It assumes
distinct table and index names and the primitive arithmetic, comparison,
slice and cast laws. Given the same table bytes, faithful byte encoding
and matching variant count, [`choiceDigest`](../ChoiceDigestSpec.lean)
identifies the installed bytes with the digest required by the lineage
operation. Reuse still needs a live earlier selection.

## Source destinations

At each route site, including both conditional arms, preserve the bound
group, output declaration and cardinality. Current routes must retain
actor and state sites, selector identity and ordinal order. A current
selector requires a singleton. For observed or spawned outputs use the
bound group's first matching declaration and its template.

With $d$ declarations and $M$ actual outputs, singleton $j$ uses slot $j$
unless it follows a range, when its slot is $M-(d-j)$. The range starts
at its declaration index and covers $M-(d-1)$ slots. Indices start at zero.

**Lean correspondence** · `destinations` checks the [binding and relative
location](../DestinationsSpec.lean) at each source site.

## Retained checks

Match routes in order to contiguous intervals of $S$ in the enclosing
block. Compare each returned state operand [in scope](Expressions.md).
A fresh selector binds the ordinal, checks both bounds and reads the slot.
Reuse requires a visible binding. A range checks any supplied array length
against the count and matches the entire loop body. For direct top-level
successors the stable output index must precede the proof guard.

When constructing state, self uses the current frame. Other named actors
require a matching witness or authenticated input with positive minimum
count. Reuse the first input of a range, adding one for the current leader
and zero for an observation. Runtime observations require a witness or
reuse with matching group and binding. Selectors use their own binding
and spawns use a spawn witness.

**Lean correspondence** · `bodyRoutes`, `proofSource`, `transition`,
`readerSuccessor` cover [traversal](../BodyRouteSpec.lean),
[evidence](../EvidenceSpec.lean), [transition syntax](../TransitionsSpec.lean)
and [direct guards](../ReaderSpec.lean). The [local execution lemmas](../Transitions.lean)
assume the stated effects of successful primitives.

For a single executed direct guard, [`outputSlot`](../RouteSlotSpec.lean)
recovers the index from the live binding. With range offset $b$ and loop
position $j$, the two group lookups use $b+j$. A spawn reads element $j$
of its own index array. [`outputLock`](../RouteGuardSpec.lean) proves
the guard falls through without a write and that the selected coin has
the active script or the script in the named local. This proves the
[direct locking condition](../RouteGuard.lean) for lineage given the
binding of that local. The correspondence of live index bindings with
the output declarations is still required.

For a materialized route, [`outputCall`](../RouteCallSpec.lean) recovers
the successful validation call at the end of its span. Operand zero
selects an existing coin. Operand one supplies its physical state.
The remaining values come from the checked template arguments in order.
The primitive supplies the meaning of validation on those values.
Relating them to the authored state and routing recipes is a separate step.

[`delivered`](../RouteBodySpec.lean) connects these results to each
single output operation. The retained statements run in order from
the incoming store through the [state binding, layout and selector](../RoutePartSpec.lean)
to the final check. An absent stage leaves the store unchanged.
A fresh selector executes both guards on its bound ordinal before
reading the slot. No intermediate statement can return early.

For a [checked route](../RouteExecSpec.lean), let $n$ be the live count
and $m$ the loop maximum. A [successful range](../RouteTicksSpec.lean)
requires $0 \le n \le m$. If an array or literal supplies the state,
its [length](../RouteCountSpec.lean) equals $n$. Given the Sil
[scheduling rule](../RouteLoopSpec.lean), each position $0 \le j \lt n$
is bound in order and the complete body executes at that position.
The empty range performs no writes. The execution result supplies the
checks on individual coins. Proving coverage of all authorized coins
also requires matching the prelude bindings to the source declarations.

Let $I$ be the ordered list of transaction indices for a declaration.
Given the [prelude bindings](../RouteDemandSpec.lean) for $I$ and the
expected script or state operands at position $j$, [`routeCoverage`](../RouteCoverSpec.lean)
proves that each $I[j]$ names a coin and that coin passes the required
check. Route execution [preserves](../RouteStoreSpec.lean) the stack and
all names outside the private temporaries. In particular, earlier
iterations cannot redirect a later check by changing its group binding.
The state operand premise concerns evaluated data only. It does not
assume that the validation primitive accepted any output.

## Transport of routing fields

Enumerate typed current-covenant routes in source order, visiting the
then arm before the else arm. Keep duplicates. Foreign routes and handoffs
contribute none. Check the static target, the single valid fixed choice
or every legal ordinal of a variable selector. For each materialized target
match all physical field names in order and write routing fields explicitly.
The same assignments must work for every possible target and range item.

**Lean correspondence** · `paths`, `transport` cover
[enumeration](../PathsSpec.lean) and [destination layouts](../TransportSpec.lean).

## Field values

Each routing role $r$ fixes a value $v(r)$. Write $D$ for the table hash.

- A template for $t$ requires $H(t)$. Read the matching caller field or
  its slot in an authenticated table.
- A table for $f$ requires $B_f$. Read the full table field, open a witness
  $x$ of length $32m$ with $D(x)$ equal to the stored commitment, or
  concatenate exactly the template operands in family order.
- A commitment for $f$ requires $D(B_f)$. Carry the matching commitment
  field or hash the read or assembled table.

Given unique actor and family names, accurate layouts and slot resolution,
faithful lookup of caller fields and prologue bindings, and correct fixed
script locals, each accepted route projects to a statically checked
operation on the supplied operands.

**Lean correspondence** · `assignment`, `providers`, `providerMap`,
`routeOutput` relate [assignments](../AssignSpec.lean) and
[providers](../ProvidersSpec.lean) to [binding lookup](../ProviderMapSpec.lean)
and the [projected operation](../RouteOutputSpec.lean).

## Live outputs

A root $R$ fixes the admitted actors, frames, widths, family rows, routing
roles and decoders. A coin $o$ is valid for $t$ if $t$ is admitted and
there exist state bytes $s$ of width $w_t$ and decoded fields $z$ satisfying

$$
\begin{aligned}
\mathrm{lock}(o)&=K(p_t\Vert s\Vert q_t),\\
\mathrm{decode}_t(s)&=z,\\
z[k]&=v(r)\quad\text{whenever }\mathrm{role}_t(k)=r.
\end{aligned}
$$

Let $I_R(L)$ mean every live coin in $L$ is valid
for some admitted actor. Assume hashes bind presented tables, frames and
redeem scripts to their expected values. Across all versions admitted by
$R$, interpretations of the same redeem script must agree on roles and
decoded routing fields. Disjoint frames suffice.

For a spend presenting script $b$ at actor $t$, the VM checks the lock
and executes the matching frame. Write $s=b[|p_t|:|p_t|+w_t]$. The state
reader must expose the decoded fields whenever decoding succeeds. Then

$$
\begin{aligned}
I_R(L)\land o\in L\land\mathrm{Opens}(o,t,b)
&\Longrightarrow \exists z,\ \mathrm{decode}_t(s)=z\\
&\quad{}\land\forall k,r,\ \mathrm{role}_t(k)=r\Rightarrow z[k]=v(r).
\end{aligned}
$$

[`inputStateRead`](../InputOpeningSpec.lean) uses the original lock to
identify the script and compatibility to transfer its successful decode.
This explains why a reader may skip the state push headers. The guarantee
depends on well-formed initialization and on preserving it at every write.

## State spans

Let $v_j$ be the payload of physical field $j$, of declared length $n_j$.
Let $H(n)$ be the explicit Sil data-push header. It occupies 1, 2, 3 or
5 bytes, with the next size beginning at 76, 256 or 65536 payload bytes.
The field width and starting position of its **payload** are

$$
w_j=|H(n_j)|+n_j,\qquad
d_j=\sum_{k<j}w_k+|H(n_j)|.
$$

For an ordered encoding $s=\Vert_j(H(n_j)\Vert v_j)$ of admitted fields,
$|s|=\sum_j w_j$. Decoding yields $v_j$ at generated positions, omitting
storage. A reader can therefore take $n_j$ bytes at offset $|p_t|+d_j$
in the redeem script. [`physicalInputReads`](../PhysicalReadSpec.lean)
proves agreement from successful decoding alone. No header comparison
is needed on this read.

On writes, [`physicalLayout`](../PhysicalSpanSpec.lean) uses the actual
per-field packing, agreement of each generated payload with its evaluated
recipe, and absence of routing recipes elsewhere. The decoder and widths
must agree with this plan. [`fieldOperands`](../PhysicalOperandsSpec.lean)
uses checked transport to show each reached destination has such a model.
The [storage-only case](../StorageSpanSpec.lean) needs no generated
payloads if its assignments are copies, digests or zero templates.
For an unwrapped current-frame route, [`identityShell`](../IdentityShellSpec.lean)
derives that every assignment is a copy. The physical identity flag
selects an empty generated prefix. Source identity rules out virtual and
digest fields. The checked mapping then has an identity lowering at every
position. The adapter must project the same layout flags and field list,
look up each storage lowering in that mapping, and use the source name
for an identity lowering. No constraint on virtual witnesses follows for
a nonidentity layout.

Let $w_j$ be the declared width of source field $j$. On this identity
path the [codec lemma](../StorageCodecSpec.lean) needs only the primitive
encoding rule for a source value $v$.

$$
\mathrm{Encode}(v,b)\implies
\exists (v_j)_j,\quad b=\Vert_j(H(|v_j|)\Vert v_j)
\land \forall j,\ |v_j|=w_j\land |H(w_j)|+w_j\le 10^6.
$$

The shell check equates the ordered physical widths with $(w_j)_j$.
Thus these very pushes pack the physical layout, including the empty
case. The primitive rule remains a Sil assumption.

[One checked shell](../ShellHitSpec.lean) suffices for every inline
occurrence in a trace. Keep the source route and its reached store fixed.
Replacing the physical storage premise by projection agreement and the
source encoding law above preserves the operand obligation for that
occurrence. Wrapped and foreign materializations keep their own premises.

## Induction boundary

Project transaction $T$ onto $C$. Every spend must come from $L$ and
each continuation must have one spending input as authorizer. Let $L'$
be the survivors followed by all continuations in transaction order.
Survivors keep their original proof of validity. Only new outputs need
a proof from a spending input.
A **typed step** requires each spending input $i$ to open its live coin
under an admitted actor and decode its fields. Let $O_i$ list the
continuations authorized by $i$ in transaction order. Each $O_i[j]$,
including every range iteration, must pass a checked operation in that
input's environment.

- Exact self preserves the input lock.
- A fixed output has the checked lock of an empty layout.
- A constructed output uses the current frame or a presented frame whose
  hash equals the expected named or selected template. The lock commits
  to that frame and state of the required width. Decoding recovers the
  evaluated assignments, with every required routing field defined.

For an executed route, let $d[j]=i$ assign its item $j$ to transaction
output $i$. The [coin proof](../RouteCoinSpec.lean) uses that same $i$
in the execution and ledger projections. If the demanded operands
describe a covered transport row, the coin at $i$ passes that row's
checked operation. The Sil primitive supplies the lock and frame check.
Operand agreement supplies the expected digest, width and decoded fields.
It makes no assumption about the actual output lock.

**Lean correspondence** · `routeCoin` joins [the executed check](../RouteDemandSpec.lean)
to [the transport row](../RouteOutputSpec.lean).

The induction proves preservation under these premises.

$$
I_R(L)\land\mathrm{TypedStep}_R(L,T)\implies I_R(L').
$$

Genesis supplies $I_R(L_0)$. A spawn starts a separate lineage. An open
actor may hand off to an arbitrary script after a successful dynamic entry
with exactly one continuation authorized by that input. External approval and
$I_{R'}(L')$ under the next root **including survivors** are premises.
The receiver may be closed. A handoff changes the root, so even a
survivor must now be valid under $R'$. The resulting theorem for any
finite history of typed steps and approved handoffs is

$$
\mathrm{Reachable}(R_0,L_0,R,L)\ \Longrightarrow\ I_R(L).
$$

This supplies the lineage premise of [translation correctness](README.md#1-what-we-want-to-prove)
before each spend. A typed step may assume $I_R(L)$ and must establish
$I_R(L')$ for the next spend.

The [replay proof](../RouteStepSpec.lean) derives a typed step from
ordinary source runs that finish normally. For each $O_i[k]$, the
[partition](Entries.md#rule-4--authorized-outputs) supplies its group
and offset. Terminal coverage gives a reached route in that group.
The source index, the ledger lookup at $k$ and the output checked by
the script must identify the same coin. The route's position in the
transport inventory supplies the checked operation. An input with no
authorized output contributes only its active opening.

## One checked transaction

Fix the accepted build and root $R$. Let $T_C$ be the ledger projection
for covenant $C$, keeping absolute input and output positions, and let
$L'=T_C.\mathrm{after}(L)$. Write $E[i]$ for the VM record at tracked
input $i$. It fixes the actor and invoked function position, the redeem
script, and the interpreter with its initial and final stores.

[`checkedTransaction`](../CheckedTransactionSpec.lean) also requires
`check.fixed.check` on this build and agreement with the backend artifact
on each local script and state span. It assumes a reachable $L$, a valid
ledger and one [execution](../CheckedSpendSpec.lean)
per spent coin. Under the reader, primitive and local laws below it proves

$$
\begin{aligned}
&\forall i\in I_C,\ \mathrm{Matched}(E[i],T_C,i),\\
&\mathrm{Boundary}(T_C,E)\ \lor\\
&\quad\bigl(\mathrm{TypedStep}_R(L,T_C)\land
  \mathrm{Reachable}(R,L')\land I_R(L')\bigr).
\end{aligned}
$$

* [Matched](../CheckedSpendSpec.lean) uses one source entry for the
  [input rules](Entries.md#closure-for-all-consumed-inputs), output
  guards and [exit](../ExitReplaySpec.lean). It identifies the spent
  coin and opens it under $R$.
* [Exit classification](../ExitKindSpec.lean) derives the case from that
  declaration and its actual continuation count. A delegate or a leader
  declaring no outputs has none. [Source replay](Entries.md#replay-at-every-exit)
  covers every exit and agrees with the final named store in $E[i]$.
  For the physical layout of that actor, each ordinary storage row is
  the exact payload slice of the script executed by $E[i]$. Only
  generated fields enter the routing map.
  Every local typed continuation satisfies a checked
  route for that input and environment.
* A boundary witness identifies a matched dynamic entry and its single
  authorized coin at an absolute output position. This does not imply
  `Authority.ranDynamic`, approval of the migration, or initialization of
  a new root. Other tracked inputs still satisfy their individual rules.

The [typed execution laws](../TypedSiteSpec.lean) still assume agreement
of the entry stores, local operation semantics and the physical operands
of general materializations. [Direct outputs](#direct-routes-in-a-typed-entry)
and [inline current state](#inline-state-in-the-current-frame) use the
source demands above. [Terminal coverage](../TerminalGateSpec.lean) follows from
acceptance using the same resolved route ordinals as the replay.
The [input laws](../InputSiteSpec.lean) assume template operands and
derive [fixed scripts](#fixed-input-reads). [Entry fallthrough](Entries.md#entry-fallthrough)
follows from the matched body's scan. All four exits still need the
[local laws](../ExitReplaySpec.lean) for embedded statements, services
and foreign effects.

## Checked local history

Fix the build, root $R$ and laws of [one checked transaction](#one-checked-transaction).
Start at any reachable $L_0$. For transactions $T_0,\ldots,T_{n-1}$
with run tables $E_j$, let $L_{j+1}=T_j.\mathrm{after}(L_j)$.
Write $D_j$ if a tracked input calls a dynamic leader, looking up the
invoked name on its own source actor. Define

$$
\tau=\min\bigl(\{j<n\mid D_j\}\cup\{n\}\bigr).
$$

Supply valid ledger and execution records up to and including $T_\tau$
if it exists, or for all $n$ transactions otherwise.
[The history theorem](../CheckedHistorySpec.lean) gives

$$
\begin{aligned}
j\le \tau &\implies \mathrm{Reachable}(R,L_j)\land I_R(L_j),\\
j<n,\ j\le\tau &\implies \forall i\in I_C(T_j),\
  \mathrm{Matched}(E_j[i],T_j,i),\\
j<\tau &\implies \mathrm{TypedStep}_R(L_j,T_j),\\
\tau<n &\implies \mathrm{Boundary}(T_\tau,E_\tau).
\end{aligned}
$$

A single output could be an ordinary typed continuation.
[Declaration matching](../DynamicExitSpec.lean) proves $D_j$ equivalent
to a witnessed handoff on each checked transaction. The old root covers
the inputs of that transaction. Its successor requires fresh approval.
There is no claim about the remaining suffix.

### Typed routing lemma

Fix a build $B$, a local root $R$ and a corresponding artifact. Assume
acceptance of `check.program`, `check.complete.check`, `check.shell.program`,
`check.transport.check`, `check.backend.check` and the artifact frame scan
on this build. Let $L_{j+1}$ be the live set after $T_j$.
For any finite segment under this root,

$$
\begin{aligned}
\mathrm{Reachable}(R,L_0)
\land \bigl(\forall j<n,\ \mathrm{Step}_{B,R}(L_j,T_j)\bigr)
\Longrightarrow {}&
\mathrm{Reachable}(R,L_n)\\
&{}\land I_R(L_n).
\end{aligned}
$$

Here $L_0$ can be any reachable checkpoint. An approved handoff starts
a new segment. The proof uses the following premises.

* [Reader agreement](../SelectionSpec.lean), distinct entry names per
  actor, [transport alignment](../BuildStepSpec.lean), [local frames](../RootFramesSpec.lean)
  and binding of the presented bytes hold throughout the segment.
* [The backend and artifact readers](../BackendRootSpec.lean) agree
  on the actor map, contract names and reported products. On a matching
  compiled frame the [VM event](../ScriptRunSpec.lean) at the selected
  function position implies successful retained Sil execution. The
  [scan](../NoWriteRunSpec.lean) excludes the return case.
* Each spend opens its [actual script](../EmbeddedInputSpec.lean) at
  that slot. The [ledger](../LedgerProjectionSpec.lean) keeps absolute
  positions, including unrelated inputs and outputs. Its primitive reads
  must agree with this transaction.
* A typed segment admits delegates, leaders without outputs and leaders
  with explicit handles. For the first two, execution of the checked
  guard yields zero authorized outputs. Thus a spend with any successors
  must use [explicit handles](../PathRunSpec.lean). Named reads at entry,
  interpreter laws and per-field operands remain
  obligations for those routes.

The compiler adapter associates each global transport row with an
`(actor, entry index)` pair. The [entry lookup](../InvokedSpec.lean)
recovers this pair from the invoked position. The [transport traversal](../PathsSpec.lean)
must use that entry's body. [`buildLineage`](../BuildStepSpec.lean)
combines the [checked partition](../EntryLineageSpec.lean) with the
[route proof](../RouteStep.lean) for every authorized output.
[`localHistory`](../RootReplaySpec.lean) supplies successful input
decoding at each step and applies [lineage induction](../Lineage.lean).

[`typedHistory`](../LocalBuildSpec.lean) joins these results. Under its
fixed assumptions the same accepted build supplies both the entry
bijections and the invariant at the end of each segment.

**Open** · Derive the remaining execution and operand premises for the
actual compiler and VM. This result concerns the routing invariant.
[Translation correctness](README.md#1-what-we-want-to-prove) also requires
every authored restriction and artifact agreement.
