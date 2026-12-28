# Statements and expressions

An identifier can keep its spelling and still refer to the wrong local.
Conversely, `co_spent(c)` and a comparison against an input count can
mean the same thing. The validator compares references using the source
resolver's bindings and allows specific changes of syntax.

Fix a resolved app $P$, its retained Sil $S$, one callable and readers of
both trees. Write $e \sim_\sigma t$ when $t$ represents expression $e$ in
scope $\sigma$, and $\tau \leadsto_p \theta$ when type $\tau$ lowers to
$\theta$ at source site $p$. The following rules generate these relations
inductively. Compare all operands of an expression in the same scope.

**Proved.** Successful comparisons imply these structural relations.
Applying them to the actual program assumes faithful readers, resolution,
layout and prelude bindings.

**Execution.** Fix a transaction and a pair of stores at one program point.
Write $u \Downarrow v$ for a successful evaluation, representing source
values in Sil. The required direction is

$$
e \sim_\sigma t \land t \Downarrow v \quad\Longrightarrow\quad e \Downarrow v.
$$

**Proved conditionally.** The proof replays the demanded operands, preserving
their positions, field labels and values. It assumes [related stores](../BindingRunSpec.lean),
[operation and type agreement](../OrdinaryRunSpec.lean), [Boolean and input-count rules](../LogicRunSpec.lean)
and a [common service](../DispatchRunSpec.lean). Every entry access uses
[one transaction and prelude](../AccessRunSpec.lean). The [case proof](../AccessRun.lean)
derives access results from the corresponding operand values, range
minima, helper execution, layout, slot and cache bindings.

The [induction](../Usage.lean) starts only at an operand of the current
statement. It follows child positions and the pairs returned by an access
check. A local used by a later digest need not have a value here.

**Open.** Derive these premises from a running program. In particular, check
the named functions' results and establish the live prelude. The
[statement theorem](../CheckedRunSpec.lean) takes these laws at each
program point reached by a successful [Sil execution](../ScopeReachSpec.lean).

**Lean correspondence** · `preservation`, `termExecution` in [Review](../Review.lean).
[Structure](../PreservationSpec.lean) · [Premises](../EvaluationSpec.lean) ·
[Induction](../Evaluation.lean)

## Scope and statements

Let $\sigma=(L,E)$. The [name reader](../../../../src/compiler/codegen/compile/validator/values/names.rs)
uses a different binding kind for each scope.

**Authored helpers.** $E$ is absent. $L$ lists active pairs of source
declaration IDs and Sil names in lexical order (`Binding::Local`).
Append $(d,x)$ only if every earlier $(d_i,x_i)$ satisfies

$$
\mathrm{name}(d_i)=\mathrm{name}(d) \iff x_i=x.
$$

Renaming preserves shadowing. Reading or writing $d$ through $x$
requires the last pair named $x$ to have ID $d$.

**Entries.** $E$ supplies entry accesses. Parameters and locals, including
loop variables, `bind_input` handles and `serve` binders, use `Binding::Entry`.
The checker requires the resolved spelling on both sides. These bindings
never enter $L$, so $L$ stays empty throughout an entry.

Named and linked values use their resolved names, builtins their original
names. [`Unshadowed`](../StatementsSpec.lean) means no active pair in $L$
uses that target name. In entries this holds vacuously. Preventing capture
there relies on source name resolution and the reserved `gen__` prefix.
For example, when `self.f` lowers to `f`, an entry local must not hide the
actor field.

A statement comparison $\sigma \vdash s \sim u \Rightarrow \sigma'$
relates source $s$ to target $u$ and returns scope $\sigma'$.

1. Match kind, operand and binder counts, ordered modifiers, resolved
   callee, structure name and write target, including absence. Compare
   all operands in $\sigma$. Introduce binders in order, matching field
   labels and optional types. The one change of statement kind is a
   single binding of builtin `cov_id(e)` or `p2sh(e)`. It becomes an
   unmodified `let` initialized by the `byte[32]` cast of $t$, where
   $e \sim_\sigma t$.
2. Pair statements in order to the ends of both sequences, passing each
   resulting scope to the next statement. Match all child blocks in order,
   including presence of `else`. Block exit restores the incoming active
   prefix, isolating the two arms. A loop binder is visible in the body
   and disappears on exit.

A head comparison stops after step 1. The [entry traversal](Entries.md)
checks the child blocks separately when it uses a control head.

**Store transitions.** Let $M$ and $N$ be related frames. Given equal
right-hand values $v$, a checked assignment or declaration resolves to
one location $p$ in both resulting frames. For every location $q$,

$$
M'(q)=N'(q)=
\begin{cases}
v & q=p,\\
M(q) & q\ne p.
\end{cases}
$$

Here an absent location reads as absent. This uses fresh declaration IDs,
the binding kind for the current mode and an empty helper prefix in entries.
Exiting a block drops the added slots and restores exactly the entry names
whose local bindings end there. Writes to outer bindings survive. The
statement semantics must supply those names and the right-hand values.

**Name lifetime.** [Runtime stacks](../LayoutRunSpec.lean) contain source
IDs on one side and Sil spellings on the other. Their live prefixes
correspond to the two columns of $L$. Under entry-mode resolution the
[block and loop proofs](../Lifetime.lean) identify the same list of
names to restore. Block exit omits loop binders, which end at the loop.

**Operand and binder lists.** A successful Sil operand list gives the
same list of source values in order. [The proof](../Arguments.lean)
uses the checked end marker to derive the length. The nominal binding
rule also requires the partial `byte[32]` conversion and faithful command
and operand readers. [Installation](../DeclareRun.lean) consumes exactly
one result per declared binder, preserving field labels and the frame
relation after each introduction.

**Statement head.** A successful [head action](../ActionRunSpec.lean)
determines values to bind or write, return values, the branch to take,
or the sequence of loop indices. A requirement succeeds only on true.
[The proof](../ActionRun.lean) reconstructs [callee, structure, modifier
and type information](../StatementInfoSpec.lean) from the two readers.
Timing checks and loop scheduling use common primitives. For both
expressions and statements each result supplied by the Sil operations
must be admitted by the resolved source operations. These [two
obligations](../CheckedRunSpec.lean) are separate from the local rules.

**Control flow.** A [run](../ControlRunSpec.lean) ends in a live frame
or returns a list of values. If the input frames agree, every successful
Sil run must yield a source run with a related final frame or the same
return values. A return skips every remaining statement and loop
iteration. A normal iteration restores the enclosing stack before
installing the next index. The [induction](../ControlRun.lean) uses
[lexical and evaluation facts](../ControlContextSpec.lean) at each
visited head.

**Lean correspondence** · `preservation`, `stores`, `statementExecution`.
[Statement theorem](../CheckedRunSpec.lean) · [Application to the extracted checker](../CheckedRun.lean) ·
[Store transitions](../StoreSpec.lean) · [Head and walk](../StatementsSpec.lean) · [Entry traversal](../BodySpec.lean)

## Types and ordinary expressions

For $\tau \leadsto_p \theta$, preserve builtins and compare tuple members
recursively in order. Lower enums to `int`, state types to their resolved
Sil names, and custom `cov_id`, `p2sh` and `actor_type` to `byte[32]`.
Other custom names stay fixed. The nominal byte base alone maps to `byte`.
After any inserted width, pair all dimensions in order. A named dimension
at position $i$ uses its resolved spelling at $(p,i)$ if present. All
other dimensions remain unchanged.

Ordinary nodes agree on operator, arity, numeric payload and child labels.
Require $e_i \sim_\sigma t_i$ at each position $i$. Preserve the remaining
payload, using the resolved name for functions and states, the lowered type
for arrays and the designated cast for unary conversions. Use `byte[32]`
for builtin `cov_id` and `p2sh` conversions and for casts marked `p2sh`.

An enum variant becomes its integer ordinal. In `D[i]` with enum domain
`D`, compare only `i` with the target. A resolved actor field `self.f`
becomes `f` under the scope rules above. Approved builtin `co_spent(c)` becomes
`OpCovInputCount(x) > 0`. Compare `c` with `x` after stripping a unary
`cov_id` wrapper only if it resolves to the builtin.

For example, if `c` and `x` denote the same covenant $C$ and both
read the same input list $I_C$, the last rewrite preserves truth because

```math
\mathrm{co\_spent}(C)\iff I_C\ne [\,]
\iff |I_C|>0 .
```

**Lean correspondence** · `preservation` covers the [structural rewrite](../ValuesSpec.lean).
`expressionValue` proves equal results in the [shared evaluation model](../Semantics.lean).
The [entry rules](Entries.md#authored-body) explain when this applies to a running program.

## Dispatch and short circuiting

A resolved method with $n$ argument widths requires $n+1$ operands on
both sides. The first operand selects the reader. A covenant uses the
covenant reader. Bound and consumed inputs use the input reader. An
identifier takes its resolved mode. Indexing a consumed base gives a
consumed input. Other expressions use covenant mode. A consumed handle
becomes its input slot as defined below. Compare other receivers and
all arguments recursively in order, except that a string at fixed width
$w$ must become an array of exactly its $w$ bytes.

A skipped call must stay skipped. For example, if the left side of a
conjunction is false, the right side must never demand a service input.
Let $D(b)$ mean that $b$ or a descendant is a resolved method call.
Given $a \sim_\sigma a'$ and $b \sim_\sigma b'$, guard the dispatch
on the right by using these forms when $D(b)$ holds.

$$
\begin{aligned}
a \land b &\sim_\sigma (a' \ ?\  b' : \mathrm{false}) \\
a \lor b &\sim_\sigma (a' \ ?\  \mathrm{true} : b')
\end{aligned}
$$

Otherwise retain the binary operator. The conditional form implies $D(b)$.
The converse requires the reader to supply every earlier operand whenever
it supplies a later one.

For a [binary logical path](../LogicalReadsSpec.lean), both child
reads at every node are supplied directly. On that path the extracted
search therefore detects the call without an extra completeness premise.
The replay uses only the selected arm. Sil's evaluation of only that
arm is a primitive execution law.

**Lean correspondence** · `preservation`, `logicalReads`.
[Method and logical rules](../ValuesSpec.lean) · [Dispatch](Dispatch.md)

## Handles, ranges and fields

An entry access requires $E$. Use the first matching row for each lookup.
Resolve inputs by source site and outputs by local ID and optional member
of `local.outputs`. An access rule determines which operands remain to be
compared. Every returned pair $(x,y)$ must satisfy $x \sim_\sigma y$.

The access matcher runs first. Only a successful result with no match
permits an ordinary identifier, actor field or ordinary expression rule.
In particular, a source record reconstructed from its opening can share
a spelling with its stored commitment. The two reads have different
meanings. [Fallback condition](../ValuesSpec.lean)

Range length becomes the count binding $c$. For a range of minimum size
$m$, compare source index $i$ with $j$ and use the relative index

$$
r =
\begin{cases}
n & i\text{ is a literal }n,\ 0 \le n < m \\
\mathrm{guard}(j,c) & \text{otherwise}.
\end{cases}
$$

The first case requires $j$ to be the same literal. It is safe whenever
the count meets the minimum. The second calls `gen__checked_range_index`.
Apply offsets **after** the guard, omitting addition of zero.

**Proved.** If $c \ge m$ and the relative index evaluates to $q$, then
$j$ evaluates to $q$ and $0 \le q \lt c$. The [call rules](../RangeUseSpec.lean)
assume the count binding holds $c$ and calls execute a declaration of
the same name in this contract. [The proof](../RangeUse.lean) identifies
that declaration and evaluates its body. [Operand induction](../IndexRun.lean)
then gives $i \Downarrow q$. The [receiver proof](../SlotRun.lean) shows
that the selected transaction slot is the same in both programs under
the [prelude and input-list assumptions](../SlotRunSpec.lean).

* A singleton input uses the active index or its bound external index.
  On the active input, a declared field named `value` or `cov_id` takes
  precedence. On external inputs these names always read metadata.
  A range uses `OpCovInputIdx` with its covenant and ordinal $(s+\delta)+r$,
  where $s$ is the start and $\delta=1$ for the current covenant, $0$
  otherwise. Use these slots for `value`, `cov_id` and consumed receivers.
* A singleton output uses its bound index for `value` and, for dynamic
  outputs only, `scriptPubKey`. A range exposes `value`. At ordinal $s+r$,
  authorized outputs use `OpAuthOutputIdx` with the active input and
  observed outputs use `OpCovOutputIdx` with the covenant. Spawned
  outputs read the index cache at $r$.
* A physical field uses its active binding or a projection of the bound
  external state when read. Rebuild an opened field from its labeled
  component bindings in order. A selected opened member uses its binding
  directly. Unqualified fields resolve against input zero.

**Execution.** The [field proof](../FieldRun.lean) recovers the
input or output slot from each successful read. It uses the
[ordered output lists and cache bindings](../FieldRunSpec.lean) for
this transaction. In particular, a spawned range uses the cached
absolute indices, which need not be consecutive.

**Lean correspondence** · `fieldReads`, `rangeUse`, `preservation`.
[Fields](../FieldReadSpec.lean) · [Consumed ranges](../AccessSpec.lean) ·
[Access operands](../ValuesSpec.lean)

## State and constructors

For `state(h)` on an authored singleton, use its external state binding
if read and marked direct. Otherwise rebuild the record from all labeled
projections in input order. A range is complete exactly when it is
authored, its external state is read and all fields are available.
`state(h[i])` requires completeness and reads the authored cache at $r$.
Project fields of a complete range from that cache. For an incomplete
range, index the available field's own cache at $r$.

A state constructor uses the source type site's resolved state name and
preserves kind and arity. Pair positional arguments and array elements by
index. Preserve array rank and dimensions. For named records, traverse
declarations in order. Skip omissions and pair the first source occurrence
of each supplied label with the next equally labeled target field. The
number paired must equal the arity. Virtual fields cannot be supplied,
and expanded fields exclude anonymous struct literals. Compare every
paired expression recursively.

**Execution.** Given a selected input $k$ and a successful Sil read,
the [state proof](../StateRun.lean) gives the record at $k$. For a
reconstructed record it proves agreement at every declared label and
uses extensionality at the same nominal type. For a cache it needs the
[prelude invariant](../StateRunSpec.lean) at the selected slot.
[Active fields and lengths](../LocalRun.lean) use the same prelude.

For constructors, [the proof](../CtorRun.lean) carries operand values
through the position or field map. With distinct declaration labels the
named map is a permutation of all supplied positions. This uses a common
[construction operation](../CtorRunSpec.lean) at the resolved nominal
type, form and dimensions.

**Lean correspondence** · `stateReads`, `preservation`.
[State and constructors](../StateReadSpec.lean) · [Proof](../StateRead.lean)

## Digests

For `digest(e)`, let $f_1,\ldots,f_n$ be the fields in declaration order,
$B_f$ the declared encoding and $v_f$ the contribution of field $f$.
Write $\Vert$ for left-associated concatenation. No fields give the empty
byte array.

$$
H = \mathrm{blake3}\left(\mathrm{bytes}\left(
B_{f_1}(v_{f_1}) \Vert \cdots \Vert B_{f_n}(v_{f_n})\right)\right).
$$

Integers use eight bytes, temporal values first convert to integers,
booleans convert through a signed integer to one byte, and bytes use
`byte[]`. Virtual fields and unsupported encodings have no packing rule.

* For an authored singleton input, use each direct projection or the
  bound digest of an opened expanded slot.
* Inline an identifier or resolved active physical field by projecting
  direct fields and recursively hashing expanded records. All paths
  share one identifier compared to the source operand. No comparison is
  needed if packing is independent of the root.
* A helper call requires a finite, recursively packable schema selected
  by a resolved digest site or indexed state. Call that state's
  designated unary helper on $t$ with $e \sim_\sigma t$.

**Proved conditionally.** For a successful evaluation, each required
projection, concatenation, encoding and hash operation preserves the
interpretation of the payload. Inline packing needs equal readings of
the same identifier at one program point. Singleton packing needs slot
bindings only for fields in the selected declaration. No value is
required for an identifier absent from the packing.

[The execution proof](../DigestRun.lean) works backward from the hash
result through exactly the demanded operands. It assumes that a resolved
inline operand in the current statement has a unique live value. Direct singleton slots
use the state projection proof. Expanded slots use the commitment binding
established by the prelude. [Local laws](../DigestRunSpec.lean)

**Proved.** Each digest call in the inventory resolves to a unique
[declaration](../DigestDeclSpec.lean). Its [return expression](../PackedPayloadSpec.lean)
selects the fields in storage order and applies each [declared encoding](../PackedFieldSpec.lean).

**Execution.** Let $v$ be the value passed to that helper. A successful
call must return $H$ computed on $v$ using the same source relation
`StateBytes` as inline packing. This assumes the call is visible to the
inventory, both readers agree on the call and layout, and ordinary Sil
calls bind their argument and evaluate the return expression deterministically.
Relating $v$ to the source operand remains a separate obligation.

**Lean correspondence** · `digest`, `digestCatalog`, `digestUse`, `preservation`.
[Call and argument](../DigestUseSpec.lean) · [Layout agreement](../PackedExecutionSpec.lean) ·
[Packing and premises](../DigestSpec.lean) · [Evaluation proofs](../Digest.lean)
