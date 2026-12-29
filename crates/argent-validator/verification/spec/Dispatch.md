# Dispatch

Input $i$ calls a method by reading a proposed answer from input $j$ in the
same transaction $T$. The caller checks the arguments. The server checks
the answer against its own computation, even if nobody calls it. Several
callers can read one statement. Execution order is immaterial.

## Statement and frame

For a resolved method with parameter schemas $t_1,\ldots,t_n$ and
result schema $u$, let $E_t,D_t,w(t)$ denote encoding, decoding and byte
width. The [version 1 codec](../../../argent-artifact/src/dispatch.rs) encodes
a Boolean as `00` or `01`, an integer as eight little-endian signed-magnitude
bytes, and a byte or fixed array as raw bytes. Records concatenate field
encodings in declaration order. Widths add. The 32-byte selector $d$ is the
BLAKE3 digest of the UTF-8 signature `Interface::method(T1,...,Tn)->Result`.
Record types use braces around their ordered types and omit field names.

Write $\Vert$ for concatenation. The receiver selects the input. Only the
method arguments $x_k$ enter $X$. A canonical statement proposing $y$ has

$$
X=E_{t_1}(x_1)\Vert\cdots\Vert E_{t_n}(x_n),\quad B=d\Vert X\Vert E_u(y).
$$

The result starts at payload offset $R$, has width $W$ and ends at $L$.

$$
R=32+\sum_k w(t_k),\qquad W=w(u)>0,\qquad L=R+W.
$$

The frame is $h\Vert B$, where $h$ is the exact canonical push header for
$L$ bytes and $H=|h|$. Use the direct length through 75 bytes, then
`PUSHDATA1`, `PUSHDATA2` or `PUSHDATA4` with the shortest fitting
little-endian length. Require $H\le 5$ and $H+L\lt 2^{32}$ in addition to the
codec's script limits.

**Lean correspondence** · `dispatchReaders`, `dispatchServe` in
[Review](../Review.lean) use [Wire](../WireSpec.lean). The codec supplies
the selector and header. The checks compare their bytes.

## Coverage of one build

For selected actor $a$, let $R_a$ index the retained functions whose
names carry the dispatch reader prefix, $H_a$ index the reader schemas
reported for $a$, and $E_a$ index its declared entries. Write $S_a$ for
its retained contract. One successful [codec pass](../../src/check/codec.rs)
implies, for every selected $a$,

$$
\begin{aligned}
&\exists f:R_a\to H_a,\quad f\ \mathrm{bijective}
  \land \forall i\in R_a,\ \mathrm{ReaderBoundary}(S_a,i,f(i)),\\
&\forall e\in E_a,\quad \mathrm{ServeCoverage}(S_a,e).
\end{aligned}
$$

The reader and schema names must also agree at each pair. Entry coverage
means either no top-level service or one service with a matching retained
entry and block. Both checks use the same $S_a$. Even an empty reader
inventory requires a scan for unexpected readers.

**Lean correspondence** · [`dispatchProgram`](../CodecProgramSpec.lean)
lifts the two [local checks](../WireSpec.lean) to the whole selected app.
The [adapter](../../../../src/compiler/codegen/compile/validator/codec.rs)
still supplies the schemas, their names and the resolved service sites.

## Entry prologue

The bus is enabled exactly when some selected actor of $P$ implements an
interface. Then every entry takes the payload $B$ as its uniquely named
first `byte[]` parameter. Write $s_j$ for the SigScript of input $j$ and
use half-open slices. Statement zero of the retained entry in $S$ requires

$$
s_j[0,H+L)=h\Vert B.
$$

The read must fit, so $|B|=L$. Without a top-level `serve`, set $h$ to
the single byte `00` and $L=0$. This forces $B$ empty and excludes a
forged service statement. A serving entry must have exactly one top-level
`serve` and require $B[0,32)=d$ for its resolved method. Later SigScript
items lie outside the frame.

The checked parameter must stay unchanged for the entire serving entry.
Let $b$ be its name and $\rho$ any retained store reached in a successful
execution, including inside branches and loops. Then

$$
\rho[b]=\rho_0[b]=B,\qquad s_j=h\Vert B\Vert s'
\quad\text{for some suffix }s'.
$$

This ties the selector and the lambda to the same first push. The
[validator](../../src/check/bus.rs) checks every potential write to $b$.
[The execution proof](../BusGuardsSpec.lean) uses the actual `require`
steps, the primitive byte operations and the
[no-write theorem](../NoWriteRunSpec.lean). It assumes the first
parameter contains bytes. Their content follows from the frame guard.

**Lean correspondence** · `dispatchRole`, `readerDispatch` cover the bus
and [entry observations](../ReaderSpec.lean). `busGuards` derives those
observations for serving entries.
For a non-serving entry, [the first statement](../EmptyBusSpec.lean)
reads parameter zero directly from the initial store. The equality
forces both an empty value and `00` at the start of $s_j$, regardless
of later writes. No successful reader whose header begins with a
nonzero byte can select that script. The adapter supplies the header.

[The matched server](../BusInputSpec.lean) reads $s_j$ from the
[transaction](../LedgerProjectionSpec.lean) at its absolute input index.
This includes the pushes that precede the redeem script. The same $B$
is visible throughout the authored suffix, before assuming a source replay.

For [each tracked spend](../CheckedSpendSpec.lean), fix the
[source service rule](../ServiceBusSpec.lean) before replay. At a
`serve` node $x$, allow $(m,B)$ exactly when $x$ is the unique top-level
service, the source resolves it to $m$, and $s_j$ begins with the frame
for $m$ carrying $B$. Agreement of the source and codec readers on this
site, its method header and parameter zero remains an assumption.
The entry proof supplies the live parameter value from the checked run.

## Server position

Let $I_T(C,k)$ be the absolute index of input $k$ within covenant $C$,
counting from zero. Only ordinary entries may serve. A server with physical
fields or any declared outputs, including observed and spawned outputs,
must satisfy $j=I_T(C_j,0)$ for its own covenant $C_j$.

The [group rules](Entries.md) already force this when the entry has a
`consumes` clause, the actor leads delegates, or the actor has a delegate
entry and the server can authorize zero continuations. Otherwise, when
slot zero is required, bind $C_j$ and assert the equality immediately
after the frame guard. The selector moves from statement 1 to statement 3.
A fixed, outputless server needs no extra guard. Without a selector,
the dispatch prefix consists only of the empty frame check if the bus
is enabled, and is empty otherwise.

**Lean correspondence** · `prologue`, `serverPosition`, `readerGroup`
cover [prefix boundaries](../PrefixSpec.lean), the
[explicit guard](../LeaderSpec.lean) and [ordinary groups](../ReaderGroups.lean).

## Receiver and call

Resolve the method and receiver in $P$. Preserve arity and compare the
receiver and each argument in order under the [expression rules](Expressions.md)
in scope $\sigma$. A string literal at a fixed-byte argument or result
must lower to exactly its bytes at the declared width.

* For a covenant ID $C$, the covenant reader selects $j=I_T(C,0)$ and
  requires $j\ne i$. A delegate can call its own group's leader.
* For a bound or consumed handle, the input reader takes $j$ directly.
  The binding or consume establishes the input identity. A singleton uses
  its resolved index. For a consumed range beginning at $a$ with relative
  index $q$, select $I_T(C,a+\delta+q)$, where $\delta=1$ for the current
  covenant and $0$ otherwise. Compare $q$ recursively. Only a literal
  $0\le q\lt \mathrm{minimum}$ may bypass the guard against the actual count.

**Lean correspondence** · `preservation`, `rangedDispatch` cover
[call operands](../ValuesSpec.lean) and [range selection](../AccessSpec.lean).
`rangeHelper` and `rangeUse` cover [guard execution](../RangeUseSpec.lean).

[`selectedScript`](../InputSelectSpec.lean) derives the slot used by the
frame read from parameter zero and the executed reader setup. The
transaction supplies the ordered covenant input lists and scripts.

[`dispatchCalls`](../DispatchLinkSpec.lean) connects this result to the
call rule for expressions. The actual function position must match a
checked helper. The adapter supplies the mapping from resolved methods
to reader names, receiver modes and wire schemas. A caller alone learns
the decoded value at the selected script. A matching server establishes
what that value means.

## Script binding

Translate `bind_input(p, e)` into four consecutive statements. Bind the
absolute index $j$ from $e$, require $j\ne i$, require a 37-byte locking
script at $j$, then compare all 37 bytes with the expected versioned P2SH.
All tests use that local, even when no call follows. For a dynamic hash
$p$, expect `ScriptPubKeyP2SH(p)`. For a fixed actor, expect the script
local initialized from its [checked constant](Routing.md#fixed-scripts).
Compare $e$ and any dynamic $p$ in the incoming scope.

**Lean correspondence** · `bindInput`, `bodyOperands`, `currentLocals`,
[`bindingExecution`](../BindReplaySpec.lean).
[Binding shape](../BindSpec.lean) and [operand checks](../OperandSpec.lean)
identify the expected operand. The [prelude](../CurrentSpec.lean) checks
the planned script local's initializer.

The [execution proof](../BindSlice.lean) splits those four statements
out of an ordinary Sil run. After the single write, all three guards
observe the updated store. [Binding execution](../BindRunSpec.lean)
also needs the fixed script to remain available or the dynamic hash
expression to keep its value across this write.

## Caller and server checks

Match the generated readers in $S$ one-to-one with the expected helpers
by name, receiver mode and method schema. Each takes the receiver followed
by the declared arguments and returns one result. Read $F=s_j[0,H+L)$,
check each byte and fixed-array argument width recursively, then require

$$
F[0,H+R)=h\Vert d\Vert X.
$$

Return $D_u(F[H+R,H+L))$. The server must retain a single unconditional
block at the authored `serve` site. Decode the parameters from adjacent
slices of $B[32,R)$ into the declared binders. Run the lambda with those
parameters and its captured bindings. Compare the authored statements
in order and the answer expression in the scope left by those statements.
Bind the computed answer $z$, check its byte and fixed-array widths
recursively and require $E_u(z)=B[R,L)$. Protect the bus and generated
answer names from intervening writes or shadowing. Restore the outer
lexical scope on exit.

**Lean correspondence** · `dispatchReaders`, `dispatchServe` cover the
[reader and block](../WireSpec.lean). `bodyOperands` and `preservation` cover
[answer scope](../OperandSpec.lean) and
[structural comparisons](../PreservationSpec.lean).

## Agreement and limits

Suppose the same method layout, script and payload satisfy the frame,
prefix and answer equalities above. Writing $Y$ for the server's checked
answer bytes, cancellation and the fixed widths give

$$
B=d\Vert X\Vert Y,\qquad s_j[H+R,H+L)=B[R,L)=Y.
$$

**Lean correspondence** · `dispatchBytes` proves this
[byte agreement](../WireSpec.lean) with $|X|=R-32$ and $|Y|=W$.

For every schema $u$, [`dispatchValues`](../WireValueSpec.lean) proves

$$
E_u(v)=b \\Longrightarrow D_u(b)=v.
$$

The proof splits records at their schema widths, using the primitive
integer cast law and the two canonical Boolean values. Applied to the
actual frame slices, this gives equality of the arguments in one
direction and of the result in the other. The [combined proof](../WirePairSpec.lean)
uses the server prelude, the caller's selected script and the two
independently computed result offsets. Typed equality assumes the same
schema, including field labels.

[Actor-local names](../WireAliasSpec.lean) may differ. For example, one
actor can lower the source type `Quote` to its own `State` while another
keeps `Quote`. The reply proof requires the same method ID, push header
and payload length. It matches the ordered field names and schemas
recursively and assumes the two constructors represent the same record
on those fields. Matching byte widths alone is insufficient.

[`serveExecution`](../ServeRunSpec.lean) installs the decoded parameters
over the captured store, replays the lambda statements and evaluates the
source answer in the resulting scope. The
[`fallthrough` proof](../NoWriteRunSpec.lean) excludes an early return
and proves that the prefix preserves the bus. At block exit the [parameter and local names](../ServiceNames.lean)
go out of scope. [The temporary answer](../ServiceAnswer.lean) cannot
overwrite a capture. Updates to outer variables survive in the store
used by the next statement. This uses agreement between
the syntax readers on write locations, nested statement lists and
returns.

Let the compared expression be a resolved call $q$ to $m$. If its
retained expression evaluates to $v$, [the call proof](../LiveCallSpec.lean)
recovers a receiver $r$, ordered arguments $a$, an absolute input $j$
and a script $s$ such that

$$
\mathrm{Request}(q,m,r,a)\land\mathrm{Selected}_T(i,r,j)
\land s=s_j\land\mathrm{Read}_m(s,a,v).
$$

[The term check](../DispatchSiteSpec.lean) supplies the operand
comparisons. The result also holds for a consumed receiver. No server
program is needed for this read.

A [transaction view](../DispatchViewsSpec.lean) for covenant $C$ replaces
every spent coin outside $C$ by an empty slot. All views keep every
SigScript and every output at its absolute position. For a provider
$D$, the reader uses the input order for $D$. If $j$ is selected by
covenant, the projection for $D$ has a spent coin at $j$ and none
at any earlier position. The projection for $C$ may hide that coin.
For explicit P2SH selection only the index follows.

[The joint proof](../JointCallSpec.lean) fixes the input and read
before considering the provider's build. For covenant dispatch,
the provider's view tracks $j$ by construction. For explicit P2SH
dispatch, an application invoking this proof must separately establish
that the provider tracks $j$. The provider's own build checks and VM
records yield its [matched entry](../CheckedSpendSpec.lean).

Suppose the provider tracks $j$ and the provider has the dispatch bus enabled. A successful read
[forces a unique service](../ReadServiceSpec.lean) at that input.
Otherwise its first byte would be zero. A nonzero push opcode determines
the length of the header. Reading the same script therefore fixes the
[entire header and the next 32 bytes](../FrameSelectorSpec.lean) on
both sides. This establishes selector equality. The adapters must agree
on which nodes are services and supply well-formed push headers.

Write the server entry as $P_0,\mathrm{serve}_m,P_1$. Given aligned
parameter and result schemas, the [two encodings](../WireAlias.lean)
determine the same total payload length. Write
$P(\rho,\rho')$ for execution from $\rho$ to $\rho'$. Under the same
value codec, [the reply proof](../MatchedReplySpec.lean) gives

$$
\exists \rho_1,\rho_2,\rho_f,\quad
P_0(\rho_0,\rho_1)\land\mathrm{Serve}_m(\rho_1,a,v,\rho_2)
\land P_1(\rho_2,\rho_f).
$$

The lambda captures $\rho_1$. The final globals agree with the matched
Sil run. [This trace](../ServedTraceSpec.lean) comes from that input's
entry replay. Both receiver modes determine one $j$, so both sides
observe the same script in $T$.

**Source semantics.** For a fixed store and transaction,
[the source evaluator](../SourceCallsSpec.lean) gives an exact rule for
a resolved dispatch root $q$ of method $m$. Write $D$ for evaluation
with this rule, the two short-circuit rules and the remaining expression
rules. Then

$$
D(q,v)\iff \exists k,r,\vec a,\quad
\mathrm{Request}_D(q,m,k,r,\vec a)\land
\mathrm{Service}_T(m,k,r,\vec a,v).
$$

Here $k$ is the receiver mode, $r$ its value and $\vec a$ the ordered
arguments. The request evaluates operands recursively. The other
expression rules cannot assign a value to a dispatch or logical root.
[Term preservation](../SourcePointSpec.lean) instantiates $D$ at one
program point. A successful retained evaluation yields $D(q,v)$ using
the checked reader inventory and the local rules for names, builtins,
ordinary operations and field accesses. The same ordinary invocation
rule supplies the selected reader, its parameters and its returned
value. Primitive operations on the resulting trace remain external.
The service relation and the source rules for calls and short circuits
are derived.

[Entry readers](../EntryReadersSpec.lean) fix the inventory, actor, codec
and transaction once per input. Assume that the source interpreter uses
$D$ at every store and that Sil executes ordinary named calls in the
selected contract. For each visited statement, the proof derives the
reader invocation and service rules from these interpreter laws and
the checked inventory. The cases below use this result. Connecting every
possible caller position to such a visit remains open.

**Top-level conditions.** Suppose statement $n$ of a tracked entry is
`if (q)` and $q$ is a resolved method call. Let $c_n$ be its retained
cursor. The [matched input](../MatchedFocusSpec.lean) fixes the service
payload and the output rules for this entry. The [entry proof](../EntryFocusSpec.lean)
gives the related stores $\rho_n$ and $\sigma_n$ at $n$ and $c_n$.

[The transaction proof](../BranchCallSpec.lean) recovers the request
with its receiver and arguments evaluated in $\rho_n$, a Boolean $v$
satisfying the read above, and the execution of the arm selected by $v$
from $\sigma_n$. The same statement can therefore depend on a local
assigned earlier. This result covers any top-level position, including
entries with typed successors.

[The joint execution](../JointBranchSpec.lean) fixes these stores, $v$
and the selected arm before considering a provider. For any compatible
whole transaction with this caller view, input ordering and method
header, the read identifies the physical slot $j$. If a matching
provider is tracked there, its checked service explains this same $v$.
A caller alone gives no guarantee that such a provider exists.

The [VM example](../../../../tests/dynamic_dispatch.rs)
`dispatch_condition_uses_the_selected_covenants_reply` exercises both
outcomes with two different covenants. It checks which input rejects
a wrong branch or an incorrect proposed answer. In `later`, the caller
increments a ticket from 6 to 7. Both tickets yield the same provider
answer, yet the caller rejects a statement carrying 6.

**Statement operands.** If the entire operand of an ordinary
`require(q)` or initialized declaration is a call, its [observed
answer](../StatementCallSpec.lean) $v$ has an additional constraint.
A successful requirement gives $v=\mathrm{true}$ and preserves $\sigma_n$.
A declaration of $x$ leaves $\sigma_n[x\mapsto v]$. The argument reads
use $\rho_n$ in both cases. Handle bindings have their own lowering.

For a [statement in the chosen block](../ArmCallSpec.lean) of a
top-level `if`, the same rule uses the incoming stores at the
child position, including locals introduced earlier in that arm.
The outer condition determines which block the proof can inspect.

**Short-circuit calls.** For $a\land q$ and $a\lor q$ with a call $q$,
[the replay](../NestedCallSpec.lean) needs the right operand when
$a$ is true for conjunction or false for disjunction. In those cases
the observed reply supplies the result. Otherwise the left operand
determines the result. For a [top-level condition](../ConditionalReadSpec.lean),
the proof relates this choice to the arm taken from the retained store.

The same rule applies along any [path](../LogicalReadsSpec.lean) through
binary conjunctions and disjunctions. A left step uses the evaluated
left operand. A right step either ends at a short circuit or continues
with the right operand. At a reached leaf the replay exhibits the
observation in this transaction. The [condition proof](../ConditionalReadSpec.lean)
fixes the stores, result and arm before the path is chosen. The empty
path gives the root call. Each path has its own replay witness. Excluding
extra reads by the interpreter still relies on Sil conditional semantics.

The caller's helper check follows from [coverage of the build](#coverage-of-one-build).
The proof assumes local execution laws, ordered input lists and agreement
of the resolved method table with the reader schemas. Extending this
argument to every reached call remains open. A raw external script alone supplies no source execution
guarantee.

[Encoding](../WireEncodeSpec.lean) uses the field accesses and width
guards in the retained program. An array's type alone does not establish
its runtime length. The proof needs the primitive cast laws, typed
record projections and a stable store during the guards and packing.

[Reader execution](../WireReaderSpec.lean) uses the actual statements in
the selected helper body. A [successful body run](../ReaderBodySpec.lean)
gives a trace in position order. Each preceding statement is a successful
guard or an initialized local. The last statement evaluates the returned
value. Each guard evaluates to true in the frame entering that statement.
The interpreter supplies the rules for inequality, byte equality and length
in that frame. The [store lemma](../ReaderStoreSpec.lean) follows the
writes to the last frame. Its lookup returns the installed value of
each generated local, since no later write replaces it.

[Call inversion](../ReaderCallSpec.lean) starts at the operand in the
retained caller. The ordinary invocation rule picks a function position,
installs the evaluated receiver and arguments, and runs that function's
body to a return. The inventory identifies this same function as a
checked reader. The caller's result is the value returned by that run.
The [parameter lemma](../ReaderNamesSpec.lean) proves distinctness from
the checker's indexed names. Only a P2SH reader uses the input index
as its first parameter. The final frame therefore still contains each
original argument in its own slot.

The [frame read](../ReaderInputSpec.lean) in the executed initializer
fixes the input index and the bytes read from that input's SigScript.
Every read of this frame uses the same index. This uses the VM rule
for a successful substring operation on the actual transaction.
Given agreement of the typed and runtime parameter readers and the
primitive execution rules, a successful call implies the prefix equality,
the encoding of its arguments and decoding of its return value.

[Decoding](../WireDecodeSpec.lean) connects a successfully evaluated
decoder to its exact byte slice. For the service parameters this also
proves that the declarations install their values under the specified
names, in order, given preservation of the bus across unrelated writes.

The caller enforces canonical argument bytes and the server enforces
canonical result bytes. Decoding alone imposes no such check. A server
without a matching caller may accept noncanonical arguments. Likewise,
a caller may decode a noncanonical result from a raw P2SH server.
If canonicality matters, each side relies on its counterpart to enforce
it. Otherwise the application can accept any encoding the decoder maps
to the intended value.

The application must trust the selected script or covenant lineage to
enforce the advertised method on every relevant spend path. Script
identity alone establishes neither UTXO origin nor pairing. Check any
required relationship between inputs separately.
