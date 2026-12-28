# Argent translation specification

The compiler proposes a translation. The validator compares it with the
resolved program. A build must stop if any required check fails. The useful
guarantee runs in one direction. A compiler may reject a valid program, but
an accepted translation must never authorize behavior the program forbids.

## 1. What we want to prove

Fix a build. Let $P$ be the resolved Argent app, $S$ its retained SilverScript
(Sil) syntax trees, $B$ the backend results and $A$ the runtime artifact.
Write $\mathrm{Accept}(P,S,B,A)$ when the [compiler checks](../../../../src/compiler/codegen/compile/validator.rs)
and [artifact checks](../../../../src/compiler/codegen/emitter.rs) all succeed
on these same objects.

For an entry $e$, let $f_e$ be its matching Sil entrypoint. A behavior
$(T,i,x)$ records the transaction and its execution context (including
spent outputs), the executing input and the visible arguments. Let
$\mathcal B_S(f_e)$ contain every such behavior for which **some** choice
of hidden witnesses makes the target succeed.
Let $\mathcal B_P(e)$ contain the behaviors the source permits, including
all restrictions on the outputs of $T$.

**Release target · open.** Under the [assumptions](#assumptions), every
accepted build must admit a bijection $f$ from selected source entries to
retained entrypoints, matching owner and name as in §2. Formally,

$$
\begin{aligned}
\mathrm{Accept}(P,S,B,A)\ \Longrightarrow\ {}&
\mathrm{Agrees}(A,P,S,B)\\
&{}\land \exists f\in\mathrm{Matches}(P,S),
\forall e,\ \mathcal B_S(f_e)\subseteq\mathcal B_P(e).
\end{aligned}
$$

Here $\mathrm{Matches}$ is the set of these bijections. Agreement
means the artifact describes the same actors, layouts, calls, witnesses
and backend products specified below. The inclusion covers hostile
witnesses. A single witness that allows an unauthorized spend is a
counterexample. The reverse inclusion concerns availability.

**What Lean proves today.** Each field of [Argent.Guarantees](../Review.lean)
states a separate result. Typically, if a checker accepts two trees then
they satisfy a structural relation. An execution claim additionally assumes
that the transaction ran the checked operations with their stated meanings.
[Soundness.lean](../Soundness.lean) proves those fields. The [remaining work](../Plan.md)
includes deriving the execution premises and combining the results for one build.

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

**Lean correspondence** · `program`, `entryCount`, `entryMatch`, `complete`.
[Entry checks](../ReaderSpec.lean) · [Joined traversal](../CompleteSpec.lean)

## 3. Helpers and constants

Each authored helper must have a unique retained declaration with the
resolved name, parameter bindings, types and results. Let $\sigma_h$ bind
its parameters. Its **whole** body must satisfy the [statement relation](Expressions.md)
starting in $\sigma_h$, including nested blocks.

Conversely, each retained function must be an entry, an authored helper,
a declared dispatch helper, a required range helper or a referenced digest
helper. For every recognized digest call $c$,

$$
\mathrm{inEntry}(c)\ \land
\mathrm{arity}(c)=1\ \land
\left|\mathrm{helperMatches}(c)\right|=1.
$$

This identifies the callee. Proving the behavior of the generated digest
and range helper bodies remains open.

For each actor, the constant list must equal the concatenation of shared
constants, required imported templates, required fixed scripts and any
required current-template sizes. Check the initializers too. For bytecode
length $n$ and state span $[d,d+m)$ the two sizes are $d$ and $n-d-m$.
Both must fit the permitted nonnegative 31-bit range.

**Lean correspondence** · `helpers`, `helperValues`, `preservation`,
`inventory`, `constants`. [Helper signatures and bodies](../ValueGateSpec.lean) ·
[Function origins](../InventorySpec.lean) · [Constant slots](../ConstantsSpec.lean)

## 4. State and public types

Let $G_t$ be the ordered generated routing fields and $D_t$ the ordered
storage fields after lowering the authored state. The physical layout is

$$
L_t=G_t\Vert D_t.
$$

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

**Lean correspondence** · `shell`, `schema`, `abi`.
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
foreign template sites must supply both components. Two slots can share a
recipe. An orphan recipe or a missing reference fails the check.

**Lean correspondence** · `signatures`, `witnesses`.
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
Sil-to-opcode correctness remains an assumption.

**Lean correspondence** · `backend`. [Base and context receipts](../BackendSpec.lean)

## Assumptions

* Parsing and resolution supply the intended program. The compiler invokes
  every required check on the same objects and propagates every failure.
* Readers expose the actual nodes, bindings, layouts, identities and results.
  Repeated reads agree. Any supplied layout or plan is a premise until
  checked independently. A generated name locates evidence. Its spelling alone
  cannot establish identity, scope or value.
* Extraction and its Rust models are faithful. The backend compiles the checked
  AST faithfully. The VM and ledger implement the assumed operations, ordering
  and authorization rules. Hash commitments bind the represented bytes.
* [Genesis and authorized migrations](Routing.md) establish the initial
  invariants. The source program itself may still contain a design error.
