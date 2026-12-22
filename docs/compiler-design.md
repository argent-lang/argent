# Argent compiler design

This document records the current internal architecture of the Argent
compiler. It describes established compiler boundaries and invariants. It will
grow as other compiler areas become stable enough to document.

## Overview

```mermaid
flowchart TD
    API["lib.rs build APIs<br/>Start the build"]
    SRC["SourceSet<br/>Load source text and imports"]
    AST["syntax::Program<br/>Parse each source once"]
    RES["ResolvedModules<br/>Match each name to its definition"]
    GRAPH["AppGraphPlanner<br/>Find app dependencies and build order"]
    LINK["LinkedContext<br/>Check results from dependent apps"]
    MODEL["AppCompilationContext<br/>Plan types, routes, inputs, outputs, and state"]
    LOW["ContractLowerer<br/>Make one contract tree for each actor"]
    ANN["AnnotatedContractAst<br/>Retain comment anchors beside the contract tree"]
    FMT["Sil formatter<br/>Format .sil with generated comments"]
    CMP["CompiledActors<br/>Compile with placeholder values<br/>Compile again with known route values if needed"]
    ART["codegen::artifact<br/>Combine the plans and compiled results"]
    WRITE["codegen::emitter<br/>Write the output files"]
    API --> SRC --> AST --> RES
    RES -->|File app| GRAPH
    RES -->|No app graph| MODEL
    GRAPH -->|For each app, dependencies first| LINK --> MODEL
    MODEL --> LOW
    LOW --> ANN --> FMT --> WRITE
    ANN --> CMP --> ART --> WRITE
    MODEL --> ART
```

## State layout and lowering

Argent separates user-authored state from the state that a generated contract
stores and validates. This boundary prevents compiler-owned route data from
entering the source type system.

### State representations

The compiler uses three state representations.

#### Source state

Source state is the state that Argent code can use. It has a nominal state
identity and contains only fields that the user declared.

For example:

```rust
state AccountState {
    byte[32] owner;
    int balance;
}
```

`AccountState` is source state. Argent code can construct it, pass it to a
function, store it in a local or array, and use it to construct a successor.

Source state never contains route templates, route-family digests, template
witnesses, or `gen__*` fields.

#### Storage payload

The storage payload is the on-chain form of the user state before the compiler
adds route fields.

For an ordinary state, the source state and storage payload have the same
layout. For an expanded state, a source field can contain a structured value
while the storage field contains its digest. Expansion lowering performs this
source-to-storage conversion.

The storage payload contains no route fields.

#### Physical state

Physical state is the complete state layout that a generated Silverscript
contract stores or passes to a state builtin.

```text
physical state = compiler-owned route context + storage payload
```

The active contract uses Silverscript's `State` type for this layout. A foreign
physical layout can use `State` when it is compatible with the active layout.
Otherwise, Argent emits a named physical struct.

The generated layout can stay flat. The three representations are semantic
categories. They do not require a nested wire encoding.

### Layout relations

The compiler plans two independent relations:

```text
source state  ──expansion lowering──>  storage payload
storage      ────route lowering────>  physical state
```

Each relation is an identity or a transformation.

| Case                             | Source to storage | Storage to physical |
| -------------------------------- | ----------------- | ------------------- |
| Ordinary state, no route fields  | Identity          | Identity            |
| Expanded state, no route fields  | Transformation    | Identity            |
| Ordinary state with route fields | Identity          | Augmented           |
| Expanded state with route fields | Transformation    | Augmented           |

An identity between storage and physical state does not make physical `State`
an authored value. An expanded state without route fields is the main example.
Its physical value contains expansion digests, not the structured source
fields.

### Per-contract layout plan

The model builds one immutable `ContractStateLowering` plan for each emitted
actor contract. The plan contains:

- the active source, storage, and physical layouts;
- the source representation selected for each nominal state type;
- the physical plan for each actor, open state, or selector target;
- stable mappings from source fields to storage and physical fields;
- the physical Silverscript type selected for each output target.

Target plans are actor-context keyed. Two actors can own the same source state
and still require different route fields. Two templates can use the same
physical `State` type when their complete physical layouts are compatible.

Physical compatibility is semantic. The compiler compares field order, field
identity, Silverscript type, width, and generated-field role. Equal byte widths
are not sufficient.

The compiler makes two separate type decisions:

```text
Can authored state use State?
    The nominal source is the active owned state.
    Source-to-storage is identity.
    Storage-to-physical is identity.

Can a physical target use State?
    The target physical layout is compatible with active State.
```

A route-bearing source state therefore remains a named authored struct even
when its target physical value can use `State`.

### Authenticated input boundary

Each entry has one typed input-reference plan. It covers:

- the active `self` reference;
- each consumed input handle;
- each observed input reference.

Each reference records its nominal source identity, physical type, input-index
expression, and available source-field projections. An external reference also
records its template proof. Active `self` needs no planned template proof
because it is the executing input. Physical expressions remain private to the
boundary.

An input reference supports two forms of access:

```text
ref.field       project one authenticated source field
state(ref)      reconstruct the complete authored source value
```

A projection does not construct fields that the expression does not use.
Complete reconstruction excludes compiler-owned fields and preserves the
nominal `SourceStateId`.

`SourceStateId` identifies a source state declaration. The compiler gives each
selected declaration a unique name for generated code and artifacts. Expansion
witnesses and ABI references use this name. Actor identity includes its
application.

An expanded source field requires a validated opening. A direct projection
requires only the opening for that field. Complete reconstruction requires
openings for all expanded fields. The compiler rejects reconstruction when the
entry plan has only storage digests.

Input authentication and source projection are separate operations. For an
external reference, the compiler first proves the physical input template.
Active `self` is already the executing input. The compiler then exposes only
the source fields authorized by the layout plan.

The source-language rules for input references are in
[Argent design notes](argent-design.md#input-references-and-authored-state).

### Abstract states and unbound virtual slots

A state declaring one or more `virtual` fields without binding them via
`expands` is abstract on those slots (`SourceStorageRelation::Abstract`). A
`virtual` slot behaves according to three cases:

1. **Bound via `expands`:** The authored state exposes the bound payload struct
   (`SourceFieldLowering::Digest`). Reads authenticate the packed preimage
   against the stored digest; writes pack and hash via BLAKE3. Expansion memory
   states themselves cannot contain `virtual` fields (use `byte[32]` for a raw
   digest).
2. **Unbound on a concrete actor (direct ownership or partial `expands`):** The
   unbound `virtual` slot is omitted from the authored struct
   (`SourceFieldLowering::Virtual`) and cannot be constructed, projected
   (`field` / `self.field`), captured by actor helpers, or hashed with
   `digest(...)`. Physical storage still keeps the `byte[32]` state field so
   the contract preserves its base capsule template cut. Every emitted or
   statically spawned physical write fills the slot with 32 zero bytes
   (`byte[32](0x00...00)`), and both `argent-runtime` and `argent-genesis`
   automatically derive `[0u8; 32]` (rejecting caller-supplied values).
3. **Observed via dynamic `actor_type<Base>`:** The observer's authored `Base`
   struct contains only the concrete fields, so `Base` values are complete
   ordinary values that can be passed to helpers, reassigned, and reused across
   multiple observed outputs. Witness injection happens strictly at
   `require <obs>.outputs become`, where each singleton observed output
   materializes `Gen__Physical<Base>` using its own independent hidden witness
   (`gen__<obs>_<handle>_next_<field>`). Dynamic open `spawns` and bulk
   `require <obs>.outputs become` materializations of ranged observed outputs
   targeting a state with unbound `virtual` slots are rejected because neither
   allocates per-item virtual witnesses (count/value-only observations without
   `require <obs>.outputs become` remain valid and allocate no virtual
   witnesses).

A state whose fields are **all** `virtual` (for example,
`state VaultBase { virtual policy; }`) has no authored value fields and is
valid only as a storage-layout base for `expands` (binding at least one slot
gives the expanded state a real authored field). Direct actor ownership,
`actor_type<VaultBase>`, and authored value uses of an unexpanded all-virtual
state are rejected during model validation; an observer that cares only about
identity, native value, or the raw 32-byte digest can observe the same layout
through a plain non-virtual `byte[32]` state view. Ordinary empty states
(`state Empty {}`) remain distinct and allowed.

### Expansion packing and unpacking

Expansion-backed (`virtual` / `expands`) fields implement KCC-1 Section 3.9.1's
hash-committed virtual element scheme (`BLAKE3(Packed(value))`). Fields are
packed in declaration order without Script push opcodes using fixed-width scalar
payloads (8-byte little-endian signed-magnitude `int`, 1-byte `bool`, and
fixed-width byte values/arrays).

- **Canonical writes:** Both generated Silverscript and `argent-runtime` always
  emit canonical scalar payloads on write. `bool` fields normalize via
  `(value as int) as byte[1]` (`0x00` for `false`, `0x01` for `true`), and `int`
  fields pack via `value as byte[8]`.
- **Native Sil unpacking:** On read, generated Silverscript verifies
  `blake3(byte[](preimage)) == digest` and decodes expanded `bool` fields with
  Silverscript's zero-opcode `bool(preimage[offset])` cast, matching how
  Silverscript's `readInputState` decodes ordinary physical `bool` state fields.
  It does not insert an on-chain `0x00 || 0x01` canonicality guard (consistent
  with `readInputState` and with expanded `int` via `OpBin2Num`, which also
  accepts non-canonical encodings such as `-0`). Under Kaspa Script's boolean
  semantics, `0x00` and `0x80` evaluate as `false` and all other single-byte
  values evaluate as `true`; any subsequent write re-packs `bool` canonically.
- **In-memory `bool` stack representation:** Because `bool(preimage[offset])`
  changes only the static type without running a comparison, a canonical `false`
  unpacked from an expanded field remains a 1-byte `[0x00]` stack item rather
  than Kaspa VM's normalized empty `[]`. Boolean operations (`!flag`, `if`,
  `==`) and canonical re-packing behave identically, while raw byte inspection
  such as `byte[](flag).length` evaluates to `1` instead of `0` — matching plain
  Silverscript `readInputState`.
- **Launch canonicality boundary:** Initial virtual-field canonicality and
  openability for genesis outputs (or open `spawns` that accept an unconstrained
  virtual digest) are audited via [genesis proofs](genesis-proof-tooling.md),
  not on-chain read guards; see
  [Virtual-field expansion canonicality](security-invariants/README.md#virtual-field-expansion-canonicality).

### Authored values in functions and arrays

The compiler selects one authored representation for each source state in each
emitted contract. Global functions use the plan of the contract into which the
compiler emits them. Actor functions use the plan of their owner contract.

The same plan applies to:

- function parameters and results;
- entry parameters;
- local and destructuring bindings;
- state constructors;
- scalar, fixed-array, and dynamic-array elements;
- function-call arguments and results.

The call site and callee therefore use the same representation. The decision
does not depend on the syntax of an initializer or on whether a value goes
directly to a successor.

A state-producing expression is evaluated once. Lowering can then project its
fields, compute expansion digests, or materialize route fields. It must not
repeat the original expression or move it across a conditional boundary.

When an authored type is equivalent to active `State`, Argent uses the
Silverscript AST to change only type and constructor occurrences. It applies
checked edits at classified spans and reparses the result. It does not replace
matching text in variables, fields, functions, comments, or strings.

### Storage payload digest

`digest(authored_state)` computes the Blake3 digest of an authored state's
storage payload. The compiler first applies the source-to-storage relation. It
then packs the storage fields in their declared ABI order and hashes the packed
bytes.

Expansion-backed fields contribute their validated storage digests. Generated
route fields do not contribute. The entry-body surface accepts `state(ref)`,
typed authored bindings and constants, and direct global or actor function
calls with a planned scalar authored-state result. It also accepts scalar
elements selected from planned authored arrays. A generated typed helper
evaluates a non-identifier value once before it projects and packs its fields.

This is not general expression inference. A constructor is proven at a typed
route, call, local, or array boundary. A linked constructor used only inside an
otherwise untyped expression is deferred until expression-derived uses can
participate in contract declaration planning.

### Successor materialization

A constructed successor has an authored source value and a resolved physical
target. The output boundary converts the value in two steps:

```text
authored source value
        │
        │ expansion lowering
        ▼
storage payload
        │
        │ add compiler-planned route context
        ▼
complete physical successor
```

Every physical field has one planned origin.

- A user field comes from the authored value through its source-to-storage
  relation.
- A generated field comes from compiler context, an authenticated input, a
  linked template, or a planned route transition.

User code cannot provide a generated field. Physical `State` values cannot be
used as authored successor values.

The boundary stabilizes a nontrivial authored expression before it projects
multiple fields. This preserves single-evaluation and source-order semantics.

### Exact continuation

`output <- self` is a resolved `ExactSelf` successor. It does not construct a
source, storage, or physical state value.

The generated contract compares the output script public key with the active
input script public key. This preserves the complete covenant instance state,
including generated fields. Exact continuation does not use an output-state
validation builtin.

### Template proof

Physical materialization and template authentication are independent.

| Available template proof  | Output builtin                         |
| ------------------------- | -------------------------------------- |
| Current template          | `validateOutputState`                  |
| Authenticated bound input | `validateOutputStateWithInputTemplate` |
| Explicit template witness | `validateOutputStateWithTemplate`      |

Each builtin receives a complete physical state value. The target layout plan
selects its physical type. The proof plan selects the builtin and its template
arguments. Neither decision implies the other.

#### Fixed scripts

When a static target has no physical state, its entire redeem script is
known when compiling the application. The compiler can compile that actor
first and compare the versioned P2SH script public key at each selected
input or output. A fixed target needs no template or split-length argument.
A route that still carries generated fields requires a state proof even
if the source actor omitted `owns`. Exact self continuation retains the
active input comparison described above.

The route still names the successor in the artifact. During planning, a
fixed peer or successor in the current covenant needs no route leaf. The
planner repeats this step because removing a leaf can make the source
actor fixed too. Each entry loads a known lock from a contract constant
into one local per target. This keeps Sil from repeating the 37-byte
literal when it unrolls input and output loops. See the two loops in
[`Controller.batch`](../tests/fixtures/runtime/context_fixed_actor_scripts/Controller.sil)
and its [Argent source](../tests/fixtures/runtime/context_fixed_actor_scripts/app.ag).

This shortcut covers statically named peers and successors in the current
covenant. An explicit `bind_input(hash, i)` checks a complete lock at runtime.
An `actor_type<State>` handle still identifies a template. A script hash
cannot replace that handle.

Omitting `owns` allows `Verifier()` and `Verifier[]()` without a state
argument. This does not introduce general empty struct values in Silverscript.
Observed and spawned outputs still use the template validator, which rejects
an empty physical layout. See the [constructor tests](../tests/optional_owns.rs).

#### Current-actor template witnesses

A static target that names the executing actor needs no prefix/suffix entry
witnesses. Outputs reuse the executing template. Input reads still authenticate
that template when required, but its prefix and suffix lengths are known at
compile time. Argent embeds them as `byte[4]` constants and reads them into
integer locals once per entry. The fixed width permits one fill-in pass without
changing the compiled layout.

This better matches single-entity specs in general. Their entries operate on
instances of one entity type, whose contract is already fixed, so callers should
not need extra arguments to describe its template. KCC20 transfers and delegates
are one example. The rule also applies when that actor belongs to a multi-actor
app.

Foreign targets, selectors, and open `actor_type` targets retain their planned
template witnesses. Other hidden arguments, such as spawn output indices, are
unchanged.

### Compiler ownership

The implementation divides this work across these modules:

- `src/compiler/model/layout.rs` builds typed source, storage, physical, and
  per-contract layout plans.
- `src/compiler/codegen/sil/state_boundary.rs` owns authenticated input
  projection, authored reconstruction, output materialization, template-proof
  selection, and exact preservation.
- `src/compiler/model/types.rs` plans state-valued signatures, bindings,
  arrays, and authored expression provenance before lowering.
- `src/compiler/codegen/sil/state_types.rs` applies checked Silverscript AST
  edits to authored type and constructor positions.
- `src/compiler/codegen/sil/body.rs` preserves source control-flow order and
  requests typed boundary operations. Generated locals holding authored successor
  values or complete physical successors use route ids, value roles, and authored
  output labels in their names.
- `src/compiler/codegen/sil/contract.rs` constructs generated contract ASTs.
- `src/compiler/codegen/compile.rs` retains final ASTs for base and context
  compilation and formatted Sil output.
- `src/compiler/codegen/emitter.rs` writes Sil, manifests, and artifacts from
  the completed plans.

Physical layout knowledge is limited to layout planning, the state boundary,
contract declaration emission, artifact emission, and runtime physical-state
construction. Ordinary expression and function lowering cannot construct a
trusted physical value directly.

### Required invariants

1. User state contains no compiler-owned route field.
2. Every source, storage, or physical conversion uses a typed boundary
   operation.
3. The compiler plans layouts once per emitted contract.
4. Field mappings use stable semantic identities, not string positions.
5. Input template proof occurs before physical input state is trusted.
6. Complete input reconstruction preserves nominal source identity.
7. Expanded reconstruction requires validated preimages.
8. Generated successor fields come only from compiler-planned context.
9. Template proof does not select the physical layout.
10. Physical layout does not select the template proof.
11. Exact continuation is an explicit semantic route.
12. State-producing expressions keep single-evaluation and source order.
13. The artifact records the physical layout and each generated field role.
14. Generated Silverscript has no unexplained layout or identity change.

### Coverage

Tests cover the four combinations of expansion and route augmentation. They
also cover:

- active, consumed, observed, open, linked, and selector targets;
- direct field projection and complete `state(ref)` reconstruction;
- valid and unavailable expansion openings;
- global and actor function parameters, results, locals, and nested calls;
- scalar, fixed-array, and dynamic-array state values;
- aligned `State` selection and named authored layouts;
- current, bound-input, and witnessed template proofs;
- exact continuation and mixed successor blocks;
- adversarial changes to user fields, generated fields, templates, and
  witnesses;
- generated Silverscript, artifact, runtime, and transaction behavior.

The main focused fixtures are under `tests/fixtures/state_layout/`.
`./check.sh --full` regenerates the tracked Argent examples. The Argent
Playground check runs the transaction flows.

## Generated Sil output

Each actor is lowered to one final contract AST. `CompiledActors` retains that
tree for compilation, and the Sil formatter uses the same tree for generated
source output.

`AnnotatedContractAst` keeps generated comments beside the contract tree. Each
comment is anchored to a node. The Sil formatter uses those anchors to place
comments in the generated source. Compilation uses only the contract AST.
