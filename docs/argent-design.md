# Argent design notes

Argent is an actor-style frontend for building multi-contract Silverscript apps
as well-formed covenant state machines. This document records the current
language and compiler design.

The focus is the compiler/runtime boundary: generated Silverscript, portable
artifacts, ICC flows, route families, and the source features needed to make
those pieces usable from Argent.

## Core design

- Argent emits plain Silverscript, not Silverscript covenant macros.
- User state is declared once with `state`.
- Each source state remains available as an authored value. Its contract-local
  Sil representation can be `State` or a named struct. A contract's physical
  `State` may additionally contain compiler-generated fields.
- [Compiler design](compiler-design.md) defines how authored values cross into
  physical contract state.
- An `actor` can own persistent covenant state. Omit `owns` for an actor
  with no authored state and construct it with an empty argument list,
  as in `verifier <- BigVerifier()`. For a [range of outputs](entry-clause-ranges.md),
  use `verifiers <- BigVerifier[]()`. Routing may still add physical fields.
  See [dispatch by script](icc-semantics.md#dispatch-by-script).
- `entry` declares callable transition paths.
- `emits` declares authorized output shape.
- `become` is tail-dispatch into successor actor state.
- Typed covenant inputs hide `readInputStateWithTemplate` boilerplate.
- Basic Silverscript data types stay visible as-is, such as `temporal`, `sig`, and `pubkey`;
  Argent does not invent wrapper primitive types for them.
- Prefix/suffix witnesses are generated Silverscript ABI, not Argent source
  surface.
- Every `become` route must be allowed by the entry's `emits` declaration.
- Covenant input/output shape is a first-class Argent concern.
- The main language/compiler contribution is hiding route logic, template
  propagation, and mechanical safety checks from application code.
- Named actor flows use a leader-auth output pattern by default.
- True cov-output N:M transitions are singleton per covenant id per transaction;
  ordinary named actor flows use auth-output coordination instead.
- Top-level helper functions are global. They may use their parameters and
  locals, shared constants, other functions, and explicit runtime context, but
  cannot capture actor constructor or state fields through bare names.
- Actor functions belong to one actor contract. They may access its fields and
  call global or same-actor functions. Global functions cannot call actor
  functions.
- Helper bodies are expected to otherwise be valid Silverscript-shaped code.
  Silverscript remains responsible for final helper/body validity where Argent
  has not lowered the expression itself.

## Application and covenant domains

An Argent app is a compile-time actor domain. A covenant ID identifies one
runtime covenant instance.

The model uses these rules:

- A closed covenant ID belongs to one app. An app with [open lineage](open-lineage.md)
  can authorize a successor from a different app or locking program under the same ID.
- One app can have many covenant IDs. Each launch subset or spawned actor group
  can start a separate instance of the app.
- The same source actor can be a member of several apps. Each `App::Actor` is a
  separate compile target. It has the route context and actor handle of its
  app.
- Typed `emits` stay inside one app. Together with `consumes`,
  they contribute to the selected app's route graph and commitment cuts.
- `observes` connects the current covenant to an existing covenant. The target
  can be in the same app or in a different app.
- `spawns` connects the current covenant to a new covenant. It has the output
  semantics of `observes` with no inputs. It also requires a genesis check.
- App dependencies form a directed acyclic graph. A source bundle compiles each
  app once, after its dependencies.

An importing app does not compile a foreign `App::Actor` in its own context.
It reads the actor interface and actor handle from the foreign app artifact.

## Surface syntax conventions

Argent uses different word orders for declarations and bindings. The syntax
reflects the purpose of each construct.

Declarations and value bindings follow Silverscript syntax. Argent-specific
transaction clauses extend the binding model to transaction roles and routes.

### Declarations

State fields, local variables, and callable parameters are declarations. A
declaration puts the type before the name.

```rust
state WalletState {
    int credits;
    pubkey initializer;
}

entry transfer(pubkey pk, int amount)
```

Type-first declarations preserve a direct high-level-to-Sil surface.

### Global and actor functions

A top-level `fn` declares a global function. A `fn` inside an `actor` declares
an actor function owned by that actor. Parameters use type-first declarations;
`-> Type` is omitted when the function returns no value.

```rust
const int BIAS = 1;

fn add_bias(int value) -> int {
    return value + BIAS;
}

state CounterState {
    int count;
}

actor Counter owns CounterState {
    fn current() -> int {
        return count;
    }

    fn adjusted(int delta) -> int {
        return add_bias(current() + delta);
    }

    entry inspect() emits none {
        require(adjusted(1) == count + BIAS + 1);
    }
}
```

Global functions are emitted into every selected actor contract. Their
parameters and locals occupy an isolated namespace: a bare name in a global
function cannot capture an actor constructor or state field. Global functions
may use shared constants, other global functions, their own parameters and
locals, and explicit Sil runtime context such as `tx` and `this`.

Actor functions are emitted only into their owning actor contract. They may
read that actor's available state fields by bare name or `self.<field>`, and
may call global functions or other functions on the same actor.
They are not methods: there is no cross-actor `actor.function()` call surface.

| Caller | Global function | Same-actor function | Other actor's function |
| --- | --- | --- | --- |
| Global function | Allowed | Not visible | Not visible |
| Actor function | Allowed | Allowed | Not visible |
| Entry | Allowed | Allowed | Not visible |

Entry input references, output handles, and `state(ref)` reconstruction are
entry-only. Functions receive complete authored state values through parameters.
State-valued parameters and results keep their authored Argent types in source;
the compiler lowers their representation separately for each generated actor
contract.

Global function names and actor function names share each generated contract's
callable namespace, so an actor function cannot reuse a global function name.
The same actor-function name may be used by different actors because each is
emitted only into its owning contract. Compiler operations such as `state`,
`digest`, and `unrestricted` are reserved and cannot be redeclared as
functions.

### Value bindings

A state value expression binds each field name to a value expression. A colon
separates the field name from the value expression. Commas separate the
bindings.

```rust
AgentCapsule next_agent = {
    energy: prev_state.energy - 1,
    generation: prev_state.generation,
};
```

`AgentCapsule next_agent` is a type-first declaration. The items in the braces
are value bindings. The final semicolon terminates the declaration.

### Role bindings

The `consumes`, `emits`, `spawns`, and `observes` clauses bind role names to
actor targets. A colon separates the role name from the actor target. Commas
separate the role bindings. Output handles are always named; a singleton can
use the unbraced `emits name: Actor` shorthand.

An actor target can be a statically named actor or a dynamic actor handle.
This `observes` clause uses a dynamic actor handle.

```rust
observes remote by self.agent_cov_id {
    inputs {
        agent: self.agent_type,
    }

    outputs {
        agent: self.agent_type,
    }
}
```

`agent` is the role name. `self.agent_type` selects the actor
implementation at runtime.

A `p2sh_input` is an entry-local reference to one authenticated spending
input. Declare it with `p2sh_input v = bind_input(expected, i);` and pass
`v` as an interface call target. Binding captures the transaction index and
checks the locking script. It does not declare a state layout or imply
covenant membership. See [dispatch by script](icc-semantics.md#dispatch-by-script).

### Route bindings

A `become` block binds each output role to its next actor and state. The `<-`
operator separates the output role from the successor expression. Commas
separate the route bindings.

```rust
become {
    white_out <- Player(next_white),
    black_out <- Player(next_black),
};
```

`white_out` and `black_out` refer to roles in the `emits` clause. The final
semicolon terminates the `become` statement.

A singleton route can omit the braces:

```rust
become next <- Player(next_player);
```

### Entry binding namespaces

Entry syntax distinguishes bare value bindings from role leaves that remain
scoped by an observe or spawn root. This prevents one spelling from appearing
to mean two different values in a route without needlessly reserving qualified
names.

| Identifier class | Examples | Rule |
| --- | --- | --- |
| Bare entry bindings | `self`, consume `peer`, emit `next`, observe root `asset`, spawn root `children` | Unique within the entry. They cannot collide with parameters, body bindings, or output labels. |
| Generated bare bindings | Spawn covenant `pair_id`; open-actor alias `observed_agent` | Follow the same rule because the entry body can reference them directly. |
| Entry parameters | `amount`, `recipient` | Cannot collide with bare entry bindings, output labels, other parameters, or body bindings. |
| Observed input leaves | `asset.inputs.src` | Remain root-qualified. They may repeat under different observe roots or match a bare binding, output leaf, local, or parameter. Existing uniqueness within one input block still applies. |
| Observed and spawned output labels | `asset.outputs.dst`, `children.outputs.left` | Scoped to their output group, so they may repeat across groups and may match input leaves. They cannot match a bare value binding, parameter, or body binding because they appear standalone on the left of `<-`. |
| Body bindings | Locals, loop variables, tuple or result bindings, and destructuring bindings, including nested declarations | Cannot collide with bare entry bindings, parameters, or output labels. Ordinary local-to-local lexical rules are unchanged. |
| Actor state fields | `count`, `owner` | Retain their existing behavior; this entry-namespace rule does not add a new restriction. |
| Observe covenant expressions | `observes asset by self.asset_id` | Introduce no binding. Only the observe root `asset` is reserved. |

An emit handle and a successor-state local must have distinct names. Otherwise
the two occurrences of `next` appear to denote the same thing even though one
is an output role and the other is an authored value:

```rust
// Rejected.
TurnState next = state(self);
become next <- Pong(next);
```

Observed input leaves do not have this problem because they remain qualified.
A local `src` does not shadow `asset.inputs.src`:

```rust
// Allowed.
int src = 1;
require(asset.inputs.src.amount >= src);
```

Input and output leaves may share a name, and output labels may repeat under
different roots:

```rust
observes asset by self.asset_id {
    inputs  { agent: Agent }
    outputs { agent: Agent }
}

require first.outputs become {
    left <- Pair(first_left),
};
require second.outputs become {
    left <- Pair(second_left),
};
```

Output labels are nevertheless reserved against value bindings because the
label is written standalone inside its route block:

```rust
// Rejected: the two uses of `dst` have unrelated roles.
TargetState dst = state(self);
require asset.outputs become {
    dst <- Target(dst),
};
```

### Consistency rule

Declarations put the type before the declared name. Value, role, and route
bindings put the local name on the left. Commas separate items in binding
lists. Semicolons terminate declarations and statements.

## Execution context ladder

Silverscript provides `tx` and `this`. Argent adds `self`. Together, these names
form an abstraction ladder:

```text
tx      complete transaction
this    active consensus input and script
self    logical Argent actor
```

For example, `tx.outputs[i].value` reads the transaction, and
`this.activeInputIndex` identifies the input that runs the script.

The ladder moves through three abstraction levels. `tx` exposes the complete
transaction. `this` identifies the active input and script. `self` presents the
active input as a logical Argent actor.

`self` is reserved and cannot name declarations or bindings, including in
global functions.

`self` is a context namespace. It is not an actor handle or another first-class
actor value. Bare `self` is valid only as an exact successor in
`output <- self`. Its valid and reserved members are:

```text
self.value  // Native KAS value of the UTXO consumed by the active input.
            // Type: int.
self.cov_id // Covenant ID carried by the active input. Type: cov_id.
            // Lowers to OpInputCovenantId(this.activeInputIndex).
self.state  // Reserved and invalid. Use state(self) to reconstruct the
            // user-level state from its fields.
self.type   // Reserved.
self.ref    // Reserved.
```

`self.cov_id` identifies the runtime covenant instance to which the active actor
input belongs.

An actor's effective top-level state cannot declare `state`, `value`, `cov_id`,
`type`, or `ref` as a field. This rule also applies to base fields and expansion
slots that are exposed by an expanded owned state.

The rule does not apply to fields of a nested state value. For example, the
`value` field below is valid because it is accessed through `payload`:

```rust
state Payload {
    int value;
}

state WalletState {
    Payload payload;
}
```

### Input references and authored state

Entries use the same read interface for the active input, consumed inputs, and
observed inputs:

```text
self
peer
asset.inputs.src
```

These names are input references. An input exposes its value and covenant ID.
An actor with declared state also exposes its authored fields.

```rust
ref.value
ref.cov_id
ref.<authored_field>
```

An actor that omits `owns` has no authored fields or `state(ref)` value.
For an actor that owns state, a field read projects one field from
authenticated physical state. Use `state(ref)` to reconstruct the complete
authored state.

```rust
AccountState current = state(self);
AccountState consumed = state(peer);
AccountState observed = state(asset.inputs.src);
```

`state(ref)` is available only in an entry body, including successor state
expressions. It is not available in clause expressions or in global or actor
functions. It excludes compiler-owned route fields and preserves the declared
state type. A function that needs the value receives it through a parameter.

`digest(authored_state)` computes the Blake3 digest of the authored state's
storage payload. It excludes compiler-owned route fields. Use
`digest(state(peer))` when the source value comes from an input reference.
`digest(...)` is also entry-body syntax and is not available in global or actor
functions.

For an expanded state, complete reconstruction requires validated openings for
all expanded fields. A direct field read requires only the opening for that
field. The compiler rejects reconstruction when an input provides only the
stored digest.

Exact continuation is a separate operation:

```rust
become next <- self;
```

It preserves the exact active covenant state. It does not reconstruct an
authored value. Only `self` currently supports exact continuation.

The compiler architecture for these conversions is in
[Compiler design](compiler-design.md#state-layout-and-lowering).

## Template hash rule

Argent uses Silverscript's template hash, which excludes all instance state,
including compiler-owned state:

```text
template_hash = blake3(i64le(template_prefix.length) || template_prefix || i64le(template_suffix.length) || template_suffix)
```

The state bytes live between prefix and suffix, so template references stored in
state do not participate in their own template hash.

## Hidden ABI state

Template and route fields are compiler-owned ABI state, not source-level user
fields.

The compiler adds fields such as these when an actor needs route context:

```text
gen__player_template
gen__game_template
gen__mux_routes_digest
```

The `gen__` namespace is reserved. The artifact records each generated field's
role, and `argent-runtime` constructs its value from the template plan.
Same-context transitions preserve these fields; routes to another actor derive
the target actor's planned context.

## Transaction builder context

Argent source should not expose prefix/suffix witnesses, route proofs, template
preimages, or other Silverscript machinery. The portable artifact records
recipes for this hidden material. `argent-runtime`'s artifact-level `TxBuilder`
combines those recipes with a `TxContext` to construct actor inputs, outputs,
and entry arguments.

## Route commitments

The route planner builds a deterministic commitment forest. Each actor gets a
cut that contains concrete actor templates and packed family digests. A route
transition keeps common nodes, opens packed families, and packs families that
the target does not need open.

The implementation separates three parts:

```text
graph classification -> commitment forest and cuts -> SIL lowering
```

Graph classification defines the current family and cohort policy. Commitment
planning has no Argent AST or SIL data. SIL lowering uses each cut transition to
generate fields, table witnesses, hashes, and output checks.

The planner data model supports nested commitment branches. Compiler lowering
currently supports one-level family tables. The artifact records route tables,
family metadata, cut-based receipts, and witness recipes. `argent-runtime` uses
these receipts to fill hidden witnesses.

[Route Planning](route-planner.md) defines the terms, policy, algorithms, and
compiler boundary. [Routing Optimization Opportunities](../src/routing/optimization.md)
records known cases where the current policy produces correct but inefficient
cuts.

## Same-template shortcuts

Route lowering uses the strongest template identity already proved by the entry
model:

- An exact self-continuation with `output <- self` compares the successor output's
  script public key with the active input's script public key.
- A statically named successor with a fixed script needs only an exact
  locking script check. This also applies to a fixed peer in `consumes`.
  Generated route fields count as physical state even when an actor omits `owns`.
- A same-actor continuation with new state uses `validateOutputState`.
- A foreign continuation can use `validateOutputStateWithInputTemplate` when a
  bound input already proves the target template.
- Other foreign continuations use `validateOutputStateWithTemplate` and a
  compiler-planned template witness.

When a state read is needed, Argent uses `readInputState` if the entry model
proves the current template is the expected template. Otherwise it uses
`readInputStateWithTemplate`. See [fixed scripts](compiler-design.md#fixed-scripts).

## Input and output shape

`consumes`, `emits`, `observes`, and `spawns` declare transaction shape. The
compiler lowers ordinary actor coordination as follows:

```text
leader input:    reads peer inputs through OpCovInput*
leader outputs:  validates successors through OpAuthOutput*
delegate inputs: verify they are not leader and require OpAuthOutputCount(active) == 0
```

Coordinated leader entries enforce the declared covenant input count and order.
Standalone entries that neither consume peers nor lead delegates allow
covenant batching. Delegates enforce a conservative minimum input count because
the leader may coordinate additional actors. Every entry enforces its exact
authorized output count and handle order.

An entry that serves a method must be the covenant leader unless it is a
fixed, outputless validator. Such a validator can also serve at a later
input of its covenant or without a covenant. Delegates cannot serve.

An `observes` clause declares the complete input and output groups of an
existing covenant and checks their counts. An optional
`require <observe>.outputs become` block checks the actor and state of every
output in its group when it runs.

A `spawns` clause declares an ordered genesis output group. The entry verifies
the derived covenant ID and must validate every output in the group in one
unconditional `require <spawn>.outputs become` block.

Flexible clause cardinality is specified in [Entry clause ranges](entry-clause-ranges.md).

### Output value policy

Every output created by the current entry must reference its native value
explicitly. This includes ordinary `emits` handles and group-qualified spawn
handles:

```ag
require(next.value == self.value);
require(children.outputs.first.value > 0);
```

An intentionally free value uses `unrestricted(handle.value)`. The declaration
is compile-time-only and emits no Silverscript.

Observed outputs are excluded: their emitting contracts own their value policy.
The initial check is syntactic and entry-scoped. It requires each output value
reference to appear somewhere in the entry body; it does not prove that a
restriction is meaningful or present on every control-flow path.

For a ranged output, this check is currently handle-level: one indexed
`next[i].value` reference satisfies the policy for the complete range. Argent
does not yet verify value disposition for every emitted item.

## Body lowering

The compiler lowers entry bodies into plain Silverscript. Targeted lowering
handles terminal `become`, typed locals, `if/else`, state constructors,
transaction values, consumed and observed state, actor selectors, and generated
route validation.

Argent does not yet own a full source typechecker. The compiler performs the
analysis needed for lowering and leaves final helper/body validity to
Silverscript where possible.

## Application continuation invariants

Argent proves the declared actor, template, route, and successor-state
relationships. Application identity rules—such as preserving an owner, matching
a game identifier, or closing the intended live actors—remain explicit
`require(...)` conditions in source.

## Compiler obligations

Argent-generated code enforces the declared mechanical invariants:

- covenant input shape according to the leader, delegate, and batching rules
- exact authorized output shape where declared
- planned hidden ABI state preservation and transition
- typed foreign input template checks
- same-template output validation through `validateOutputState` where applicable
- route commitment membership checks
- successor state validation with the chosen template
- no `become` route outside the entry's declared `emits` set

Anything not generated must be obvious in source and reviewable as application
logic.
