# ICC Semantics

This document defines the intended source-level semantics for Argent
Inter-Covenant Communication (ICC).

ICC is a covenant-to-covenant delegation pattern. One covenant can make its own
transition depend on another covenant being spent in the same transaction. That
other covenant can enforce policy, inspect state, or authorize a special path
which the first covenant is not allowed to take alone.

The core idea is not "call another contract" in the usual imperative sense.
Both covenants are spent by the same transaction. Each covenant verifies its own
transition, and ICC gives them a shared language for saying "my transition is
valid only when that other transition is also present and shaped as expected."

Conceptually:

```text
same transaction

    [delegator input A]              [authority input C]
       requires C to be                 checks the transition
       present                          it is authorizing
              \                              /
               \                            /
                tx succeeds only if both pass
```

Argent provides three complementary forms of ICC.

- `id.co_spent()` proves that a covenant id participates in the transaction.
- `observes` lets one actor name the foreign covenant inputs and outputs it
  expects to inspect or constrain.
- Typed dispatch lets a caller use a result computed by a co-spent service.
  The caller can identify it by covenant ID or authenticate a specific input.

The important semantic point is that presence is not the same thing as
authorization scope. If covenant A only checks that covenant C is present, then
A knows C was validly spent, but A does not automatically know what C intended
to authorize. Sound ICC comes from coupling both sides intentionally: the
delegating side requires the authority to be present, and the authority side
tracks, binds to, or observes the delegated transition it is authorizing.

The authority side does not always need to inspect the entire delegated
transition on-chain. If the authority covenant requires an owner signature, that
signature can approve the full transaction. In that shape, the authority may use
signature validation as the coupling mechanism, or combine a signature with
targeted on-chain checks for the specific state fields it cares about.

This pattern also supports one-way dependencies. The delegator can depend only
on an authority covenant id, while the authority knows the delegator's state or
contract interface well enough to authorize it. That lets a general delegating
contract stay independent of each concrete authority implementation, as long as
the authority explicitly accepts responsibility for the delegated transition.

## Typed dispatch

An interface declares a public method and the types of its arguments and
result. The first argument of `Interface::method(target, ...)` selects the
input carrying the statement. The remaining arguments match the public
signature. A `cov_id` selects `cov[0]`, the first transaction input spending
that ID. A [script binding or typed input handle](#dispatch-by-script)
selects a specific input. Both forms use the same method and wire format.

Pass a stored ID, an entry parameter or an observed input's `.cov_id`
directly. An imported interface uses `alias::Interface::method(target, ...)`.

A concrete app uses only the interfaces it references. A standalone source
containing interface declarations and no app or actors still validates those
interfaces.

```rust
state Reserves { int a; int b; }
interface SwapFee {
    fn quote(Reserves reserves, bool a_to_b, int amount) -> int;
}

// In a caller with a cov_id fees_id field
int fee_bps = SwapFee::quote(self.fees_id, Reserves { a: 1000, b: -500 }, a_to_b, amount);
require(fee_bps >= 0 && fee_bps <= self.max_fee_bps);
```

A provider declares `implements SwapFee` on its actor and supplies at least
one serving entry per method. Entry names and authored arguments are independent
of the public method. A serving entry has exactly one unconditional `serve`
at entry-body scope. Its binders take the argument types in declaration order
and are scoped to the answer expression or block. The answer can use the
actor's state, ordinary entry arguments, transaction context and earlier local
bindings.
Use explicit state names for struct literals supplied as dispatch arguments
or serve results. The serve assertion executes even without a caller. The
entry still enforces its ordinary spend and continuation rules. An imported
interface uses `serve alias::Interface::method as |...| => ...;`.

```rust
state FeeState { int bps; }

actor Flat owns FeeState implements SwapFee {
    entry settle(int witness) emits next: Flat {
        require(witness == 7);
        serve SwapFee::quote as |reserves, a_to_b, amount| => self.bps;
        require(next.value == self.value);
        become next <- self;
    }
}
```

A block answer runs ordinary scoped statements and ends with a single-value
`return`. Early and nested returns are rejected. The compiler checks the
computed value against the proposed result before the entry continues.
Locals declared inside the block stay there. Assignments to earlier entry
locals are visible after the block.

For example, replace the single `serve` expression in `settle` with the
following policy. The lambda captures `large_bps` from the entry.

```rust
// Add 15 basis points for trades over 10% of the input reserve.
int large_bps = self.bps + 15;
serve SwapFee::quote as |r, a_to_b, amount| => {
    int reserve = r.a;
    if (!a_to_b) { reserve = r.b; }
    int fee = self.bps;
    if (amount > reserve / 10) { fee = large_bps; }
    return fee;
};
```

The composer proposes one statement per serving input. The reader checks
that the selected input differs from the active input, authenticates its
leading push, checks the method and arguments, then decodes and returns
the proposed result. The serving entry checks the computed result against
the same bytes. A covenant ID always selects `cov[0]`. A serving leader can spend with
same-ID peers under the ordinary required, optional or ranged `consumes`
rules. A delegate can call the method on its own group's leader.

Dispatch calls are available only in entry bodies. Actor helpers, global
helpers and constants cannot dispatch. Helpers can compute ordinary values
from arguments supplied by the entry, including dispatch results. Calls follow
the evaluation scope of their source expressions. A branch that is skipped
does not read a statement, and `&&` and `||` short-circuit when the right
operand contains a dispatch call. Use the result in an expression or bind it
to a local before destructuring. A state-valued result can be used as a typed
successor where its state type matches the destination. Both state-valued
results and state-typed serve binders can be passed to `digest(...)` when their
state supports the usual Argent digest layout.

Multiple callers can read the same statement. Each reader supplies its
expected argument values and runs its own policy on the answer. A second
independent service can use its own covenant ID and statement. Inputs from
different groups can be interleaved as long as each leader remains first in
its group and each group meets its own input ordering rules. Script execution
order is immaterial. In a cycle, each participant reads a proposed statement
and validates its own. The composer must supply answers that satisfy all of
those constraints simultaneously for the transaction to pass the VM.

Trust in a covenant ID covers its entire lineage, including
genesis and every way outputs can enter or continue under that ID. Genesis,
mixed spawns and migrations must preserve the dispatch contract across that
lineage. Every path under the ID must enforce the advertised statement when
serving a method and prevent a forged statement on other spends. For example,
an upgradeable ZK verifier can keep its ID as verification code changes when
its issuance and migration rules preserve the guarantee attached to a
successful verification statement. Each application chooses how to
authenticate the ID and which lifecycle rules to trust.
For action-specific authorization, include the relevant caller, action,
amount, destination and freshness fields in the statement or check them in
the transaction. A shared statement can be reused by other callers in its
transaction.

### Dispatch by script

`p2sh` is the 32-byte BLAKE2b hash of a complete redeem script. Use explicit
casts through `byte[32]` to convert between it and other 32-byte identities.
A template hash describes the code around a state region and cannot replace
a script hash.

```ag
// The policy stores a trusted p2sh and the spender supplies an int index.
p2sh_input v = bind_input(self.verifier, i);
require(Verification::verify(v, self.root, new_root));
```

`bind_input` takes an absolute input index in the spending transaction.
It rejects the active input, an invalid index or a locking script that
does not exactly match the expected versioned P2SH script. The check runs
when the declaration executes, even if the entry never dispatches. This
lets an entry require a raw validator that checks a shared payload without
implementing the statement protocol.

The entry-local handle identifies that authenticated input. Dispatch reads
its statement directly. The index can come from an ordinary entry argument
or a computation. There is no extra selection witness or input search.

| First argument of the method call | Input selection | Interface assurance |
| --- | --- | --- |
| A `cov_id` | First input of that covenant | The application trusts the covenant's lineage |
| A handle from `bind_input(self.verifier, i)` | Input `i` with the trusted script | The application trusts that script to enforce the method |
| A handle from `bind_input(BigVerifier, i)` | Input `i` with the fixed actor's script | The compiler checks the actor's interface and serving method |
| A handle from `consumes { v: BigVerifier }` | The already authenticated covenant input | The compiler checks the actor's interface and serving method |

A dynamic hash must come from a source the caller trusts. An unchecked hash
supplied by the spender lets that spender choose the validation policy.
When dispatching to external code, check that every spend path enforces a
valid statement or prevents the caller from reading one.

An actor can omit `owns` and be constructed as `BigVerifier()`. A static
script binding requires a fixed script. The compiler checks the physical
layout, including any generated routing fields. For fixed actor targets
in `become` and `consumes`, it checks the exact locking script without
including the verifier's redeem script in the handoff witness. If this
removes the last routing field of a predecessor, that predecessor can
itself have a fixed script. A cycle of explicit script bindings cannot
supply a final script for either actor and fails at compile time.

Use `bind_input(BigVerifier, i)` to select a known actor by index, or pass
an authenticated `consumes` handle directly, including a checked element
such as `verifiers[i]`. The latter index selects a position within the
declared range. A `bind_input` index is always absolute.

A fixed, outputless validator can serve from a nonzero covenant slot or
from an input without a covenant. All ordinary coordination and delegate
guards still apply. Other providers retain the slot-zero requirement.

A script hash identifies code. To identify a particular instance, the
[paired verifier example](../examples/p2sh/README.md) checks the original
transaction ID and output positions on both inputs.

### Statement codec, version 1

The [KCC-1 entrypoint tag](https://github.com/kaspanet/kccs/blob/main/kcc-0001.md#351-dispatch-tag)
selects the spending entry within its program. The dispatch statement is a
separate convention inside the first `byte[]` argument. Its 32-byte method ID
identifies the public method across programs. For example, the entry tag can
select `settle` while the statement identifies `SwapFee::quote`. The method
signature uses KCC-1 dispatch type names and also includes the declared
interface name and the return type.

The first push starts at byte zero of the serving input's `signature_script`.
Any app with an implementing actor reserves the first physical `byte[]`
parameter on every entry of every selected actor, including siblings,
delegate entries and admin paths. Each non-serving path checks a canonical
empty push (`00`). The remaining SigScript items are the authored ABI
arguments, existing generated witnesses, entry dispatch tag and P2SH redeem
script push, in that order.

```text
statement = method_id[32] || encode(arg0) || ... || encode(argN) || encode(result)
frame     = canonical_kaspa_push_header(statement.length) || statement
```

Both scripts read the exact frame width with `OpTxInputScriptSigSubstr`,
which rejects a truncated SigScript. The caller checks the push header, method
ID and exact encoding of its arguments, then decodes the result. The provider
checks the first push against its ABI parameter, verifies the method ID,
decodes the arguments and compares the result bytes with its encoded answer.

The Kaspa Script push header changes width after 75, 255 and
65,535 payload bytes. Composition includes the entry tag and final redeem
push in the signature-script length limit. A second record or extra bytes in
the push invalidate the frame.

The method ID is the full 32-byte BLAKE3 digest of the UTF-8 signature.
Interface and method names are case-sensitive identifiers matching
`[A-Za-z_][A-Za-z0-9_]*`. Use `()` for an empty parameter list. There is
no whitespace, length prefix or terminator.

```text
Interface::method(T1,...,Tn)->Result
SwapFee::quote({int,int},bool,int)->int
```

KCC-1 groups the ordered field types of each record in literal braces,
recursively. For example, `{int,{bool,byte[2]}}` is one argument, while
`int,{bool,byte[2]}` denotes two. Parameter, record and field names,
import aliases and implementation names are local. Both sides must agree
on field order, including the meaning of positions that have the same type.
Adding another method to an interface leaves existing IDs unchanged.

| Type | Signature spelling | Canonical statement encoding |
| --- | --- | --- |
| Boolean | `bool` | Exactly one byte, `00` or `01` |
| Integer | `int` | Eight little-endian signed-magnitude bytes using Kaspa NUM2BIN. The high bit of the last byte is the sign. Writers encode zero with all bits clear. |
| Byte | `byte` | One raw byte |
| Fixed bytes | `byte[N]` | Exactly `N` raw bytes, with positive `N` written in decimal without leading zeros |
| `p2sh` | `byte[32]` | 32 bytes of the redeem script hash |
| Nonempty fixed-layout state | `{T1,...,Tn}` | Fields encoded in declaration order, recursively |

The caller enforces canonical argument bytes. The provider enforces
canonical result bytes. Neither re-encodes the fields it reads.
As with virtual fields, readers use native Sil conversions. In a Boolean
context `00` and `80` are false and all other single bytes are true.
The `bool` cast preserves the underlying byte, so even a canonical false
occupies one byte when inspected as `byte[]`. `OpBin2Num` reads negative
zero as zero. These rules also apply to fields inside records.

A provider can run without a caller. It can then accept noncanonical
argument bytes. Likewise, a caller relies on the provider to enforce
canonical result bytes. An independently written service must enforce
the same result encoding, especially if a consumer uses the raw bytes.

The compiler enforces the source type `p2sh`. The v1 frame format encodes
the value as fixed bytes, so a wire method ID alone cannot distinguish
a script hash from a raw 32-byte field.

Use a distinct interface name for a distinct protocol with the same method
signature.

For `SwapFee::quote` above, the method ID is
`819b8ebf9699407741452634de31f029cf7e1ed0d44812fa692f83087b89b3e3`.
With reserves `{a: 1000, b: -500}`, direction `true`, amount `100` and
result `30`, the 66-byte SigScript prefix is the concatenation of these
hex rows.

```text
41
819b8ebf9699407741452634de31f029cf7e1ed0d44812fa692f83087b89b3e3
e803000000000000
f401000000000080
01
6400000000000000
1e00000000000000
```

The ABI records the declared methods and whether each entry has an empty or
serving leading bus. The first physical parameter is named `gen__dispatch_bus`
for an empty bus and `gen__dispatch_bus_<ordinal>` for a serving bus. The
ordinal is the zero-based position in the artifact-wide method table, which
is deduplicated and sorted by the full method ID. Each serving statement still
starts with the full 32-byte method ID. Structural verification checks that the
parameter name and `byte[]` type agree with the declared role and method ID.
Each serving entry keeps its own field names for constructing the statement.

Use `EntryCall::new("entry").args(args![...])` to supply authored arguments.
On a serving input, append `.statement(statement)` for a known
`DispatchStatement` or `.statement_with(|tx, input_index| ...)` to compute the
statement from the assembled unsigned transaction and serving input index.
Use `.try_statement_with(...)` when that computation can return an error.
`DispatchStatement::new(method_args, result)` takes public method arguments
in declaration order and the proposed result. The authored entry arguments
are supplied separately, and `.args_with(...)` can derive them from the same
transaction. The builder encodes the statement using the serving entry's ABI,
supplies empty pushes on the other service-family paths and runs the VM.

Version 1 fixes the public wire types to the table above. The private entry
ABI still admits its ordinary types. The bus lives in witness data outside
the v1 transaction ID. Applications can bind the answer in their state or
outputs when they need a persistent commitment. `tx.payload` remains available
to the application.

See the fee and receipt [examples](../examples/dispatch/README.md).

## Observes

An `observes` clause declares a foreign covenant view for one entrypoint.

```rust
observes asset by self.asset_covid {
    inputs {
        proxy: MinterProxy,
    }

    outputs {
        proxy: MinterProxy,
        recipient: Token,
    }
}
```

The name after `observes` is a local handle for this foreign covenant view. The
expression after `by` evaluates to the observed covenant id. The `inputs` and
`outputs` blocks declare the observed transition shape that this entrypoint
expects.

Within the entry body, the observer can read named observed input state:

```rust
MinterProxyState prev_proxy = state(asset.inputs.proxy);
```

and can require named observed outputs to become specific actors:

```rust
require asset.outputs become {
    proxy <- MinterProxy(next_proxy),
    recipient <- Token(next_recipient),
};
```

At the source level, this means:

- `asset.inputs.proxy` is the observed input named `proxy`
- `asset.outputs.proxy` is the observed output named `proxy`
- `MinterProxy(next_proxy)` means the observed output must become `MinterProxy`
  with `next_proxy` as its state
- if present, a `require … outputs become` block must cover every declared
  output in its group

The source program should describe the relationship between the covenants, not
the implementation details needed to enforce that relationship.

An observed handle can name a [range](entry-clause-ranges.md#observes) of one
fixed actor, for example `tokens: TokenAsset::Token[0..=3]`. Either side can
start at zero. An output range uses a bulk route such as
`tokens <- TokenAsset::Token[](next_states)`. To reuse an input template for
an output, Argent needs a matching input that is guaranteed to exist.

Use `asset.inputs.tokens.length` for the count, `asset.inputs.tokens[i]` for
an input reference, and `state(asset.inputs.tokens[i])` for its authored state.

## Co-spend presence

`.co_spent()` is the source-level way to require a covenant id to be present
in the transaction.

```rust
require(controller_id.co_spent());
```

This is useful on the delegated side. For example, an asset-side proxy can store
the controller covenant id and require that the controller is co-spent before
the proxy accepts a mint transition.

`.co_spent()` is only a presence check. It should be read as "the covenant id
appears as a valid input in this transaction." The rest of the ICC design must
make sure the present covenant is the right authority for the transition.

## Closed ICC

Closed ICC observes concrete actors from a known app artifact.

Example: a mint controller observes the concrete `MinterProxy` and `Token`
actors from the Token asset app.

```rust
import "./token_asset.ag";

actor Minter owns MinterState {
    entry mint(...)
    observes asset by self.token_covid {
        inputs {
            proxy: TokenAsset::MinterProxy,
        }

        outputs {
            proxy: TokenAsset::MinterProxy,
            recipient: TokenAsset::Token,
        }
    }
    ...
}
```

In closed ICC, actor names inside `observes` are concrete.
`TokenAsset::MinterProxy` means the `MinterProxy` actor from the imported asset
app. `TokenAsset::Token` means the concrete `Token` actor from that same app.
The controller compiles the asset app first. It then uses the exported actor
interfaces and actor-type handles. It does not compile the asset actors as
members of the controller app.

Closed ICC is the right model when the observer is intentionally composed with a
specific known app or protocol.

Closed ICC rules:

- observed actor names refer to concrete actors from known artifacts
- the observer commits to those concrete actor identities
- callers cannot choose a different implementation for those slots
- app dependencies should have stable identity and interface fingerprints
- source code reads and writes observed state through the declared names

The closed token mint shape is a typical example:

```text
asset app:
    MinterProxy delegates mint authority to controller id
    Token represents the recipient asset state

controller app:
    Minter observes asset.MinterProxy and asset.Token
    Minter enforces issuance policy
    Minter tells the asset-side proxy and recipient what states to become
```

## Open ICC

Open ICC observes an actor chosen outside the observer artifact, constrained by
an interface-like state shape and source-level actor handles.

The useful mental model is dynamic dispatch over covenant templates. The
observer knows the state interface it is willing to work with, but it does not
hard-code every possible implementation.

```rust
state CellState {
    cov_id agent_covid;
    actor_type<AgentState> agent_type;
    int tick;
}
```

Here `agent_covid` identifies the observed agent covenant instance, while
`agent_type` is the concrete actor handle the cell has agreed to interact with.

An open ICC entry can then observe that agent:

```rust
entry advance()
observes remote by self.agent_covid {
    inputs {
        agent: self.agent_type,
    }

    outputs {
        agent: self.agent_type,
    }
}
emits {
    cell: Cell,
} {
    AgentState prev_state = state(remote.inputs.agent);

    AgentState next_state = {
        controller_id: prev_state.controller_id,
        caps_digest: prev_state.caps_digest,
        energy: prev_state.energy - 1,
    };

    require remote.outputs become {
        agent <- self.agent_type(next_state),
    };

    CellState next_cell = {
        agent_covid: agent_covid,
        agent_type: agent_type,
        tick: tick + 1,
    };

    require(cell.value == self.value);
    become cell <- Cell(next_cell);
}
```

`self.agent_type` is not an actor instance; it is an actor handle value. The
`actor_type<AgentState>` type says that whatever implementation the handle denotes
must expose the `AgentState` state shape. Using the same handle in the observed
input and output means the observed transition must preserve that implementation
identity while changing only the state the cell authorizes.

When the handle is not already stored or passed by the observer, the entry can
bind a scoped runtime handle with `as`:

```rust
observes remote by self.agent_covid {
    inputs {
        agent: actor_type<AgentState> as observed_agent,
    }

    outputs {
        agent: observed_agent,
    }
}
```

`observed_agent` is scoped to this `observes` clause and names whatever actor
handle the observed transition carries. That form is useful when the observer
only needs same-implementation preservation, not equality to a handle already
committed in observer state.

Open ICC is the right model when the observer wants to support independently
published agent contracts that share a state ABI or interface discipline.

Open ICC rules:

- `actor_type<State>` is a first-class actor handle type
- the observer may store or receive an `actor_type<State>` handle
- observed actors must have a state shape compatible with that actor type
- the observed transition must bind to the same actor handle the observer
  committed to
- the compiler must not silently replace an open actor handle with a concrete
  closed artifact dependency

In-app selection uses explicit actor-enum types, such as
`Move target = Move::Knight;`. `actor_type<State>` is an external actor handle,
not an enum selector. In-app actors can be used as values only through an actor
enum group, not by their bare actor names.

This is different from ordinary dynamic dispatch in one important way: the
observer does not execute the implementation body. The observed implementation
is a covenant input in the same transaction and validates itself. The observer
only constrains the parts of that transition it cares about.

## Source-state actor handles

An app-qualified actor such as `tokens::TokenApp::Token` is a static handle
value. It can be compared with a stored `actor_type<tokens::TokenState>` or
used in a typed handle declaration, helper, or constant. Argent embeds the
linked actor's exported `actor_type_handle`, not its canonical Sil template hash.

Value references create app dependencies and interface imports even without
an `observes` or `spawns` clause. Within each generated contract, repeated
references share one imported constant; the value itself adds no transaction
witnesses or route-state fields.
It does not grant current-covenant routing to a foreign actor. In-app selection
still uses explicit actor-enum types; same-app static handle literals are not
supported.

Handle transfers keep their declared source-state identity through locals,
fields, calls, and local-array operations. Direct actor literals support their
authored and expansion-base views; copying a typed value keeps its declared
view. Handle arrays currently belong only in body-local declarations, not entry
or helper signatures, state fields, or constants.

Each actor exports one `actor_type_handle`. The handle uses the physical source
state that an external app can provide. If the actor state expands another
state, the handle uses that base state.

An actor can also carry compiler-owned route commitments. In that case, Argent
gives its redeem script two logical template cuts:

```text
canonical sil template used inside the defining app:
[ prefix ][ fixed route context ][ concrete state ][ suffix ]

external actor_type<Capsule> handle:
[ prefix + fixed route context ][ Capsule state ][ suffix ]
```

Internal routes use the canonical sil template. The external handle absorbs the
fixed route context into its prefix, so an observer sees only the stable capsule
layout. Virtual fields remain implementation-owned state and are not used for
route metadata.

In authored Argent code, unbound `virtual` fields do not exist on the capsule
struct:

- An observer using `actor_type<Capsule>` constructs and passes only the public
  fields; each singleton observed output materializes its own virtual-slot
  witness strictly at `require <obs>.outputs become`.
- A concrete actor that owns `Capsule` directly (or partially `expands` it)
  leaves unbound `virtual` slots unused; generated writes, `argent-runtime`,
  and `argent-genesis` fill those slots with 32 zero bytes (`[0u8; 32]`).
- A state whose fields are all `virtual` (e.g. `state VaultBase { virtual policy; }`)
  can be declared or imported as an `expands` base, but cannot be owned
  directly, used in `actor_type<...>`, or used as an authored value. To observe
  such an actor by identity, native value, or raw digest without adding a dummy
  field to the actor, declare a non-virtual view with matching `byte[32]`
  fields (e.g. `state RawVault { byte[32] policy; }`).
- If an open-ICC observer explicitly needs to read or pin the raw 32-byte
  digest stored in a `virtual` slot, it can declare a local non-virtual copy
  replacing `virtual field;` with `byte[32] field;`. Both on-chain template
  cuts and `argent-runtime`'s dynamic `actor_type` layout matching compare
  lowered field names and types rather than state names or `virtual` qualifiers.

Each actor has exactly one source-state handle. Its template receipt records
both identities:

```json
{
  "sil_template_hash": <sil-template-hash>,
  "actor_type_handle": {
    "state": "AssetCapsule",
    "context_fields": ["gen__wallet_asset_template"],
    "template": {
      "prefix": <wider-prefix>,
      "suffix": <sil-suffix>,
      "hash": <external-handle>
    }
  }
}
```

For an actor with no compiler-owned context, the handle template equals the
canonical sil template. The artifact still includes the handle. This rule gives
linkers and runtimes one required field for all actors.

When every instance of an actor has the same redeem script, the compiler
also writes `fixed_p2sh` alongside `sil_template_hash`. An importer can use
this 32-byte hash directly as an Argent `p2sh` value. It is the BLAKE2b-256
hash of the complete redeem script. Even one generated routing field makes
the script stateful, so the compiler omits the field in that case.

Artifact verification checks any supplied `fixed_p2sh` against the compiled
layout and bytecode. Older artifacts may omit it even for fixed actors.
The actor type handle and interface fingerprint are unchanged.

Route context is initialized from in-app canonical sil template hashes. External
handles therefore do not feed back into the route graph and cannot create a
recursive template definition. Artifact verification also requires the listed
context fields to be the leading compiler-owned fields in the physical runtime
state layout.

## Input-Only Open Observation

Sometimes an observer only reads a foreign input and does not constrain a
matching output. In open ICC, this still needs an actor handle. The
compiler should not invent one.

Legal state-carried form:

```rust
state CellState {
    cov_id agent_covid;
    actor_type<AgentState> agent_type;
}
```

Legal entry-parameter form:

```rust
entry inspect(actor_type<AgentState> agent_type)
observes remote by self.agent_covid {
    inputs {
        agent: self.agent_type,
    }
} {
    AgentState current_state = state(remote.inputs.agent);
    require(current_state.energy >= 0);
}
```

If an open observed input has no matching observed output and no source-level
`actor_type<State>` handle binding, the program should be rejected.

## Choosing Closed Or Open

Use closed ICC when:

- the observed actor is part of a known app
- the observer is supposed to bind to that exact app interface
- callers should not choose an alternate implementation
- artifact bundles can verify the concrete dependency

Use open ICC when:

- independent actors should be able to plug into the same observer
- the observer only depends on a shared state/interface shape
- the concrete actor handle is part of user or protocol state
- dynamic dispatch over actor implementations is intentional

The compiler should keep these modes distinct. A concrete imported actor should
not accidentally become an open dispatch slot, and an open `actor_type<State>` handle
should not accidentally become a closed dependency on one implementation.

## Language Surface

The main ICC constructs are listed below.

- `cov_id`: covenant id value type
- `id.co_spent()`: require the covenant id to be present in the transaction
- `Interface::method(target, ...)` reads a typed statement from a covenant
  leader, a bound script input or a `consumes` handle.
- `p2sh_input v = bind_input(expected, i);` authenticates input `i` against
  a `p2sh` hash or a fixed actor.
- `implements Interface` declares the methods of a provider. `serve` checks
  an expression or a block ending in `return value;` against the statement.
- `observes <name> by <cov_id_expr>`: declare an observed covenant view
- `inputs { handle: Actor, }`: name observed inputs
- `outputs { handle: Actor, }`: name observed outputs
- `inputs { handle: self.actor_field, }`: constrain an observed input by a
  stored actor handle
- `outputs { handle: self.actor_field, }`: constrain an observed output by a
  stored actor handle
- `inputs { handle: actor_type<State> as observed, }`: bind an open observed actor handle
- `outputs { handle: observed, }`: require an output to use the same open actor handle
- `<observe>.inputs.<handle>.<field>`: project an authored field from an observed input
- `state(<observe>.inputs.<handle>)`: reconstruct complete authored observed input state
- `<observe>.inputs.<handle>.value` / `.cov_id`: read the observed input value or covenant id
- `require <observe>.outputs become { ... };`: constrain observed outputs
- `actor_type<State>`: first-class actor handle type

These features should let source code express ICC intent without exposing the
implementation machinery used to enforce it.
