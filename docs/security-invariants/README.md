# Argent security invariants

This document records subtle security arguments behind Argent's generated
checks. It states the assumptions, claims, and short proofs that are easy to
lose when reading the compiler or generated Sil in isolation. It is not a
substitute for an audit of an application or its generated contracts.

## Artifact verification trust boundary

Artifact verification checks consistency between the schema, Silverscript
ABI, template plan, compiled frames, and declared artifact identity. It assumes
the artifact was produced by supported Argent and Silverscript compilers and
may rely on compiler-enforced representation invariants, such as fixed-size
runtime state fields.

Verification does not recompile the recorded source or attest compiler
provenance. An attacker can replace bytecode and related metadata together.
Consumers must obtain an artifact from a trusted build or compare its computed
identity with a separately trusted identity. Verification should not reproduce
parts of compilation only to reject representations that the supported
compilers cannot emit.

## In-app actor template identity

In a closed lineage, the covenant ID defines the app domain. Generated template readers
distinguish actors within that app. Each actor is identified by its template
hash and physical state length, but two actor frames can still accept the same
complete redeem script.

The actor frames must partition the valid app scripts: each valid script must
belong to exactly one actor. Argent conservatively rejects two in-app actors
when their complete script lengths are equal, their prefixes are comparable,
and their suffixes are comparable. The compiler checks final compiled frames,
and artifact verification repeats the check.

In an open lineage, identifying a local peer in a multi-actor app requires a
template proof. If a peer check or a typed cross-actor output uses a direct
template hash or a family commitment from route state, its trust anchor is the
active actor's initialized commitment. A wallet accepting a handoff must verify
that initialization against the intended artifact. Checks for the active actor
use its executing template. Checks for statically linked actors use the linked
artifact's template. Open ICC handles depend on an authenticated source for any
actor identity the entry relies on.

The complete definition and security argument are in
[Template-frame identity](template-frame-identity.md).

## Single-actor direct input state reads

A single-actor application can consume another input of the same actor without
a template witness. The compiler uses `readInputState` only when the selected
application has one actor and that actor consumes its own type.

The direct read assumes each selected input has the same generated contract
template and physical layout as the current input. In a closed lineage,
the covenant input group is confined to the application contract. In an open
lineage, the launch and migration authorities must preserve this assumption.

This exception must not apply to a multi-actor application. A matching source
actor name or state layout is not enough. Another actor contract can be in the
same covenant input group. In that case, the compiler must keep the template
witness and use `readInputStateWithTemplate`.

The same assumption applies to singleton same-actor observations, including
ranges. Open apps also use the ordinary coordination rules. See
[open-lineage peer authentication](../open-lineage.md#peer-authentication).

## Leader and delegate input groups

Delegate entries authenticate a coordinating actor without authorizing outputs
of their own. Argent closes coordinated same-covenant input and continuation
groups because an input cannot safely determine which entrypoint another input
selected.

The complete argument is in
[Leader and delegate input groups](leader-delegate-input-groups.md).

## Genesis spawns

Scripts cannot enumerate the genesis outputs authorized by an input. Argent
therefore passes each spawn clause the global indices of its declared outputs
as untrusted witnesses. The active input outpoint and every selected output's
value and script bytes are read directly from the transaction.

### Assumptions

1. Consensus derives a genesis covenant ID from the authorizing input outpoint
   and the complete output group carrying that ID, ordered by global output
   index.
2. Spawned Argent actors use the version-0 P2SH layout validated by the
   generated output checks.
3. The keyed covenant-ID hash is collision resistant.

### Claim 1: a spawn clause authenticates its complete genesis group

The generated script reconstructs the consensus preimage from the active input
outpoint, the statically declared output count, and the witnessed output
indices and transaction-derived output data. It requires the resulting ID to
equal the covenant ID of the first selected output.

Consensus derives that output's ID from its complete genesis group. Under hash
collision resistance, the witnessed sequence must therefore be exactly that
complete ordered group. Omitting, adding, reordering, duplicating, or replacing
an output changes the preimage. Checking the remaining selected outputs'
covenant IDs would add no further proof.

### Claim 2: one genesis group cannot satisfy two spawn clauses

For multiple clauses, Argent requires their first witnessed output indices to
be strictly increasing. A complete genesis group has one fixed first output, so
the same group cannot satisfy two clauses, and source declaration order is
bound to transaction group order.

### Scope

The checks authenticate every declared spawn group because the application may
grant authority to the resulting covenant IDs. Additional undeclared genesis
groups are allowed: their covenant IDs receive no authority from the declaring
entry.

## Virtual-field expansion canonicality

Expansion-backed (`virtual` / `expands`) state slots store `BLAKE3(Packed(value))`
per KCC-1 Section 3.9.1. Argent's generated write paths and `argent-runtime`
always pack canonical scalar payloads (`0x00`/`0x01` for `bool`, 8-byte
little-endian signed-magnitude for `int`).

On read, generated Silverscript verifies `blake3(byte[](preimage)) == digest`
and unpacks fields using Silverscript's native representations
(`bool(preimage[offset])` for `bool`, `OpBin2Num(...)` for `int`), matching
Silverscript's `readInputState` without adding extra on-chain canonical-byte
assertions.

Consequently:

- An already-canonical covenant keeps canonical virtual preimages across all
  Argent-emitted transitions (every write re-normalizes `bool` to `0x00`/`0x01`
  and `int` to canonical 8-byte little-endian).
- A genesis transaction — or an open `spawns` entry that allows an unconstrained
  virtual-slot digest — can install a digest whose preimage contains
  non-canonical bytes (for example `0x02`/`0x80` for `bool` or `-0` for `int`)
  or no known preimage at all (making routes that must open that slot
  unspendable).
- Full auditability of initial virtual-field values for genesis or open-spawn
  launches therefore depends on verifying the covenant's
  [genesis proof](../genesis-proof-tooling.md), which encodes authored state
  canonically and derives the expected expansion digests.
