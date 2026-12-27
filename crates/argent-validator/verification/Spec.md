# Argent translation specification

**Required property.** For a resolved app, each successful execution of
an accepted translation must satisfy the source entry on the same inputs
and produce only the permitted effects. The public artifact must describe
the checked program. Any failed check must fail the build. Rejecting a
valid program is a separate availability defect.

Read [entry execution](Entries.md), [statements and expressions](Expressions.md),
[dispatch](Dispatch.md) and [routing](Routing.md). The tables state the
required rules. The right column names fields of
[Argent.Guarantees](Review.lean). Each Lean implication is limited to its
stated premises. [Plan.md](Plan.md) lists the remaining proof obligations.
The full property above is open.

## What counts as acceptance

1. [The retained AST checks](../../../src/compiler/codegen/compile/validator.rs)
   run on the selected contracts. `program` ties eight entry checks to the
   same function. The [full entry check](../src/check/complete.rs) also
   passes the prologue's end position to the body check on that function.
   The `complete` claim proves this connection for every selected entry.
2. [The artifact checks](../../../src/compiler/codegen/emitter.rs) run on the
   artifact built from those contracts and the backend's results. The
   compiler returns it only after all checks succeed.

The Rust call sites must run all required checks, propagate each failure
and pass the same app and retained data throughout. Lean proves properties
of the extracted checks. The call sites are still trusted.

| Build rule | Review.lean |
| --- | --- |
| Each selected actor has a contract under its own name. Each source entry has one matching entrypoint. The counts agree. The validator applies the entry checks to that same function. | `program`, `complete`, `entryCount`, `entryMatch` |
| Retain the declared constants and the template sizes and linked script identities the contract needs. | `constants` |
| Justify every retained function. Each entry digest call takes one operand and resolves to a unique helper. | `inventory` |
| For every authored helper, match its parameters and results, then compare the entire body in the scope of those parameters using the statement and expression rules. | `helpers`, `helperValues`, `preservation` |
| Keep constructor, generated fields and storage fields in their declared order. Include physical structs when their field layouts differ from source. | `shell`, `schema` |
| In Sil and the artifact, pass the optional bus first, then authored parameters, then the hidden witnesses in order. | `signatures` |
| The artifact must describe the selected actors, entries, delegate roles, inputs, outputs, observations and launches, with the same names, targets and bounds. | `artifactCoverage`, `interactions`, `delegateRoles` |
| Preserve dependency identities in order. Include each required imported actor exactly once with its interface, state and fingerprint. | `links`, `importKeys` |
| Publish exactly the backend script and state span of each selected actor. Account for concrete contexts and their generated field prefixes. | `backend` |
| Bind each hidden parameter to a recipe with the required purpose, subject and usage. Every recipe must serve a parameter. | `witnesses` |
| Account for each source struct, each retained struct and each required merge alias. Every ABI row has a matching origin. | `abi` |

## Assumptions

* Parsing and name resolution supply the intended declarations. Readers
  report actual nodes, bindings and backend results. Any layout or plan
  supplied to a theorem is a premise until independently checked. Generated
  names locate declarations. The relevant check must also establish their
  identity, shape and scope.
* SilverScript and the VM implement the stated operations. The backend
  compiles the checked AST faithfully. The formatted Sil listing is for
  inspection. This specification ends before opcode translation.
* The ledger enforces input identity, ordering and authorization. Hashes
  bind the bytes they commit to. Genesis and authorized migrations establish
  the starting conditions in [routing](Routing.md).

[Soundness.lean](Soundness.lean) assembles the proofs of all listed Lean
claims. A successful extraction alone establishes no semantic property.
