# Artifact import regression notes

These cases were reproduced with [PR #69](https://github.com/argent-lang/argent/pull/69)
and [its follow-up](https://github.com/RossKU/argent/pull/1), through `498aaca`,
merged in a temporary checkout. The baseline was `master` at
`b280c5b4742a37abbfcc154a5872c909d7afaaad`. The inputs use only features that
worked on that baseline.

## Transitive source enum conflicts with itself

`leaf.ag` declares two actors, one enum, and the app `LeafApp`:

```rust
state S { int amount; }
actor A owns S { entry hold() emits none { require(amount >= 0); } }
actor B owns S { entry hold() emits none { require(amount >= 1); } }
actor enum Kind { A; B; }
app LeafApp { actor A; actor B; }
```

`middle.ag` imports `leaf.ag` without an alias. An entry in `MiddleApp`
observes `LeafApp::A`. `root.ag` imports `middle.ag` without an alias, and an
entry in Root observes an actor in `MiddleApp`. Root selects the same source
declarations of `A` and `B`:

```rust
app RootApp { actor Root; actor A; actor B; }
```

On `master`, Middle and Root both record `Kind` as `[A, B]`. In the merge,
Middle records `[LeafApp::A, LeafApp::B]` and Root fails with `imported actor
enum Kind conflicts with a local actor enum`. The linker preserves the
qualified names even when the consumer selects the same source enum and its
member declarations. Use the existing source declaration identity to
recognize this case; do not match actors by the last segment of their names.

## Enum names change artifact IDs without changing scripts

Put the declarations of `A` and `B` in `choices.ag`. Compile this app:

```rust
import "./choices.ag" as choices;
actor enum Kind { choices::B; choices::A; }
app RootApp { actor choices::A; actor choices::B; }
```

The merge records the variants as `[B, A]` instead of `[choices::B, choices::A]`.
The Silverscript ABI and compiled scripts are identical, but the artifact ID
changes. A genesis proof package composed by `master` still verifies on its
own. The same package no longer verifies with `--source` using the merged
compiler because the rebuilt artifact ID differs. Decide whether this change
to existing source outputs is necessary for import support.

## Source files with a JSON extension are rejected

`master` accepts Argent source in files ending in `.json` or `.JSON`, both as
the root file and in an ordinary module import. The merge treats those paths
as artifact inputs based on the extension and rejects them. If JSON extensions
are intentionally reserved for artifacts, document the restriction. Otherwise,
use the `with id` clause to distinguish artifact imports from source imports.
