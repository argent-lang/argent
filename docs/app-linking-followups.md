# App linking follow-ups

This file lists the immediate work after the first app-linking change. Complete
the artifact checks before the new linking features.

## Verify linked actor receipts

**Area:** Artifact generation and verification, app linking, `argent-rt`, and
runtime tests.

**Context:** An importing artifact records a foreign actor interface and
`actor_type_handle`. The handle includes compiler-generated route context. A
new build of the foreign app can keep the same state field shape but produce a
different handle.

The runtime binds the exact dependency artifact and compares interface
fingerprints. It does not verify the imported handle against the exported
handle. The fingerprint contains only the actor name, state name, and top-level
Sil state fields. It does not contain nested state layouts, Argent source
types, state expansions, or the actor handle. Artifact verification also does
not calculate exported interface fingerprints again.

**Follow-up:** Define one complete receipt for a linked actor. The receipt must
identify the app, actor, source-state interface, and exact actor handle. The
source-state interface must include all state layouts that the actor state
uses.

Calculate each exported receipt again during artifact verification. Check its
ID, app, actor, state, and actor handle. Reject duplicate receipts. Compare
each imported receipt with a verified export from the attached app artifact.

Add tests for a changed route context, changed nested state, changed source
type, invalid exported fingerprint, missing dependency, and wrong dependency.

## Support artifact-backed app dependencies

**Area:** Compiler inputs, project configuration, and bundle builds.

**Context:** An app import now names an Argent source file. The bundle builder
compiles each source app and passes its artifact to dependent apps. A project
can also depend on a published app without its source code.

**Status:** A module import of a `.json` path loads a published app artifact
without compilation (`import "./asset/artifact.json" with id "<artifact id>";`, see
`docs/icc-semantics.md`, "Published app artifacts"). The import must pin the
artifact id; the artifact must be self-consistent and have that id. Its
declarations become a declaration-only module, and the bundle builder passes the
artifact itself to the importing app.

**Follow-up:** Let project configuration map an app import to source code or an
artifact, so that one source can build against either.

Apply all linked actor receipt checks to an artifact dependency. An artifact
dependency is linked as a leaf: its own app dependencies are not loaded.

## Reject runtime app-name collisions

**Area:** App graph validation and `argent-rt` bundle identity.

**Context:** The compiler treats app names as exact strings. The runtime
converts each app name to snake case for its bundle key. Different names such
as `FooBar` and `Foo_Bar` therefore use the same runtime key.

**Follow-up:** Use exact app names as runtime identities, or reject names that
produce the same runtime key. Report the conflict during app graph validation.
