# App linking follow-ups

This file lists remaining work after the first app-linking change.

## Support artifact-backed app dependencies

**Area:** Compiler inputs, project configuration, and bundle builds.

**Context:** An app import now names an Argent source file. The bundle builder
compiles each source app and passes its artifact to dependent apps. A project
can also depend on a published app without its source code.

**Follow-up:** Let project configuration map an app import to source code or an
artifact. Compile a source dependency. Load an artifact dependency without
compilation. Pass the resulting artifact to the importing app in both cases.

Apply all linked actor receipt checks to an artifact dependency.

## Reject runtime app-name collisions

**Area:** App graph validation and `argent-rt` bundle identity.

**Context:** The compiler treats app names as exact strings. The runtime
converts each app name to snake case for its bundle key. Different names such
as `FooBar` and `Foo_Bar` therefore use the same runtime key.

**Follow-up:** Use exact app names as runtime identities, or reject names that
produce the same runtime key. Report the conflict during app graph validation.
