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
