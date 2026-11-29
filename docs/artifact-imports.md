# Published app imports

Use a published Argent app artifact when you want to link to a known actor
without compiling the app from source.

```rust
import "./published/middle/artifact.json" with id "<artifact id>" as middle;
```

The ID must match the artifact at that path. Use an ID from a build or a
publisher you trust. `as middle` is optional. It sets the local module name;
it does not change the app name or ID. A source import has no `with id`
clause.

## Use a published actor

Reference the actor through its app. Use the types from the artifact when you
pass values to or from the actor.

```rust
import "./published/middle/artifact.json" with id "<artifact id>" as middle;

state RootState { cov_id middle_id; }

actor Root owns RootState {
    entry check()
    observes remote by self.middle_id {
        inputs { src: middle::MiddleApp::Middle, }
    }
    emits none {
        middle::SharedState current = state(remote.inputs.src);
        require(current.amount > 0);
    }
}

app RootApp { actor Root; }
```

Suppose Middle's source imports `SharedState` from `shared.ag`. When Root and
Middle build from source, they can both import that file and use the same
type. They do not need an artifact for the shared module.

A published artifact records its types, but not their original declaration
identities. If Root imports Middle's artifact and `shared.ag` as `shared`,
`middle::SharedState` and `shared::SharedState` are different types, even though
their fields match. If Root uses both, its artifact records them under distinct
names and can have a different ID from the all-source build.

An artifact exposes actor enums for its own actors, not enums from its
dependencies. To use a local enum from an older artifact with dependencies,
you may need to rebuild the app. Older compilers could store local module
aliases in variant names, which the importer cannot always resolve.

## Include the dependency bundle

If the app has dependencies, publish `artifact.json` and its `apps/`
directory. `argentc build` writes dependency artifacts in this layout:

```text
published/middle/
  artifact.json
  apps/LeafApp/artifact.json
```

If Middle depends on Leaf, Middle's artifact records Leaf's app name and
artifact ID. The compiler follows those records and checks each dependency
against its recorded ID. A missing or mismatched dependency is a build error.
The runtime bundle includes Leaf, but Root's artifact still lists Middle as
its direct dependency.

Loading Middle does not put Leaf's module names in scope. To use Leaf's actors
or types, import Leaf explicitly. If Middle's artifact records a copy of a
state type from Leaf, that copy belongs to Middle's namespace; it is not the
type from a direct import of Leaf.

You can also import an artifact from another bundle's `apps/` directory. If it
does not have its own `apps/` directory, its dependencies are read from the
same directory as the other apps in that bundle.
