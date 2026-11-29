use std::{fs, path::Path};

use argent::{CompiledAppBundle, artifact::Artifact, build_file_bundle};

fn write_artifact(path: &Path, artifact: &mut Artifact) {
    artifact.id = artifact.computed_id_hex().expect("legacy artifact ID computes");
    fs::write(path, serde_json::to_vec(artifact).unwrap()).unwrap();
}

fn build_consumer(dir: &Path, path: &str, artifact: &Artifact, actor: &str, body: &str) -> argent::Result<CompiledAppBundle> {
    let source = dir.join("consumer.ag");
    fs::write(
        &source,
        format!(
            r#"
            import "{path}" with id "{}" as published;
            state ConsumerState {{ int marker; }}
            actor Consumer owns ConsumerState {{
                entry check(cov_id upstream)
                observes remote by upstream {{ inputs {{ prev: published::{}::{actor}, }} }}
                emits none {{ {body} }}
            }}
            app ConsumerApp {{ actor Consumer; }}
            "#,
            artifact.id, artifact.app
        ),
    )
    .unwrap();
    build_file_bundle(source, dir.join("consumer"))
}

#[test]
fn published_leaf_resolves_legacy_qualified_enum_variants() {
    let workspace = tempfile::tempdir().unwrap();
    let dir = workspace.path();
    fs::write(
        dir.join("actors.ag"),
        r#"
        state S { int amount; }
        actor Left owns S { entry hold() emits none { require(amount >= 0); } }
        actor Right owns S { entry hold() emits none { require(amount >= 1); } }
        "#,
    )
    .unwrap();
    fs::write(
        dir.join("leaf.ag"),
        r#"
        import "./actors.ag" as members;
        actor enum Kind { members::Right; members::Left; }
        app LeafApp { actor members::Left; actor members::Right; }
        "#,
    )
    .unwrap();
    let bundle = build_file_bundle(dir.join("leaf.ag"), dir.join("published")).unwrap();
    let mut published = bundle.primary().clone();
    let body = "require(published::Kind::Left == 1);";
    assert_eq!(published.argent.actor_enums[0].variants, ["Right", "Left"], "variant order is preserved without source aliases");
    let canonical = build_consumer(dir, "./published/artifact.json", &published, "Left", body).unwrap();
    assert_eq!(canonical.primary().argent.actor_enums[0].variants, ["LeafApp::Right", "LeafApp::Left"]);

    // Older compilers stored the module-qualified source spellings.
    published.argent.actor_enums[0].variants = vec!["members::Right".into(), "members::Left".into()];
    write_artifact(&dir.join("published/legacy.json"), &mut published);
    let legacy = build_consumer(dir, "./published/legacy.json", &published, "Left", body).unwrap();
    assert_eq!(legacy.primary().sil_abi, canonical.primary().sil_abi);
    assert_eq!(legacy.primary().argent.actor_enums[0].variants, ["LeafApp::Right", "LeafApp::Left"]);
    assert_eq!(legacy.app("LeafApp").unwrap(), &published, "the pinned artifact keeps its original spellings and ID");
}

#[test]
fn published_nonleaf_only_exposes_its_own_enum_members() {
    let workspace = tempfile::tempdir().unwrap();
    let dir = workspace.path();
    fs::write(dir.join("state.ag"), "state S { int amount; }").unwrap();
    fs::write(
        dir.join("leaf.ag"),
        r#"
        import "./state.ag";
        actor Left owns S { entry hold() emits none { require(amount >= 2); } }
        actor Right owns S { entry hold() emits none { require(amount >= 3); } }
        actor enum ExternalKind { Right; Left; }
        app LeafApp { actor Left; actor Right; }
        "#,
    )
    .unwrap();
    fs::write(
        dir.join("actors.ag"),
        r#"
        import "./state.ag";
        actor Left owns S { entry hold() emits none { require(amount >= 0); } }
        actor Right owns S { entry hold() emits none { require(amount >= 1); } }
        "#,
    )
    .unwrap();
    fs::write(
        dir.join("middle.ag"),
        r#"
        import "./actors.ag" as LeafApp;
        import "./leaf.ag" as upstream;
        actor enum LocalKind { LeafApp::Right; LeafApp::Left; }
        state MiddleState { int amount; }
        actor Middle owns MiddleState {
            entry check(cov_id upstream)
            observes remote by upstream { inputs { prev: upstream::LeafApp::Left, } }
            emits none { require(remote.inputs.prev.amount >= 0); }
        }
        app MiddleApp { actor Middle; actor LeafApp::Left; actor LeafApp::Right; }
        "#,
    )
    .unwrap();
    let bundle = build_file_bundle(dir.join("middle.ag"), dir.join("published")).unwrap();
    let mut published = bundle.primary().clone();
    let [foreign, local] = published.argent.actor_enums.as_slice() else { panic!("expected a linked and a local enum") };
    assert_eq!(foreign.name, "ExternalKind");
    assert_eq!(foreign.variants, ["LeafApp::Right", "LeafApp::Left"]);
    assert_eq!(local.name, "LocalKind");
    assert_eq!(local.variants, ["Right", "Left"]);
    assert_eq!(foreign.state, local.state, "shared state and member names must not confuse enum ownership");

    let path = "./published/artifact.json";
    let local_body = "require(published::LocalKind::Left == 1);";
    let build = build_consumer(dir, path, &published, "Middle", local_body).unwrap();
    assert!(build.app("LeafApp").is_some(), "the dependency is attached without becoming a source namespace");
    assert_eq!(build.app("MiddleApp").unwrap(), &published);
    let [linked] = build.primary().argent.actor_enums.as_slice() else {
        panic!("a binary dependency must not re-export linked enums")
    };
    assert_eq!(linked.name, "LocalKind", "skipping the linked enum must not shift the declared enum's origin");
    assert_eq!(linked.variants, ["MiddleApp::Right", "MiddleApp::Left"]);
    let foreign_body = "require(published::ExternalKind::Left == 1);";
    let err = build_consumer(dir, path, &published, "Middle", foreign_body).unwrap_err().to_string();
    assert!(err.contains("unresolved qualified reference `published::ExternalKind::Left`"), "{err}");

    // These legacy variants are indistinguishable from linked references.
    published.argent.actor_enums[1].variants = vec!["LeafApp::Right".into(), "LeafApp::Left".into()];
    let legacy_path = "./published/legacy.json";
    write_artifact(&dir.join(legacy_path), &mut published);
    let build = build_consumer(dir, legacy_path, &published, "Middle", "require(true);").unwrap();
    assert_eq!(build.app("MiddleApp").unwrap(), &published);
    let err = build_consumer(dir, legacy_path, &published, "Middle", local_body).unwrap_err().to_string();
    assert!(err.contains("unresolved qualified reference `published::LocalKind::Left`"), "{err}");
}

#[test]
fn source_link_keeps_enum_members_that_are_selected_locally() {
    let workspace = tempfile::tempdir().unwrap();
    let dir = workspace.path();
    fs::write(
        dir.join("shared.ag"),
        r#"
        state S { int amount; }
        actor Left owns S { entry hold() emits none { require(amount >= 0); } }
        actor Right owns S { entry hold() emits none { require(amount >= 1); } }
        actor enum Kind { Right; Left; }
        app LeafApp { actor Left; actor Right; }
        "#,
    )
    .unwrap();
    fs::write(
        dir.join("root.ag"),
        r#"
        import "./shared.ag";
        state ConsumerState { int marker; }
        actor Consumer owns ConsumerState {
            entry check(cov_id upstream)
            observes remote by upstream { inputs { prev: LeafApp::Left, } }
            emits none {}
        }
        app ConsumerApp { actor Consumer; actor Left; actor Right; }
        "#,
    )
    .unwrap();
    let bundle = build_file_bundle(dir.join("root.ag"), dir.join("consumer")).unwrap();
    let [kind] = bundle.primary().argent.actor_enums.as_slice() else { panic!("one enum shared by the apps") };
    assert_eq!(kind.name, "Kind");
    assert_eq!(kind.variants, ["Right", "Left"]);
}
