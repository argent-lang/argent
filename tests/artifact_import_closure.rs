use std::{fs, path::Path};

use argent::{CompiledAppBundle, build_file_bundle, builder::TxBuilder};

const LEAF: &str = r#"
state LeafState { int count; }
actor Leaf owns LeafState {
    entry hold() emits none { require(count >= 0); }
}
app LeafApp { actor Leaf; }
"#;

const MIDDLE: &str = r#"
import "./leaf.ag";
state MiddleState { int count; }
actor Middle owns MiddleState {
    entry update(cov_id leaf_id)
    observes leaf by leaf_id { inputs { previous: LeafApp::Leaf, } }
    emits none { require(leaf.inputs.previous.count >= 0); }
}
app MiddleApp { actor Middle; }
"#;

const ROOT: &str = r#"
state RootState { int count; }
actor Root owns RootState {
    entry update(cov_id middle_id)
    observes middle by middle_id { inputs { previous: MiddleApp::Middle, } }
    emits none { require(middle.inputs.previous.count >= 0); }
}
app RootApp { actor Root; }
"#;

fn publish(dir: &Path) -> CompiledAppBundle {
    fs::write(dir.join("leaf.ag"), LEAF).unwrap();
    fs::write(dir.join("middle.ag"), MIDDLE).unwrap();
    build_file_bundle(dir.join("middle.ag"), dir.join("published")).expect("publish middle with its leaf dependency")
}

fn pin_middle(dir: &Path, artifact: &str, id: &str) {
    fs::write(dir.join("root.ag"), format!("import \"{artifact}\" with id \"{id}\";\n{ROOT}")).unwrap();
}

#[test]
fn pinned_publications_attach_the_same_closure_as_source() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    let published = publish(dir);
    fs::write(dir.join("root.ag"), format!("import \"./middle.ag\";\n{ROOT}")).unwrap();
    let from_source = build_file_bundle(dir.join("root.ag"), dir.join("source")).expect("build complete source graph");
    fs::remove_file(dir.join("leaf.ag")).unwrap();
    fs::remove_file(dir.join("middle.ag")).unwrap();

    // Both a standalone publication and a member of a flat bundle work.
    for path in ["./published/artifact.json", "./source/apps/MiddleApp/artifact.json"] {
        pin_middle(dir, path, &published.primary().id);
        let out = dir.join("pinned");
        let from_pin = build_file_bundle(dir.join("root.ag"), &out).expect("build with source-free dependencies");
        let ids = |bundle: &CompiledAppBundle| {
            bundle.apps().map(|(app, artifact)| (app.to_string(), artifact.id.clone())).collect::<Vec<_>>()
        };
        assert_eq!(ids(&from_pin), ids(&from_source));
        assert_eq!(from_pin.primary().dependencies, from_source.primary().dependencies);
        assert_eq!(from_pin.primary().dependencies.len(), 1, "LeafApp is not a direct dependency of RootApp");
        assert!(out.join("apps/LeafApp/artifact.json").is_file());
        assert!(!out.join("apps/LeafApp/sil").exists(), "published dependencies are not recompiled");
        let runtime = from_pin.runtime_bundle().expect("attach all dependencies");
        TxBuilder::from_bundle(&runtime).expect("runtime accepts the complete published closure");
    }
}

#[test]
fn pinned_publication_checks_dependency_files_before_writing_output() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    let published = publish(dir);
    pin_middle(dir, "./published/artifact.json", &published.primary().id);
    let source = dir.join("root.ag");
    let out = dir.join("out");
    let leaf_path = dir.join("published/apps/LeafApp/artifact.json");
    let leaf_id = &published.app("LeafApp").unwrap().id;

    fs::remove_file(&leaf_path).unwrap();
    let missing = build_file_bundle(&source, &out).expect_err("missing dependency must fail at build time").to_string();
    assert!(missing.contains("cannot load published dependency `LeafApp` of `MiddleApp`") && missing.contains(leaf_id), "{missing}");
    assert!(!out.exists());

    fs::write(dir.join("other.ag"), LEAF.replace("count >= 0", "count > 0")).unwrap();
    let other = build_file_bundle(dir.join("other.ag"), dir.join("other")).unwrap();
    fs::copy(dir.join("other/artifact.json"), &leaf_path).unwrap();
    let wrong = build_file_bundle(source, &out).expect_err("a valid artifact with another id is not the dependency").to_string();
    assert!(wrong.contains("expected app `LeafApp`") && wrong.contains(leaf_id) && wrong.contains(&other.primary().id), "{wrong}");
    assert!(!out.exists());
}

#[test]
fn a_source_dependency_must_match_the_same_app_in_a_pinned_closure() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    let published = publish(dir);
    let root = dir.join("root.ag");
    fs::write(
        &root,
        format!(
            r#"
import "./published/artifact.json" with id "{}" as pinned;
import "./leaf.ag" as source;

state RootState {{ int count; }}
actor Root owns RootState {{
    entry update(cov_id middle_id, cov_id leaf_id)
    observes middle by middle_id {{ inputs {{ previous: pinned::MiddleApp::Middle, }} }}
    observes leaf by leaf_id {{ inputs {{ previous: source::LeafApp::Leaf, }} }}
    emits none {{ require(middle.inputs.previous.count >= leaf.inputs.previous.count); }}
}}
app RootApp {{ actor Root; }}
"#,
            published.primary().id,
        ),
    )
    .unwrap();

    let out = dir.join("out");
    let bundle = build_file_bundle(&root, &out).expect("matching source and published dependencies share one app");
    assert_eq!(bundle.apps().map(|(app, _)| app).collect::<Vec<_>>(), ["LeafApp", "MiddleApp", "RootApp"]);
    let expected = &published.app("LeafApp").unwrap().id;
    assert_eq!(&bundle.app("LeafApp").unwrap().id, expected);
    assert!(out.join("apps/LeafApp/sil/Leaf.sil").is_file(), "the direct source dependency is compiled");
    let runtime = bundle.runtime_bundle().unwrap();
    TxBuilder::from_bundle(&runtime).expect("the reconciled graph is a usable runtime bundle");

    let leaf = dir.join("leaf.ag");
    fs::write(&leaf, LEAF.replace("count >= 0", "count > 0")).unwrap();
    let changed = build_file_bundle(&leaf, dir.join("changed")).expect("the changed source app still compiles");
    assert_ne!(&changed.primary().id, expected);
    let err = build_file_bundle(&root, dir.join("conflicting"))
        .expect_err("different versions of LeafApp cannot share a bundle")
        .to_string();
    assert!(err.contains("dependency graph selects different artifacts for app `LeafApp`"), "{err}");
    assert!(err.contains(expected) && err.contains(&changed.primary().id), "{err}");
}
