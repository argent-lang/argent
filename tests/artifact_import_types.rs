use std::fs;

use argent::{CompiledAppBundle, artifact::TypeArtifact, build_file_bundle};

#[test]
fn a_published_type_is_distinct_from_the_original_source_type() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::write(dir.join("shared.ag"), "state SharedState { int amount; }").unwrap();
    fs::write(
        dir.join("middle.ag"),
        r#"
        import "./shared.ag" as shared;
        actor Middle owns shared::SharedState {
            entry hold() emits none { require(amount >= 0); }
        }
        app MiddleApp { actor Middle; }
        "#,
    )
    .unwrap();
    let middle = build_file_bundle(dir.join("middle.ag"), dir.join("published")).unwrap();
    let build = |upstream, ty| {
        let path = dir.join("root.ag");
        fs::write(
            &path,
            format!(
                r#"
                {upstream}
                import "./shared.ag" as shared;
                state RootState {{ cov_id middle_id; }}
                actor Root owns RootState {{
                    entry check(shared::SharedState original)
                    observes remote by self.middle_id {{ inputs {{ src: middle::MiddleApp::Middle, }} }}
                    emits none {{
                        {ty} current = state(remote.inputs.src);
                        require(current.amount == original.amount);
                    }}
                }}
                app RootApp {{ actor Root; }}
                "#,
            ),
        )
        .unwrap();
        build_file_bundle(path, dir.join("build"))
    };
    let source = build(r#"import "./middle.ag" as middle;"#, "shared::SharedState").unwrap();
    let pin = format!(r#"import "./published/artifact.json" with id "{}" as middle;"#, middle.primary().id);
    assert!(build(&pin, "shared::SharedState").is_err(), "the published type does not unify with the source declaration");
    let published = build(&pin, "middle::SharedState").unwrap();

    let shared_types =
        |bundle: &CompiledAppBundle| bundle.primary().argent.states.iter().filter(|state| state.name.ends_with("SharedState")).count();
    assert_eq!(shared_types(&source), 1);
    assert_eq!(shared_types(&published), 2);
    assert_eq!(published.primary().dependencies, source.primary().dependencies);
    assert_ne!(published.primary().id, source.primary().id);

    // The renamed struct is a user entry argument, not just a local.
    let source_abi = &source.primary().sil_abi;
    let published_abi = &published.primary().sil_abi;
    let source_root = source_abi.contract("Root").unwrap();
    let published_root = published_abi.contract("Root").unwrap();
    let source_entry = source_root.entry("check").unwrap();
    let published_entry = published_root.entry("check").unwrap();
    let (source_arg, published_arg) = (&source_entry.params[0], &published_entry.params[0]);
    assert_eq!([source_arg.name.as_str(), published_arg.name.as_str()], ["original", "original"]);
    let (TypeArtifact::Struct { name: source_name }, TypeArtifact::Struct { name: published_name }) =
        (&source_arg.ty, &published_arg.ty)
    else {
        panic!("both builds must pass a struct as the first entry argument");
    };
    // The names differ, but both arguments encode the same fields in the same
    // order. Sil derives dispatch from the field types, not the struct name,
    // so this nominal split must not change the compiled contract.
    assert_ne!(source_name, published_name);
    assert_eq!(source_abi.structs[source_name].fields, published_abi.structs[published_name].fields);
    assert_eq!(source_entry.params[1..], published_entry.params[1..]);
    assert_eq!(source_entry.dispatch_tag, published_entry.dispatch_tag);
    assert_eq!(source_root.runtime_state, published_root.runtime_state);
    assert_eq!(source_root.compiled, published_root.compiled);
}
