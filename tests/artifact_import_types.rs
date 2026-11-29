use std::fs;

use argent::{CompiledAppBundle, build_file_bundle};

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
}
