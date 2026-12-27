use std::{collections::BTreeMap, fs};

use super::{AppCompilationContext, CompiledActors, SourceSet, default_route_planner};
use crate::artifact::Artifact;
use crate::compiler::{loader::plan_app_graph, model::link::LinkedDependency};

#[test]
fn linked_artifact_metadata_covers_dependencies_and_exactly_the_required_interfaces() {
    let dir = tempfile::tempdir().unwrap();
    fs::write(
        dir.path().join("remote.ag"),
        r#"
            state RemoteState { int count; }
            actor Clause owns RemoteState { entry hold() emits none { require(count >= 0); } }
            actor Value owns RemoteState { entry hold() emits none { require(count >= 1); } }
            actor Unused owns RemoteState { entry hold() emits none { require(count >= 2); } }
            app Remote { actor Clause; actor Value; actor Unused; }
        "#,
    )
    .unwrap();
    fs::write(
        dir.path().join("audit.ag"),
        r#"
            actor Auditor { entry hold() emits none { require(self.value > 0); } }
            app Audit { actor Auditor; }
        "#,
    )
    .unwrap();
    let source = dir.path().join("app.ag");
    fs::write(
        &source,
        r#"
            import "./remote.ag" as remote;
            import "./audit.ag" as audit;
            const actor_type<remote::RemoteState> EXPECTED = remote::Remote::Value;
            actor Host {
                entry check(cov_id source_id, int index)
                observes source by source_id { inputs { target: remote::Remote::Clause, } }
                emits none {
                    p2sh_input auditor = bind_input(audit::Audit::Auditor, index);
                }
            }
            app Test { actor Host; }
        "#,
    )
    .unwrap();
    let bundle = crate::build_file_bundle(&source, dir.path().join("build")).expect("linked fixture compiles");
    SourceSet::discover_file(&source)
        .unwrap()
        .with_resolved(|program| {
            let graph = plan_app_graph(program, "Test")?;
            let [dependencies @ .., primary] = graph.units() else { panic!("expected a primary app") };
            let mut origins = BTreeMap::new();
            for unit in dependencies {
                let app = &unit.source_app.app;
                let program = graph.program_for(unit);
                let dependency = AppCompilationContext::from_resolved(&program, Some(app), &BTreeMap::new(), &default_route_planner)?;
                origins.insert(app.clone(), dependency.declaration_origins);
            }
            let linked = origins
                .iter()
                .map(|(app, origins)| (app.clone(), LinkedDependency { artifact: bundle.app(app).unwrap(), origins }))
                .collect();
            let program = graph.program_for(primary);
            let model = AppCompilationContext::from_resolved(&program, Some("Test"), &linked, &default_route_planner)?;
            let artifact = bundle.primary();
            CompiledActors::check_artifact_links(&model, artifact)?;
            assert_eq!(artifact.dependencies.len(), 2);
            let imports = &artifact.argent.interfaces.imports;
            assert_eq!(imports.len(), 1);
            assert_eq!(imports["Remote"].keys().map(String::as_str).collect::<Vec<_>>(), ["Clause", "Value"]);

            let rejects = |diagnostic, edit: fn(&mut Artifact)| {
                let mut artifact = artifact.clone();
                edit(&mut artifact);
                artifact.id = artifact.computed_id_hex().unwrap();
                assert!(artifact.verify_id().is_ok());
                let error = CompiledActors::check_artifact_links(&model, &artifact).unwrap_err();
                assert!(error.to_string().contains(diagnostic), "{error}");
            };
            rejects("dependency map", |artifact| {
                artifact.dependencies.insert("Remote".into(), "00".repeat(32));
            });
            rejects("dependency map", |artifact| {
                artifact.dependencies.remove("Remote");
            });
            rejects("dependency map", |artifact| {
                artifact.dependencies.remove("Audit");
            });
            rejects("dependency map", |artifact| {
                artifact.dependencies.insert("Extra".into(), "11".repeat(32));
            });
            rejects("dependency map", |artifact| {
                let audit = artifact.dependencies["Audit"].clone();
                let remote = artifact.dependencies["Remote"].clone();
                artifact.dependencies.insert("Audit".into(), remote);
                artifact.dependencies.insert("Remote".into(), audit);
            });
            rejects("Remote::Clause", |artifact| {
                artifact.argent.interfaces.imports.clear();
            });
            rejects("Remote::Value", |artifact| {
                artifact.argent.interfaces.imports.get_mut("Remote").unwrap().remove("Value");
            });
            rejects("Remote::Clause", |artifact| {
                artifact.argent.interfaces.imports.get_mut("Remote").unwrap().get_mut("Clause").unwrap().fingerprint_hex =
                    "00".repeat(32);
            });
            rejects("Remote::Value", |artifact| {
                artifact.argent.interfaces.imports.get_mut("Remote").unwrap().get_mut("Value").unwrap().state = "Wrong".into();
            });
            rejects("Remote::Value", |artifact| {
                artifact.argent.interfaces.imports.get_mut("Remote").unwrap().get_mut("Value").unwrap().id = "Audit::Auditor".into();
            });
            rejects("Remote::Clause", |artifact| {
                let imports = artifact.argent.interfaces.imports.get_mut("Remote").unwrap();
                let clause = imports.remove("Clause").unwrap();
                let value = imports.insert("Value".into(), clause).unwrap();
                imports.insert("Clause".into(), value);
            });
            rejects("unexpected imported", |artifact| {
                let imports = artifact.argent.interfaces.imports.get_mut("Remote").unwrap();
                imports.insert("Unused".into(), imports["Clause"].clone());
            });
            rejects("unexpected imported", |artifact| {
                artifact.argent.interfaces.imports.insert("Audit".into(), BTreeMap::new());
            });
            Ok(())
        })
        .unwrap();
}
