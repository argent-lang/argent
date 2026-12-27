//! Artifact consistency covers internal references. Check the other
//! direction here, starting at the source declarations. The actor set used
//! for the frame proof must cover the whole selected app.
use crate::artifact::{Artifact, EntryKindArtifact};
use crate::compiler::model::AppCompilationContext;
use crate::compiler::syntax::EntryKind;
use crate::error::{ArgentError, Result};

pub(in crate::compiler::codegen) fn check(model: &AppCompilationContext<'_>, artifact: &Artifact) -> Result<()> {
    let app = &artifact.argent;
    if artifact.app != model.app_name || app.open_lineage != model.open_lineage || app.actors.len() != model.app_actors.iter().count()
    {
        return Err(ArgentError::new("translation validation failed: app, lineage or actor count differs from source"));
    }
    for (id, name) in model.app_actors.iter_with_ids() {
        let source = model.actor_by_decl(id)?;
        let target = app.actors.get(name).ok_or_else(|| ArgentError::new(format!("missing artifact actor `{name}`")))?;
        if target.entries.len() != source.entries.len() {
            return Err(ArgentError::new(format!("artifact entry count differs for `{name}`")));
        }
        // The AST gate already compared the planner's leader list with
        // the resolved consume targets of every source delegate.
        if target.leader_for != model.leader_for(id) {
            return Err(ArgentError::new(format!("artifact delegate list differs for `{name}`")));
        }
        for entry in &source.entries {
            let kind = match entry.kind {
                EntryKind::Leader => EntryKindArtifact::Leader,
                EntryKind::Delegate => EntryKindArtifact::Delegate,
            };
            if target.entry(&entry.name).map(|e| e.kind) != Some(kind) {
                return Err(ArgentError::new(format!("missing or misclassified artifact entry `{name}::{}`", entry.name)));
            }
        }
    }
    Ok(())
}

#[test]
fn the_artifact_cannot_drop_actors_or_change_roles() {
    use crate::compiler::{loader::SourceSet, model::default_route_planner};
    let source = include_str!("../../../../tests/fixtures/runtime/context_static_actor_spawn/app.ag");
    let valid = crate::compile_inline("roles.ag", source).unwrap();
    let sources = SourceSet::discover_inline("roles.ag".into(), source.to_owned()).unwrap();
    sources
        .with_resolved(|program| {
            let model = AppCompilationContext::from_resolved(&program, None, &Default::default(), &default_route_planner)?;
            check(&model, &valid)?;
            let rejects = |change: fn(&mut crate::artifact::ArgentArtifact)| {
                let mut artifact = valid.clone();
                change(&mut artifact.argent);
                assert!(check(&model, &artifact).is_err());
            };
            rejects(|app| {
                app.actors.remove("Child");
            });
            rejects(|app| app.open_lineage = true);
            rejects(|app| app.actors.get_mut("Launcher").unwrap().leader_for.clear());
            rejects(|app| app.actors.get_mut("Child").unwrap().entries.clear());
            rejects(|app| {
                app.actors.get_mut("Child").unwrap().entries.get_mut("support_launch").unwrap().kind = EntryKindArtifact::Leader
            });
            Ok(())
        })
        .unwrap();
}
