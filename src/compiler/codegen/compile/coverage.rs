//! Borrow the selected source declarations and emitted artifact for the
//! source-to-artifact coverage check.

use argent_validator::ast::Kind;
use argent_validator::check::{App, coverage};

use super::validator::reader::Reader;
use crate::artifact::{ActorArtifact, Artifact, EntryKindArtifact};
use crate::compiler::model::AppCompilationContext;
use crate::error::{ArgentError, Result};

struct Emitted<'a>(&'a Artifact);

impl coverage::Artifact for Emitted<'_> {
    type Actor = ActorArtifact;

    fn app(&self) -> App<'_> {
        App { name: self.0.app.as_bytes(), open_lineage: self.0.argent.open_lineage, actor_count: self.0.argent.actors.len() }
    }

    fn actor(&self, name: &str) -> Option<&ActorArtifact> {
        self.0.argent.actors.get(name)
    }

    fn entries_len(&self, actor: &ActorArtifact) -> usize {
        actor.entries.len()
    }

    fn entry_kind(&self, actor: &ActorArtifact, name: &[u8]) -> Option<Kind> {
        Some(match actor.entry(str::from_utf8(name).ok()?)?.kind {
            EntryKindArtifact::Leader => Kind::Leader,
            EntryKindArtifact::Delegate => Kind::Delegate,
        })
    }

    fn delegate<'a>(&self, actor: &'a ActorArtifact, index: usize) -> Option<(&'a [u8], &'a [u8])> {
        let entry = actor.leader_for.get(index)?;
        Some((entry.actor.as_bytes(), entry.entry.as_bytes()))
    }
}

pub(in crate::compiler::codegen) fn check(model: &AppCompilationContext<'_>, artifact: &Artifact) -> Result<()> {
    coverage::check(&Reader::default(), model, &Emitted(artifact)).map_err(|error| match error {
        coverage::Error::Lookup(error) => error,
        coverage::Error::App => ArgentError::new("translation validation failed: app, lineage or actor count differs from source"),
        coverage::Error::MissingActor(name) => ArgentError::new(format!("missing artifact actor `{name}`")),
        coverage::Error::EntryCount(name) => ArgentError::new(format!("artifact entry count differs for `{name}`")),
        coverage::Error::DelegateList(name) => ArgentError::new(format!("artifact delegate list differs for `{name}`")),
        coverage::Error::Entry(name, entry) => {
            ArgentError::new(format!("missing or misclassified artifact entry `{name}::{}`", String::from_utf8_lossy(entry)))
        }
    })
}

#[cfg(test)]
mod tests {
    use super::{AppCompilationContext, EntryKindArtifact, check};
    use crate::compiler::{loader::SourceSet, model::default_route_planner};

    #[test]
    fn the_artifact_cannot_drop_actors_or_change_roles() {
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
}
