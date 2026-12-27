//! Read authored interaction declarations, resolver facts, and their artifact entries.

use argent_validator::check::interactions::{self, Issue};

use crate::artifact::Artifact;
use crate::compiler::model::{AppCompilationContext, ConstResolver};
use crate::compiler::resolve::ResolvedDeclaration;
use crate::compiler::syntax::node::EntryId;
use crate::error::{ArgentError, Result};

use self::artifact::Emitted;
use self::source::Authored;

mod artifact;
mod source;

pub(in crate::compiler::codegen) fn check(model: &AppCompilationContext<'_>, artifact: &Artifact) -> Result<()> {
    let constants = ConstResolver::from_resolved(model.resolution, &model.types.display_names);
    for (id, name) in model.app_actors.iter_with_ids() {
        let ResolvedDeclaration::Actor(actor) = model.resolution.declaration(id) else {
            return Err(ArgentError::new(format!("missing source actor `{name}` for artifact interaction validation")));
        };
        let reported = artifact.argent.actors.get(name).ok_or_else(|| ArgentError::new(format!("missing artifact actor `{name}`")))?;
        for (index, entry) in actor.entries.iter().enumerate() {
            let target = reported
                .entry(&entry.name)
                .ok_or_else(|| ArgentError::new(format!("missing artifact entry `{name}::{}`", entry.name)))?;
            let source = Authored { model, constants: &constants, id: EntryId { actor: id, index }, entry };
            interactions::check(&source, &Emitted(target)).map_err(|issue| diagnostic(name, &entry.name, issue))?;
        }
    }
    Ok(())
}

fn diagnostic(actor: &str, entry: &str, issue: Issue) -> ArgentError {
    let section = match issue {
        Issue::Consumes => "consumes".to_string(),
        Issue::Emits => "emits".to_string(),
        Issue::ObserveCount => "observe group count".to_string(),
        Issue::Observe(index) => format!("observe group {index}"),
        Issue::SpawnCount => "spawn group count".to_string(),
        Issue::Spawn(index) => format!("spawn group {index}"),
    };
    ArgentError::new(format!("translation validation failed for `{actor}::{entry}`: artifact {section} differs from source"))
}

#[cfg(test)]
mod tests;
