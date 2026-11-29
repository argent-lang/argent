//! Loads the verified artifact closure from a published build directory.

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

use crate::artifact::Artifact;
use crate::compiler::naming::is_identifier;
use crate::error::{ArgentError, Result};

use super::artifact::read_artifact;

#[derive(Clone, Debug)]
pub(crate) struct PublishedArtifact {
    pub(crate) root: Artifact,
    /// These artifacts are attached at runtime, not imported into the source namespace.
    pub(crate) dependencies: BTreeMap<String, Artifact>,
}

impl PublishedArtifact {
    /// Load each exact dependency in the build's flat `apps/` directory.
    pub(super) fn load(path: &Path, root: Artifact) -> Result<Self> {
        let mut dependencies = BTreeMap::<String, Artifact>::new();
        if root.dependencies.is_empty() {
            return Ok(Self { root, dependencies });
        }

        let apps = dependency_directory(path, &root.app)?;
        let mut pending = root.dependencies.iter().rev().map(|dependency| (root.app.clone(), dependency.clone())).collect::<Vec<_>>();
        while let Some((importer, dependency)) = pending.pop() {
            if dependency.app == root.app {
                return Err(ArgentError::at(path, format!("dependency `{importer}` refers back to published app `{}`", root.app)));
            }
            if let Some(existing) = dependencies.get(&dependency.app) {
                if existing.id != dependency.artifact_id {
                    return Err(ArgentError::at(
                        path,
                        format!(
                            "published dependencies require different artifacts for app `{}`: {} and {}",
                            dependency.app, existing.id, dependency.artifact_id
                        ),
                    ));
                }
                continue;
            }
            if !is_identifier(&dependency.app) {
                return Err(ArgentError::at(path, format!("invalid published dependency app name `{}`", dependency.app)));
            }

            let candidate = apps.join(&dependency.app).join("artifact.json");
            let canonical = fs::canonicalize(&candidate).map_err(|err| {
                ArgentError::at(
                    &candidate,
                    format!(
                        "cannot load published dependency `{}` of `{importer}` (expected id {}): {err}",
                        dependency.app, dependency.artifact_id
                    ),
                )
            })?;
            if !canonical.starts_with(&apps) {
                return Err(ArgentError::at(&candidate, "published dependency resolves outside its `apps` directory"));
            }
            let artifact = read_artifact(&canonical)?;
            if artifact.app != dependency.app || artifact.id != dependency.artifact_id {
                return Err(ArgentError::at(
                    &canonical,
                    format!(
                        "published dependency of `{importer}` expected app `{}` with id {}, found app `{}` with id {}",
                        dependency.app, dependency.artifact_id, artifact.app, artifact.id
                    ),
                ));
            }
            pending.extend(artifact.dependencies.iter().rev().map(|dependency| (artifact.app.clone(), dependency.clone())));
            dependencies.insert(dependency.app, artifact);
        }
        Ok(Self { root, dependencies })
    }
}

fn dependency_directory(path: &Path, app: &str) -> Result<PathBuf> {
    let parent = path.parent().ok_or_else(|| ArgentError::at(path, "published artifact has no parent directory"))?;
    let own_apps = parent.join("apps");
    let flat_parent = parent.parent().filter(|dir| {
        path.file_name().is_some_and(|name| name == "artifact.json")
            && parent.file_name().is_some_and(|name| name == app)
            && dir.file_name().is_some_and(|name| name == "apps")
    });
    // A bundle root uses its own `apps/`. A dependency selected from a flat
    // bundle instead shares that bundle's `apps/` with its siblings.
    let apps = if own_apps.try_exists().map_err(|err| ArgentError::at(&own_apps, err.to_string()))? {
        own_apps.as_path()
    } else {
        flat_parent.unwrap_or(&own_apps)
    };
    apps.canonicalize().map_err(|err| ArgentError::at(apps, format!("cannot open published dependency directory for `{app}`: {err}")))
}
