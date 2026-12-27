//! Read linked inputs, source bindings and artifact maps for the linked gate.

use argent_validator::check::linked::{self, Actor, Dependency, Interface, Reference, Target};

use super::CompiledActors;
use crate::artifact::{ActorInterfaceArtifact, Artifact};
use crate::compiler::model::{AppCompilationContext, CovenantGroupId, StaticActorId, link::LinkedActorId};
use crate::compiler::resolve::{Binding, ResolvedName};
use crate::compiler::syntax::node::{ReferenceRole, SymbolKind};
use crate::error::{ArgentError, Result};

impl CompiledActors<'_> {
    pub(in crate::compiler::codegen) fn check_artifact_links(model: &AppCompilationContext<'_>, artifact: &Artifact) -> Result<()> {
        let expected_dependencies: Vec<_> = model.app_dependencies.iter().map(|(app, id)| dependency(app, id)).collect();
        let dependencies: Vec<_> = artifact.dependencies.iter().map(|(app, id)| dependency(app, id)).collect();
        let ids: Vec<_> = model.linked_actors.keys().collect();
        let index_of = |actor: &LinkedActorId| ids.binary_search(&actor).ok();
        let actors: Vec<_> = model
            .linked_actors
            .iter()
            .map(|(id, actor)| Actor {
                expected: interface(&actor.interface),
                reported: artifact.argent.interfaces.imports.get(&id.app).and_then(|app| app.get(&id.actor)).map(interface),
            })
            .collect();
        let import_counts: Vec<_> = artifact.argent.interfaces.imports.values().map(|app| app.len()).collect();

        let mut references = Vec::new();
        let resolution = model.resolution;
        let owners = model
            .consts
            .iter()
            .map(|&(id, _)| id)
            .chain(model.functions.iter().map(|&(id, _)| id))
            .chain(model.app_actors.iter_with_ids().map(|(id, _)| id));
        for owner in owners {
            for (&site, binding) in &resolution.bindings(owner).sites {
                if let Binding::Source(ResolvedName::AppMember(member)) = binding {
                    references.push(Reference {
                        linked_actor: index_of(&LinkedActorId::from_member(*member, resolution)),
                        actor_member: member.actor.kind() == SymbolKind::Actor,
                        value_position: resolution.nodes().node(site).reference_role == Some(ReferenceRole::Value),
                    });
                }
            }
        }
        let mut targets = Vec::new();
        for (_, entry) in model.entries_in_app_order() {
            for group in entry.groups() {
                for interaction in group.inputs().iter().chain(group.outputs()) {
                    for actor in interaction.target().static_actors() {
                        if let StaticActorId::Linked(id) = actor {
                            targets
                                .push(Target { linked_actor: index_of(id), foreign_covenant: group.id() != CovenantGroupId::Current });
                        }
                    }
                }
            }
        }
        let source = linked::Source {
            dependencies: &expected_dependencies,
            actors: &actors,
            references: &references,
            targets: &targets,
            has_contracts: model.app_actors.iter().next().is_some(),
        };
        let artifact = linked::Artifact { dependencies: &dependencies, import_counts: &import_counts };
        linked::check(&source, &artifact).map_err(|error| {
            let detail = match error {
                linked::Error::Dependencies => "artifact dependency map differs from resolved links".into(),
                linked::Error::UnlinkedActor => "source reference has no linked actor".into(),
                linked::Error::Interface(index) => {
                    let id = ids[index];
                    format!("missing or changed imported interface `{}::{}`", id.app, id.actor)
                }
                linked::Error::ImportCoverage => "unexpected imported actor or app in artifact".into(),
            };
            ArgentError::new(format!("translation validation failed: {detail}"))
        })
    }
}

fn dependency(app: &str, id: &str) -> Dependency {
    Dependency { app: app.as_bytes().to_vec(), id: id.as_bytes().to_vec() }
}

fn interface(actor: &ActorInterfaceArtifact) -> Interface {
    Interface {
        id: actor.id.as_bytes().to_vec(),
        state: actor.state.as_bytes().to_vec(),
        fingerprint: actor.fingerprint_hex.as_bytes().to_vec(),
    }
}
