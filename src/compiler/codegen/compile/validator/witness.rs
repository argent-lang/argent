//! Read resolved witness slots, bound uses, and artifact recipe references.

use std::collections::BTreeMap;

use argent_validator::check::witness::{
    self, ActorSite, Component, Entry, Hidden, Metadata, Purpose, Recipe, Role, Side, Site, Slot, Subject,
};

use super::CompiledActors;
use crate::artifact::{
    Artifact, HiddenParamPurposeArtifact as ArtifactPurpose, HiddenParamSubjectArtifact as ArtifactSubject, HiddenParamUsage,
    ObservedActorSideArtifact as ArtifactSide,
};
use crate::compiler::codegen::sil::{hidden_actor_suffix, witness_role_name};
use crate::compiler::model::{
    ActorTypeSourceWitnessProvider, AppCompilationContext, BoundRouteActor, CovenantGroupId, EntryModel, InteractionId,
    InteractionSource, ObservedActorSide, ObservedActorWitnessSpec, ResolvedSuccessor, SpawnActorWitnessSpec, StaticActorId,
    WitnessComponent, WitnessPlan, WitnessRole, clause_actor_type_ref, observed_is_dynamic_binding,
};
use crate::error::{ArgentError, Result};

type RecipeIndices<'a> = BTreeMap<&'a str, usize>;

impl CompiledActors<'_> {
    pub(in crate::compiler::codegen) fn check_artifact_witnesses(
        model: &AppCompilationContext<'_>,
        artifact: &Artifact,
    ) -> Result<()> {
        let artifact_recipes = &artifact.argent.template_plan.witness_recipes;
        let indices = artifact_recipes.keys().enumerate().map(|(index, id)| (id.as_str(), index)).collect();
        let recipes = artifact_recipes
            .values()
            .map(|recipe| Recipe {
                metadata: metadata(&recipe.param, &recipe.subject, recipe.purpose, recipe.route_proof_id.as_deref()),
                template_receipt: recipe.template_id.as_deref().map(bytes),
            })
            .collect::<Vec<_>>();
        let mut entries = Vec::new();
        let mut names = Vec::new();
        for (actor, entry) in model.entries_in_app_order() {
            entries.push(read_entry(model, entry, artifact, &indices)?);
            names.push((actor.name.as_str(), entry.source().name.as_str()));
        }
        witness::check(&entries, &recipes).map_err(|error| match error {
            witness::Error::Entry(index) => rejected(names[index].0, names[index].1),
            witness::Error::UnusedRecipe(index) => {
                let id = artifact_recipes.keys().nth(index).expect("validator recipe index");
                ArgentError::new(format!("translation validation failed: unused witness recipe `{id}`"))
            }
        })
    }
}

fn rejected(actor: &str, entry: &str) -> ArgentError {
    ArgentError::new(format!("translation validation failed for `{actor}::{entry}`: hidden witness metadata differs from entry use"))
}

fn read_entry(
    model: &AppCompilationContext<'_>,
    entry: &EntryModel<'_>,
    artifact: &Artifact,
    indices: &RecipeIndices<'_>,
) -> Result<Entry> {
    let actor = &model.actor_by_decl(entry.id.actor)?.name;
    let name = &entry.source().name;
    let projected = artifact.actor(actor).and_then(|actor| actor.entry(name)).ok_or_else(|| rejected(actor, name))?;
    let plan = model.witness_plan_by_id(entry.id)?;
    let slots = plan.roles.iter().map(|&role| read_slot(model, entry, plan, role)).collect::<Result<_>>()?;
    let hidden = projected
        .hidden_params
        .iter()
        .map(|parameter| Hidden {
            metadata: metadata(&parameter.name, &parameter.subject, parameter.purpose, parameter.route_proof_id.as_deref()),
            current_outputs_only: parameter.usage == HiddenParamUsage::CurrentOutputsOnly,
            recipe: indices.get(parameter.recipe_id.as_str()).copied(),
        })
        .collect();
    Ok(Entry { owner: bytes(actor), sites: read_sites(model, entry)?, slots, hidden })
}

fn read_sites(model: &AppCompilationContext<'_>, entry: &EntryModel<'_>) -> Result<Vec<ActorSite>> {
    let mut sites = Vec::new();
    for group in entry.groups() {
        let current = group.id() == CovenantGroupId::Current;
        for input in group.inputs() {
            for target in input.target().static_actors() {
                sites.push(ActorSite {
                    actor: model.static_actor_reference(target)?.into_bytes(),
                    site: Site::Input {
                        current,
                        fixed: model.fixed_current_target(entry.id.actor, target).is_some(),
                        minimum: input.cardinality().range_bounds().map(|(min, _)| min),
                    },
                });
            }
        }
        for output in group.outputs() {
            for target in output.target().static_actors() {
                sites.push(ActorSite {
                    actor: model.static_actor_reference(target)?.into_bytes(),
                    site: Site::DeclaredOutput { current },
                });
            }
        }
    }
    for route in entry.routes() {
        let ResolvedSuccessor::Constructed { bound: Some(bound), .. } = &route.successor else { continue };
        let BoundRouteActor::Fixed(target) = bound.actor_target else { continue };
        let Some(actor) = model.app_actors.name(target) else { continue };
        let target = StaticActorId::InApp(target);
        sites.push(ActorSite {
            actor: bytes(actor),
            site: Site::Route {
                current: entry.route_output(route.id).is_some_and(|(group, _)| group == CovenantGroupId::Current),
                fixed: model.fixed_current_target(entry.id.actor, &target).is_some(),
            },
        });
    }
    Ok(sites)
}

fn read_slot(model: &AppCompilationContext<'_>, entry: &EntryModel<'_>, plan: &WitnessPlan, role: WitnessRole) -> Result<Slot> {
    let (subject, kind) = match role {
        WitnessRole::Template { index, component: part } => {
            let spec = &plan.templates[index];
            let actor = model.static_actor_reference(&spec.id)?;
            let template_receipt = match spec.id {
                StaticActorId::InApp(_) => Some(format!("template/{}", hidden_actor_suffix(&actor)).into_bytes()),
                StaticActorId::Linked(_) => None,
            };
            let input = model.input_plan_by_id(entry.id)?;
            let lowering = model.state_lowering_by_id(entry.id.actor)?;
            let authenticated_input =
                lowering.target_for_actor(&spec.id).is_some_and(|target| input.first_authenticated_template(target.id()).is_some());
            (
                Subject::Actor(actor.into_bytes()),
                Role::StaticTemplate { component: component(part), authenticated_input, template_receipt },
            )
        }
        WitnessRole::Selector { index, component: part } => (
            Subject::Selector(bytes(&plan.selectors[index].name)),
            Role::Template { component: component(part), dynamic_binding: false },
        ),
        WitnessRole::Observed { index, component: part } => {
            let (subject, dynamic_binding) = observed(model, entry, &plan.observed_actors[index])?;
            (subject, Role::Template { component: component(part), dynamic_binding })
        }
        WitnessRole::SpawnIndex { index } => {
            let (subject, ranged) = spawn(model, entry, &plan.spawn_outputs[index])?;
            (subject, Role::SpawnIndex { ranged })
        }
        WitnessRole::ActorType { index, component: part } => {
            let subject = match &plan.actor_type_source_templates[index].provider {
                ActorTypeSourceWitnessProvider::Observed(spec) => observed(model, entry, spec)?.0,
                ActorTypeSourceWitnessProvider::Spawn(spec) => spawn(model, entry, spec)?.0,
            };
            (subject, Role::Template { component: component(part), dynamic_binding: false })
        }
        WitnessRole::RouteFamily { index } => (Subject::Family(bytes(&plan.families[index].family_id)), Role::FamilyTable),
        WitnessRole::StateExpansion { index } => {
            let spec = &plan.state_expansions[index];
            (
                Subject::Expansion { state: bytes(&spec.state), field: bytes(&spec.field), memory: bytes(&spec.memory_state) },
                Role::ExpansionPreimage,
            )
        }
        WitnessRole::ObservedOutputField { index } => {
            let spec = &plan.observed_output_fields[index];
            (
                Subject::OutputField {
                    observe: bytes(&spec.observe),
                    handle: bytes(&spec.handle),
                    state: bytes(&spec.state),
                    field: bytes(&spec.field),
                },
                Role::OutputField,
            )
        }
    };
    Ok(Slot { name: witness_role_name(plan, role).into_bytes(), subject, role: kind })
}

fn component(component: WitnessComponent) -> Component {
    match component {
        WitnessComponent::Prefix => Component::Prefix,
        WitnessComponent::Suffix => Component::Suffix,
        WitnessComponent::TemplateHash => Component::Hash,
    }
}

fn observed(model: &AppCompilationContext<'_>, entry: &EntryModel<'_>, spec: &ObservedActorWitnessSpec) -> Result<(Subject, bool)> {
    let missing = || ArgentError::new("translation validation failed: missing observed witness provider");
    let declaration = entry.source();
    let observe = declaration.observes.iter().find(|observe| observe.name == spec.observe).ok_or_else(missing)?;
    let (side, providers) = match spec.side {
        ObservedActorSide::Input => (Side::Input, &observe.inputs),
        ObservedActorSide::Output => (Side::Output, &observe.outputs),
    };
    let provider = providers.iter().find(|provider| provider.name == spec.handle).ok_or_else(missing)?;
    let dynamic_binding = observed_is_dynamic_binding(entry.id, observe, provider, model)?;
    let source = if dynamic_binding {
        None
    } else {
        let id = entry.observed_interaction_id(observe, provider)?;
        let actor = model.actor_by_decl(entry.id.actor)?;
        clause_actor_type_ref(entry.id, id, &provider.actor, actor, declaration, model)?
    };
    let actor = source.map_or_else(|| bytes(&provider.actor), |source| source.artifact_reference().into_bytes());
    Ok((Subject::Observed { observe: bytes(&observe.name), side, handle: bytes(&provider.name), actor }, dynamic_binding))
}

fn spawn(model: &AppCompilationContext<'_>, entry: &EntryModel<'_>, spec: &SpawnActorWitnessSpec) -> Result<(Subject, bool)> {
    let missing = || ArgentError::new("translation validation failed: missing spawn witness provider");
    let InteractionId::SpawnedOutput { spawn, output } = spec.id else { return Err(missing()) };
    let group = entry.group(CovenantGroupId::Genesis(spawn)).ok_or_else(missing)?;
    let spawn = group.spawn().ok_or_else(missing)?;
    let interaction = group.outputs().get(output).ok_or_else(missing)?;
    let InteractionSource::SpawnOutput(provider) = interaction.source() else { return Err(missing()) };
    let source = if interaction.target().is_source() {
        let actor = model.actor_by_decl(entry.id.actor)?;
        clause_actor_type_ref(entry.id, spec.id, &provider.actor, actor, entry.source(), model)?
    } else {
        None
    };
    let actor = match source {
        Some(source) => source.artifact_reference(),
        None => interaction.target().artifact_references(model)?.into_iter().next().ok_or_else(missing)?,
    };
    Ok((
        Subject::Spawn { spawn: bytes(&spawn.name), handle: bytes(&provider.name), actor: actor.into_bytes() },
        interaction.cardinality().is_range(),
    ))
}

fn metadata(name: &str, subject: &ArtifactSubject, purpose: ArtifactPurpose, route_proof: Option<&str>) -> Metadata {
    let subject = match subject {
        ArtifactSubject::Actor { actor } => Subject::Actor(bytes(actor)),
        ArtifactSubject::TemplateSelector { selector } => Subject::Selector(bytes(selector)),
        ArtifactSubject::RouteFamily { family_id } => Subject::Family(bytes(family_id)),
        ArtifactSubject::ObservedActor { observe, side, handle, actor } => {
            let side = match side {
                ArtifactSide::Input => Side::Input,
                ArtifactSide::Output => Side::Output,
            };
            Subject::Observed { observe: bytes(observe), side, handle: bytes(handle), actor: bytes(actor) }
        }
        ArtifactSubject::SpawnActor { spawn, handle, actor } => {
            Subject::Spawn { spawn: bytes(spawn), handle: bytes(handle), actor: bytes(actor) }
        }
        ArtifactSubject::StateExpansion { state, field, memory_state } => {
            Subject::Expansion { state: bytes(state), field: bytes(field), memory: bytes(memory_state) }
        }
        ArtifactSubject::ObservedOutputField { observe, handle, state, field } => {
            Subject::OutputField { observe: bytes(observe), handle: bytes(handle), state: bytes(state), field: bytes(field) }
        }
    };
    let purpose = match purpose {
        ArtifactPurpose::TemplatePrefixBytes => Purpose::PrefixBytes,
        ArtifactPurpose::TemplateSuffixBytes => Purpose::SuffixBytes,
        ArtifactPurpose::TemplatePrefixLen => Purpose::PrefixLength,
        ArtifactPurpose::TemplateSuffixLen => Purpose::SuffixLength,
        ArtifactPurpose::TemplateHash => Purpose::TemplateHash,
        ArtifactPurpose::SpawnOutputIndex => Purpose::SpawnIndex,
        ArtifactPurpose::SpawnOutputIndices => Purpose::SpawnIndices,
        ArtifactPurpose::RouteFamilyTable => Purpose::FamilyTable,
        ArtifactPurpose::StateExpansionPreimage => Purpose::ExpansionPreimage,
        ArtifactPurpose::ObservedOutputFieldValue => Purpose::OutputFieldValue,
        ArtifactPurpose::RouteTemplateLeaf => Purpose::TemplateLeaf,
        ArtifactPurpose::RouteTemplateProof => Purpose::TemplateProof,
        ArtifactPurpose::RouteFamilyProof => Purpose::FamilyProof,
    };
    Metadata { name: bytes(name), subject, purpose, route_proof: route_proof.map(bytes) }
}

fn bytes(name: &str) -> Vec<u8> {
    name.as_bytes().to_vec()
}
