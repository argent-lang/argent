use argent_validator::check::prelude::{
    Alias, Family, Imported, Opening, RouteActor, RouteLeaf, RouteName, Slot, Target, Template, TemplatePlan,
};

use crate::compiler::codegen::sil::{
    ImportedTemplateSpec, current_template_length_const_name, fixed_actor_spk_const_name, fixed_actor_spk_name,
    hidden_imported_template_const_name, hidden_imported_template_name, hidden_physical_field_init_name,
    hidden_route_family_commitment_name_by_id, hidden_route_family_table_name_by_id, hidden_template_name,
    hidden_witness_prefix_len_name, hidden_witness_suffix_len_name,
};
use crate::compiler::model::{AppCompilationContext, RouteRootLeaf, StaticActorId, TemplateWitnessSource};
use crate::compiler::syntax::node::{DeclId, EntryId};
use crate::error::{ArgentError, Result};

pub(in crate::compiler::codegen::compile::validator) fn families(model: &AppCompilationContext<'_>) -> Result<Vec<Family>> {
    let actor_name = |id: &DeclId| model.static_actor_reference(&StaticActorId::InApp(*id)).map(String::into_bytes);
    model
        .route_families
        .iter()
        .map(|family| {
            Ok(Family {
                id: family.id.as_bytes().to_vec(),
                state: model.source_state_id_by_decl(family.state_id)?.as_str().as_bytes().to_vec(),
                table: route_name(hidden_route_family_table_name_by_id(&family.id)),
                commitment: route_name(hidden_route_family_commitment_name_by_id(&family.id)),
                members: family.actor_ids.iter().map(|id| route_actor(model, *id)).collect::<Result<_>>()?,
                slots: family.table_actor_ids.iter().map(actor_name).collect::<Result<_>>()?,
            })
        })
        .collect()
}

pub(in crate::compiler::codegen::compile::validator) fn read(
    model: &AppCompilationContext<'_>,
    entry: EntryId,
) -> Result<TemplatePlan> {
    let actor = model.actor_by_decl(entry.actor)?;
    let state = model.source_state_id_by_decl(model.types.actor_states[&entry.actor])?;
    let witness = model.witness_plan_by_id(entry)?;
    let uses = model.entry_template_uses(entry)?;
    let targets = uses
        .reads()
        .union(uses.writes())
        .map(|id| {
            let transition = match id {
                StaticActorId::InApp(target) => model
                    .route_transitions
                    .get(&(entry.actor, *target))
                    .map(|transition| transition.families_to_open.iter().map(|family| family.as_bytes().to_vec()).collect()),
                StaticActorId::Linked(_) => None,
            };
            Ok(Target {
                actor: model.static_actor_reference(id)?.into_bytes(),
                linked: matches!(id, StaticActorId::Linked(_)),
                current: *id == StaticActorId::InApp(entry.actor),
                read: uses.reads().contains(id),
                write: uses.writes().contains(id),
                transition,
            })
        })
        .collect::<Result<_>>()?;
    let openings = witness
        .families
        .iter()
        .map(|opening| Opening { family: opening.family_id.as_bytes().to_vec(), width: opening.byte_len })
        .collect();
    let templates = witness
        .templates
        .iter()
        .map(|template| {
            let name = model.static_actor_reference(&template.id)?;
            let slot = match &template.source {
                TemplateWitnessSource::Field => None,
                TemplateWitnessSource::FamilyTable { family_id, offset } => {
                    Some(Slot { family: family_id.as_bytes().to_vec(), offset: *offset })
                }
            };
            Ok(Template {
                local: hidden_template_name(&name).into_bytes(),
                actor: name.into_bytes(),
                witness_actor: template.actor.as_bytes().to_vec(),
                slot,
            })
        })
        .collect::<Result<_>>()?;
    let imported = witness
        .imported_templates
        .iter()
        .map(|id| {
            let linked = model.linked_actors.get(id).ok_or_else(|| ArgentError::new("missing linked template"))?;
            let spec = ImportedTemplateSpec::from_linked(linked);
            Ok(Imported {
                actor: spec.actor_reference().into_bytes(),
                alias: Alias {
                    local: hidden_imported_template_name(&spec).into_bytes(),
                    constant: hidden_imported_template_const_name(&spec).into_bytes(),
                    value: Some(linked.template.hash.to_vec()),
                },
            })
        })
        .collect::<Result<_>>()?;
    let fixed = uses
        .fixed_scripts()
        .iter()
        .map(|id| {
            let name = model.static_actor_reference(id)?;
            let value = match id {
                StaticActorId::Linked(id) => Some(
                    model.linked_actors[id].fixed_spk.clone().ok_or_else(|| ArgentError::new("missing linked fixed actor script"))?,
                ),
                StaticActorId::InApp(_) => None,
            };
            Ok(Alias {
                local: fixed_actor_spk_name(&name).into_bytes(),
                constant: fixed_actor_spk_const_name(&name).into_bytes(),
                value,
            })
        })
        .collect::<Result<_>>()?;
    let current_lengths =
        [("prefix", hidden_witness_prefix_len_name(&actor.name)), ("suffix", hidden_witness_suffix_len_name(&actor.name))].map(
            |(part, local)| Alias {
                local: local.into_bytes(),
                constant: current_template_length_const_name(&actor.name, part).into_bytes(),
                value: None,
            },
        );
    Ok(TemplatePlan {
        owner_state: state.as_str().as_bytes().to_vec(),
        targets,
        openings,
        templates,
        imported,
        fixed,
        current_lengths,
    })
}
pub(super) fn cut(model: &AppCompilationContext<'_>, owner: DeclId) -> Result<Vec<RouteLeaf>> {
    model
        .route_leaves_by_actor
        .get(&owner)
        .ok_or_else(|| ArgentError::new("missing actor route cut"))?
        .iter()
        .map(|leaf| match leaf {
            RouteRootLeaf::Actor(id) => route_actor(model, *id).map(RouteLeaf::Actor),
            RouteRootLeaf::Family(id) => Ok(RouteLeaf::Family(id.as_bytes().to_vec())),
        })
        .collect()
}

fn route_actor(model: &AppCompilationContext<'_>, id: DeclId) -> Result<RouteActor> {
    let name = &model.actor_by_decl(id)?.name;
    Ok(RouteActor {
        actor: model.static_actor_reference(&StaticActorId::InApp(id))?.into_bytes(),
        template: route_name(hidden_template_name(name)),
    })
}

fn route_name(name: String) -> RouteName {
    RouteName { initializer: hidden_physical_field_init_name(&name).into_bytes(), name: name.into_bytes() }
}
