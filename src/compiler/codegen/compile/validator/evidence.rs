//! Read the destination from the source route and the proposed authentication
//! independently from the output plan. Binding indices are local to this entry.
use argent_validator::check::evidence::{self, Binding, Destination, Evidence, Input};

use crate::compiler::model::{
    AppCompilationContext, EntryInteraction, EntryModel, InputAuthentication, InputReferenceOrigin, InteractionId,
    InteractionLocation, OutputProofRequirement as Rule, PhysicalTargetId, StaticActorId,
};
use crate::compiler::resolve::{ActorSourceBinding, LocalId};
use crate::compiler::syntax::AuthoredEntryRoute;

fn actor_id(model: &AppCompilationContext<'_>, actor: &StaticActorId) -> Option<usize> {
    model.static_actor_ids().position(|id| id == *actor)
}

fn binding(model: &AppCompilationContext<'_>, entry: &EntryModel<'_>, id: InteractionId) -> Option<Binding> {
    let site = id.actor_target_site(entry.id, model.resolution).ok()?;
    match model.resolution.bindings(entry.id.actor).local_actor_targets.get(&site)? {
        ActorSourceBinding::Local(id) => Some(Binding::Local(id.index)),
        ActorSourceBinding::StateField(i) => Some(Binding::Field(*i)),
    }
}

fn destination(
    model: &AppCompilationContext<'_>,
    entry: &EntryModel<'_>,
    route: &AuthoredEntryRoute<'_>,
    output: &EntryInteraction<'_>,
    physical: &PhysicalTargetId,
    selector: Option<LocalId>,
) -> Option<Destination> {
    if let Some(id) = selector {
        return Some(Destination::Selector(id.index));
    }
    let target = match output.id() {
        InteractionId::CurrentOutput(_) => model.route_static_target_id(entry.route(route.id)?).ok()?,
        InteractionId::ObservedOutput { observe, .. } => {
            let Some(target) = model.resolve_static_actor_target(output.target()) else {
                return Some(Destination::Observed { group: observe, binding: binding(model, entry, output.id()) });
            };
            target.id()
        }
        InteractionId::SpawnedOutput { .. } => {
            let Some(target) = model.resolve_static_actor_target(output.target()) else {
                return Some(Destination::Spawned);
            };
            target.id()
        }
        _ => return None,
    };
    let PhysicalTargetId::Actor(layout) = physical else { return None };
    if layout.identity() != &target {
        return None;
    }
    Some(Destination::Actor(actor_id(model, &target)?))
}

fn proposal(model: &AppCompilationContext<'_>, entry: &EntryModel<'_>, rule: &Rule, physical: &PhysicalTargetId) -> Option<Evidence> {
    let input = match rule {
        Rule::Current => return Some(Evidence::Current),
        Rule::WitnessedActor(id) => return Some(Evidence::Witness(actor_id(model, id)?)),
        Rule::Selector(id) => return Some(Evidence::Selector(id.index)),
        Rule::ObservedWitness => return Some(Evidence::ObservedWitness),
        Rule::SpawnWitness => return Some(Evidence::SpawnWitness),
        Rule::BoundInput { input, .. } | Rule::BoundObserved(input) => *input,
    };
    let reference = model.input_plan_by_id(entry.id).ok()?.reference(input)?;
    let (id, observed_group) = match reference.origin {
        InputReferenceOrigin::Consumed(id @ InteractionId::CurrentInput(_)) => (id, None),
        InputReferenceOrigin::Observed(id @ InteractionId::ObservedInput { observe, .. }) => (id, Some(observe)),
        _ => return None,
    };
    let declared = entry.groups().flat_map(|g| g.inputs()).find(|d| d.id() == id)?;
    if reference.location != Some(declared.location()) || reference.target != *physical {
        return None;
    }
    let input = Input {
        authenticated: matches!(reference.authentication, InputAuthentication::Template),
        minimum: declared.cardinality().range_bounds().map_or(1, |(n, _)| n),
        range_start: match declared.location() {
            InteractionLocation::Range { start, .. } => Some(start),
            _ => None,
        },
        observed_group,
        proof_position: reference.ranged_proof_input_position,
    };
    match rule {
        Rule::BoundObserved(_) => Some(Evidence::ObservedInput { binding: binding(model, entry, id)?, input }),
        Rule::BoundInput { target, .. } => {
            let source = model.resolve_static_actor_target(declared.target())?.id();
            Some(Evidence::Reuse { actor: actor_id(model, target)?, input_actor: actor_id(model, &source)?, input })
        }
        _ => None,
    }
}

pub(super) fn validate(
    model: &AppCompilationContext<'_>,
    entry: &EntryModel<'_>,
    route: &AuthoredEntryRoute<'_>,
    output: &EntryInteraction<'_>,
    physical: &PhysicalTargetId,
    selector: Option<LocalId>,
    rule: &Rule,
) -> Option<()> {
    let owner = actor_id(model, &StaticActorId::InApp(entry.id.actor))?;
    let expected = destination(model, entry, route, output, physical, selector)?;
    let proof = proposal(model, entry, rule, physical)?;
    evidence::check(owner, &expected, &proof).then_some(())
}
