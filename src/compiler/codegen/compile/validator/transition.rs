//! Read the resolved output, layout, and authentication facts for one route.
use argent_validator::check::transition::{
    CurrentActor, Encoding, Field, FieldValue, InputIndex, Layout, LocalType, Location, Materialized, Name, Ordinal, Output,
    PackedField, Proof, Range, RangeIndex, Route, Selector, State, Syntax, Template, current_script,
};
use argent_validator::generated_names::RESERVED_GENERATED_PREFIX;
use silverscript_lang::ast::{ArrayDim, Expr, ExprKind, Statement, TypeBase};

use super::Reader;
use crate::compiler::codegen::sil::*;
use crate::compiler::model::{
    AppCompilationContext, BoundRouteActor, ClauseActorTypeRef, CovenantGroup, CovenantGroupId, EntryInteraction, EntryModel,
    GeneratedFieldSource, InputAuthentication, InputFieldAvailability, InputReferenceOrigin, InputReferenceRequirement, InteractionId,
    InteractionLocation, InteractionSource, ObservedTemplateSource, OutputProofRequirement, OutputTargetPlan, PhysicalFieldId,
    PhysicalTargetId, ResolvedSuccessor, SourceFieldLowering, SourceStateId, StaticActorId, TemplateSelector,
};
use crate::compiler::naming::to_snake;
use crate::compiler::resolve::LocalId;
use crate::compiler::syntax::body::RouteArity;
use crate::compiler::syntax::{AuthoredEntryRoute, AuthoredSuccessor, TypeRef, word};

impl<'i> Syntax for Reader<'i> {
    fn local_type<'a>(&self, stmt: &'a Statement<'i>) -> LocalType<'a> {
        let Statement::VariableDefinition { type_ref, modifiers, .. } = stmt else { return LocalType::Other };
        if !modifiers.is_empty() {
            return LocalType::Other;
        }
        match (&type_ref.base, type_ref.array_dims.as_slice()) {
            (TypeBase::Int, []) => LocalType::Int,
            (TypeBase::Byte, [ArrayDim::Fixed(32)]) => LocalType::Bytes32,
            (TypeBase::Custom(name), []) => LocalType::Custom(name.as_bytes()),
            _ => LocalType::Other,
        }
    }
}

/// The selector identity lets the caller track its materialization per scope.
pub(super) struct RouteFacts {
    pub(super) route: Route,
    pub(super) selector: Option<LocalId>,
}

pub(super) fn facts(model: &AppCompilationContext<'_>, entry: &EntryModel<'_>, route: &AuthoredEntryRoute<'_>) -> Option<RouteFacts> {
    let (group_id, output_id) = entry.route_output(route.id)?;
    let group = entry.group(group_id)?;
    let output = group.outputs().iter().find(|item| item.id() == output_id)?;
    let location = output_location(output, group)?;
    let (state, many) = match &route.successor {
        AuthoredSuccessor::SelfRef { .. } => {
            if group_id != CovenantGroupId::Current
                || !matches!(entry.route(route.id)?.successor, ResolvedSuccessor::ExactSelf)
                || !matches!(location, Location::Single(_))
            {
                return None;
            }
            return Some(RouteFacts { route: Route { location, output: Output::ExactSelf, state: State::Absent }, selector: None });
        }
        AuthoredSuccessor::Constructed { state, many, .. } => (state.as_deref(), *many),
    };
    if many != matches!(location, Location::Range(_)) {
        return None;
    }

    let outputs = model.entry_output_plan_by_id(entry.id).ok()?;
    let targets = model.output_plan_by_id(entry.id.actor).ok()?;
    let mut selector_id = None;
    let mut current = None;
    let (plan, rule, template, selector) = match output.source() {
        InteractionSource::CurrentOutput(_) => {
            current = Some(CurrentActor { empty_self: false, fixed: None, materialized: None });
            let resolved = entry.route(route.id)?;
            let ResolvedSuccessor::Constructed { arity, bound: Some(bound), .. } = &resolved.successor else { return None };
            if many != matches!(arity, RouteArity::Many) {
                return None;
            }
            let selected = match bound.actor_target {
                BoundRouteActor::Local(local) => entry.selector_for_local(local),
                _ => None,
            };
            if let Some(selected) = selected {
                if many {
                    return None;
                }
                selector_id = selected.binding;
                let selector = selector_facts(model, entry, selected)?;
                let template = Template::Binding(selector.template.clone());
                (targets.selector(selected).ok()?, outputs.selector(selected).ok()?, template, Some(selector))
            } else {
                let target = model.route_static_target_id(resolved).ok()?;
                let empty_self =
                    target == StaticActorId::InApp(entry.id.actor) && model.has_empty_physical_layout(entry.id.actor).ok()?;
                let fixed = match model.fixed_current_target(entry.id.actor, &target) {
                    Some(id) => Some(fixed_actor_spk_name(model.types.display_names.get(&id)?).into_bytes()),
                    None => None,
                };
                if current_script(empty_self, many, state.is_some(), fixed.is_some()).is_some() {
                    let state = script_state(many, state);
                    let output = Output::Current(CurrentActor { empty_self, fixed, materialized: None });
                    return Some(RouteFacts { route: Route { location, output, state }, selector: None });
                }
                current = Some(CurrentActor { empty_self, fixed, materialized: None });
                let template = hidden_template_name(&model.static_actor_reference(&target).ok()?);
                (targets.actor(&target).ok()?, outputs.actor(&target).ok()?, Template::Binding(template.into_bytes()), None)
            }
        }
        InteractionSource::ObserveOutput(decl) => {
            let witness = outputs.observed_witness(output_id).ok()?;
            let template = match &witness.template_source {
                ObservedTemplateSource::FixedInApp(id) => fixed_template(model, &StaticActorId::InApp(*id))?,
                ObservedTemplateSource::FixedLinked(id) => fixed_template(model, &StaticActorId::Linked(id.clone()))?,
                ObservedTemplateSource::DynamicBinding => Template::Binding(decl.actor.as_bytes().to_vec()),
                ObservedTemplateSource::ActorTypeValue => actor_type_source(model, entry, witness.source.as_ref()?)?,
                ObservedTemplateSource::Witness => Template::Binding(hidden_observed_actor_template_name(witness).into_bytes()),
            };
            (targets.target(outputs.observed_target(output_id).ok()?).ok()?, outputs.observed(output_id).ok()?, template, None)
        }
        InteractionSource::SpawnOutput(_) => {
            let template = match outputs.spawned_actor(output_id).ok()? {
                Some(id) => fixed_template(model, id)?,
                None => {
                    let witness = model.witness_plan_by_id(entry.id).ok()?.spawn_output(output_id).ok()?;
                    actor_type_source(model, entry, witness.source.as_ref()?)?
                }
            };
            (targets.target(outputs.spawned_target(output_id).ok()?).ok()?, outputs.spawned(output_id).ok()?, template, None)
        }
        _ => return None,
    };
    super::evidence::validate(model, entry, route, output, &plan.target, selector_id, rule)?;
    let proof = proof_facts(model, entry, output_id, rule, template, selector_id)?;
    let state = state_facts(model, entry, state, many)?;
    let materialization = materialization(model, entry, route, output, group, plan, proof, selector)?;
    let output = if let Some(mut current) = current {
        current.materialized = Some(materialization);
        Output::Current(current)
    } else {
        Output::Foreign(materialization)
    };
    Some(RouteFacts { route: Route { location, output, state }, selector: selector_id })
}

fn output_location(output: &EntryInteraction<'_>, group: &CovenantGroup<'_>) -> Option<Location> {
    let handle = output.handle();
    match output.location() {
        InteractionLocation::Range { start, .. } => {
            let (_, maximum) = output.cardinality().range_bounds()?;
            let (stem, index) = match output.id() {
                InteractionId::CurrentOutput(_) => (handle.to_owned(), RangeIndex::Current),
                InteractionId::ObservedOutput { observe, output } => (
                    format!("{observe}_observed_output_{output}_{handle}"),
                    RangeIndex::Observed(hidden_observe_cov_id_name(&group.observe()?.name).into_bytes()),
                ),
                InteractionId::SpawnedOutput { spawn, output } => {
                    let stem = format!("{spawn}_spawned_output_{output}_{handle}");
                    let indices = format!("{RESERVED_GENERATED_PREFIX}{stem}_output_indices").into_bytes();
                    (stem, RangeIndex::Spawned(indices))
                }
                _ => return None,
            };
            Some(Location::Range(Range {
                count: hidden_output_count_name(&stem).into_bytes(),
                position: format!("{RESERVED_GENERATED_PREFIX}{stem}_output_position").into_bytes(),
                start: i64::try_from(start).ok()?,
                maximum,
                index,
            }))
        }
        InteractionLocation::FromStart(_) | InteractionLocation::FromEnd(_) => {
            let name = match output.id() {
                InteractionId::CurrentOutput(_) => hidden_output_idx_name(handle),
                InteractionId::ObservedOutput { .. } => hidden_observed_output_idx_name(&group.observe()?.name, handle),
                InteractionId::SpawnedOutput { .. } => hidden_spawn_output_idx_name(&group.spawn()?.name, handle),
                _ => return None,
            };
            Some(Location::Single(name.into_bytes()))
        }
    }
}

fn script_state(many: bool, state: Option<&Expr<'_>>) -> State {
    match state {
        Some(expr) if many => match &expr.kind {
            ExprKind::Array { values, .. } => State::ArrayLiteral(values.len() as i64),
            _ => State::Array,
        },
        Some(_) => State::Scalar,
        None => State::Absent,
    }
}

fn state_facts(model: &AppCompilationContext<'_>, entry: &EntryModel<'_>, state: Option<&Expr<'_>>, many: bool) -> Option<State> {
    let Some(state) = state else { return Some(State::Absent) };
    let ExprKind::Identifier(name) = &state.kind else { return (!many).then_some(State::Scalar) };
    if many {
        return Some(State::Array);
    }
    let bindings = model.resolution.bindings(entry.id.actor);
    let actor_field = bindings.sites.iter().any(|(site, binding)| {
        let node = model.resolution.nodes().node(*site);
        matches!(node.origin, crate::compiler::syntax::source::Origin::Authored { start, end, .. }
            if start == state.span.start() && end == state.span.end())
            && matches!(binding, crate::compiler::resolve::Binding::ActorField)
    });
    if actor_field
        && model
            .input_plan_by_id(entry.id)
            .ok()?
            .active()
            .fields
            .iter()
            .any(|(field, available)| field.field() == name && matches!(available, InputFieldAvailability::CheckedPreimage))
    {
        Some(State::Scalar)
    } else {
        Some(State::Inline)
    }
}

fn fixed_template(model: &AppCompilationContext<'_>, actor: &StaticActorId) -> Option<Template> {
    let name = match actor {
        StaticActorId::InApp(id) => hidden_template_name(model.types.display_names.get(id)?),
        StaticActorId::Linked(id) => hidden_imported_template_name(&ImportedTemplateSpec::from_linked(model.linked_actors.get(id)?)),
    };
    Some(Template::Binding(name.into_bytes()))
}

fn actor_type_source(model: &AppCompilationContext<'_>, entry: &EntryModel<'_>, source: &ClauseActorTypeRef) -> Option<Template> {
    match source {
        ClauseActorTypeRef::EntryArgument { name, .. } => Some(Template::Binding(name.as_bytes().to_vec())),
        ClauseActorTypeRef::StateField { field, .. } => match model.input_plan_by_id(entry.id).ok()?.active().fields.get(field)? {
            InputFieldAvailability::Direct => Some(Template::Binding(field.field().as_bytes().to_vec())),
            InputFieldAvailability::CheckedPreimage => {
                let spec = model.state_expansion_witnesses_by_id(entry.id.actor).ok()?.iter().find(|spec| &spec.field_id == field)?;
                let lowering = model.state_lowering_by_id(entry.id.actor).ok()?;
                let ty = render_sil_state_type(lowering.source_representation(&spec.memory_source)?.sil_type()).ok()?;
                let fields = model
                    .state_by_source(&spec.memory_source)
                    .ok()?
                    .fields
                    .iter()
                    .map(|field| (field.name.as_bytes().to_vec(), hidden_state_expansion_field_name(spec, &field.name).into_bytes()))
                    .collect();
                Some(Template::Expanded { ty: ty.into_bytes(), fields })
            }
            InputFieldAvailability::Unavailable => None,
        },
    }
}

fn selector_facts(model: &AppCompilationContext<'_>, entry: &EntryModel<'_>, selector: &TemplateSelector) -> Option<Selector> {
    let binding = selector.binding?;
    let spec = model.witness_plan_by_id(entry.id).ok()?.selectors.iter().find(|spec| spec.binding == binding)?;
    let value = match selector.fixed_index {
        Some(index) => Ordinal::Fixed(i64::try_from(index).ok()?),
        None => Ordinal::Binding(model.resolution.bindings(entry.id.actor).local_names.get(&binding)?.as_bytes().to_vec()),
    };
    Some(Selector {
        index: format!("{RESERVED_GENERATED_PREFIX}{}_selector", selector.name).into_bytes(),
        template: hidden_template_selector_template_name(&selector.name).into_bytes(),
        table: hidden_route_family_table_name_by_id(&spec.family_id).into_bytes(),
        value,
        variants: i64::try_from(selector.variant_actor_ids().ok()?.len()).ok()?,
    })
}

fn proof_facts(
    model: &AppCompilationContext<'_>,
    entry: &EntryModel<'_>,
    output: InteractionId,
    rule: &OutputProofRequirement,
    template: Template,
    selector: Option<LocalId>,
) -> Option<Proof> {
    let entry_id = entry.id;
    let (prefix, suffix) = match rule {
        OutputProofRequirement::Current => return Some(Proof::Current),
        OutputProofRequirement::BoundInput { input, target } => {
            let actor = model.static_actor_reference(target).ok()?;
            let reference = model.input_plan_by_id(entry_id).ok()?.reference(*input)?;
            let index = proof_input_index(entry, reference)?;
            return Some(Proof::Input {
                index,
                guaranteed: reference.guaranteed,
                authenticated_template: matches!(reference.authentication, InputAuthentication::Template),
                prefix: hidden_witness_prefix_len_name(&actor).into_bytes(),
                suffix: hidden_witness_suffix_len_name(&actor).into_bytes(),
                template,
            });
        }
        OutputProofRequirement::WitnessedActor(target) => {
            let actor = model.static_actor_reference(target).ok()?;
            (hidden_witness_prefix_name(&actor), hidden_witness_suffix_name(&actor))
        }
        OutputProofRequirement::Selector(binding) => {
            if Some(*binding) != selector {
                return None;
            }
            let selector = entry.selector_for_local(*binding)?;
            (hidden_template_selector_prefix_name(&selector.name), hidden_template_selector_suffix_name(&selector.name))
        }
        OutputProofRequirement::BoundObserved(input) => {
            let reference = model.input_plan_by_id(entry_id).ok()?.reference(*input)?;
            let witness = reference.observed_witness.as_ref()?;
            let index = proof_input_index(entry, reference)?;
            return Some(Proof::Input {
                index,
                guaranteed: reference.guaranteed,
                authenticated_template: matches!(reference.authentication, InputAuthentication::Template),
                prefix: hidden_observed_actor_prefix_len_name(witness).into_bytes(),
                suffix: hidden_observed_actor_suffix_len_name(witness).into_bytes(),
                template,
            });
        }
        OutputProofRequirement::ObservedWitness => {
            let witness = model.entry_output_plan_by_id(entry_id).ok()?.observed_witness(output).ok()?;
            (hidden_observed_actor_prefix_name(witness), hidden_observed_actor_suffix_name(witness))
        }
        OutputProofRequirement::SpawnWitness => {
            let witness = model.witness_plan_by_id(entry_id).ok()?.spawn_output(output).ok()?;

            let source = witness.source.as_ref()?;
            (hidden_actor_type_source_prefix_name(source), hidden_actor_type_source_suffix_name(source))
        }
    };
    Some(Proof::Witness { prefix: prefix.into_bytes(), suffix: suffix.into_bytes(), template })
}

fn proof_input_index(entry: &EntryModel<'_>, reference: &InputReferenceRequirement) -> Option<InputIndex> {
    let path = reference.origin.source_path(entry.source()).ok()?;
    match (reference.origin, path.as_slice()) {
        (InputReferenceOrigin::Consumed(_), [name]) => match reference.location? {
            InteractionLocation::Range { .. } => Some(InputIndex::Range {
                covenant: hidden_cov_id_name().into_bytes(),
                position: i64::try_from(reference.ranged_proof_input_position?).ok()?,
            }),
            _ => Some(InputIndex::Single(hidden_input_idx_name(name).into_bytes())),
        },
        (InputReferenceOrigin::Observed(_), [observe, _, handle]) => match reference.ranged_proof_input_position {
            Some(position) => Some(InputIndex::Range {
                covenant: hidden_observe_cov_id_name(observe).into_bytes(),
                position: i64::try_from(position).ok()?,
            }),
            None => Some(InputIndex::Single(hidden_observed_input_idx_name(observe, handle).into_bytes())),
        },
        _ => None,
    }
}

#[expect(clippy::too_many_arguments, reason = "Project independent route, output, layout and proof facts")]
fn materialization(
    model: &AppCompilationContext<'_>,
    entry: &EntryModel<'_>,
    route: &AuthoredEntryRoute<'_>,
    output: &EntryInteraction<'_>,
    group: &CovenantGroup<'_>,
    plan: &OutputTargetPlan,
    proof: Proof,
    selector: Option<Selector>,
) -> Option<Materialized> {
    let lowering = model.state_lowering_by_id(entry.id.actor).ok()?;
    let physical = &plan.physical;
    let authored = render_sil_state_type(lowering.source_representation(physical.source())?.sil_type()).ok()?;
    let ty = render_sil_state_type(&plan.sil_type).ok()?;
    let handle = to_snake(output.handle());
    let route = route.id.0;
    let observed = group.observe().filter(|_| !output.location().is_range()).map(|observe| observe.name.as_str());
    let mut fields = Vec::new();
    for field in physical.physical().fields() {
        let name = field.sil_name().as_bytes().to_vec();
        let value = match field.id() {
            PhysicalFieldId::Generated(id) => match plan.generated_fields.get(id)? {
                GeneratedFieldSource::Carried | GeneratedFieldSource::TemplateField => FieldValue::Generated(name.clone()),
                GeneratedFieldSource::TableFromTemplates(actors) => {
                    FieldValue::TemplateTable { ty: field.sil_type().as_bytes().to_vec(), templates: template_names(model, actors)? }
                }
                GeneratedFieldSource::DigestFromTable(family) => {
                    FieldValue::DigestTable(hidden_route_family_table_name_by_id(family).into_bytes())
                }
                GeneratedFieldSource::DigestFromTemplates(actors) => FieldValue::DigestTemplates(template_names(model, actors)?),
            },
            _ => {
                let source = physical
                    .source_to_storage()
                    .fields()
                    .iter()
                    .find(|source| physical.storage_to_physical().physical_field(source.storage()) == Some(field.id()))?;
                match source {
                    SourceFieldLowering::Identity { source, .. } => FieldValue::Copy(source.field().as_bytes().to_vec()),
                    SourceFieldLowering::Digest { source, expanded_state, .. } => {
                        FieldValue::Digest(source.field().as_bytes().to_vec(), payload(model, entry, expanded_state)?)
                    }
                    SourceFieldLowering::Virtual { storage } => {
                        let witnesses = model.witness_plan_by_id(entry.id).ok()?;
                        let witness = witnesses.observed_output_fields.iter().find(|witness| {
                            Some(witness.observe.as_str()) == observed
                                && witness.handle == output.handle()
                                && witness.field == storage.field()
                        });
                        if let Some(witness) = witness {
                            FieldValue::Generated(hidden_observed_output_field_name(witness).into_bytes())
                        } else if !matches!(physical.id(), PhysicalTargetId::OpenState(_)) {
                            FieldValue::ZeroTemplate
                        } else {
                            return None;
                        }
                    }
                }
            }
        };
        fields.push(Field { name, value });
    }
    let layout = Layout {
        source_storage_identity: physical.source_to_storage().is_identity(),
        storage_physical_identity: physical.storage_to_physical().is_identity(),
        storage_fields: physical.source_to_storage().fields().len(),
        ty: ty.into_bytes(),
        binding: format!("{RESERVED_GENERATED_PREFIX}{route}_route_physical_{handle}").into_bytes(),
        fields,
    };
    Some(Materialized {
        source_type: authored.into_bytes(),
        source_binding: format!("{RESERVED_GENERATED_PREFIX}{route}_route_source_{handle}").into_bytes(),
        layout,
        selector,
        proof,
    })
}

fn template_names(model: &AppCompilationContext<'_>, actors: &[crate::compiler::syntax::node::DeclId]) -> Option<Vec<Name>> {
    actors.iter().map(|actor| Some(hidden_template_name(model.app_actors.name(*actor)?).into_bytes())).collect()
}

fn payload(model: &AppCompilationContext<'_>, entry: &EntryModel<'_>, state: &SourceStateId) -> Option<Vec<PackedField>> {
    let lowering = model.state_lowering_by_id(entry.id.actor).ok()?;
    let relation = lowering.source_representation(state)?.source_to_storage();
    let storage = model.storage_state_by_source(state).ok()?;
    relation
        .fields()
        .iter()
        .map(|field| {
            let source = field.source()?;
            let ty = &storage.fields.iter().find(|candidate| candidate.name == field.storage().field())?.ty;
            let encoding = packed_encoding(ty)?;
            let expanded = match field.expanded_state() {
                Some(nested) => Some(payload(model, entry, nested)?),
                None => None,
            };
            Some(PackedField { name: source.field().as_bytes().to_vec(), encoding, expanded })
        })
        .collect()
}

fn packed_encoding(ty: &TypeRef) -> Option<Encoding> {
    if ty.is_actor_type() {
        return Some(Encoding::Bytes);
    }
    match (ty.name.as_str(), ty.array) {
        ("int", None) => Some(Encoding::Int),
        ("temporal", None) => Some(Encoding::Temporal),
        ("bool", None) => Some(Encoding::Bool),
        ("byte", None | Some(crate::compiler::syntax::ArrayDim::Fixed(_)))
        | ("pubkey" | "sig" | "datasig" | word::COVENANT_ID | word::P2SH, None) => Some(Encoding::Bytes),
        _ => None,
    }
}
