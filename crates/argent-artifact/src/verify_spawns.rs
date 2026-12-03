use crate::{
    ActorTargetArtifact, EntryArtifact, HiddenParamPurposeArtifact, HiddenParamSubjectArtifact, ObservedActorSideArtifact,
    SpawnOutputArtifact, TemplatePlanError, TypeArtifact,
};
use std::collections::{BTreeMap, BTreeSet};

/// Validated lookup state shared by the spawn-specific verification phases.
struct SpawnIndex<'a> {
    outputs: BTreeMap<(&'a str, &'a str), &'a SpawnOutputArtifact>,
    template_subjects: BTreeMap<String, (&'a str, &'a str, &'a str, &'a str)>,
}

/// Verifies the complete spawn metadata contract for one entry.
///
/// On success, every declared spawn has a valid ordered output group, every
/// output has one index or index-array witness, and every spawn-related hidden
/// parameter refers to a matching declaration. Each dynamic actor expression
/// has one shared prefix/suffix witness pair. A source actor-type witness may be
/// supplied by an earlier observed output. Static selected-app or linked actors
/// use the entry's shared actor-template witnesses instead. Generic
/// hidden-parameter-to-recipe matching remains the caller's concern.
pub(crate) fn verify_entry_spawns(entry_id: &str, entry: &EntryArtifact) -> Result<(), TemplatePlanError> {
    let index = index_spawn_outputs(entry_id, entry)?;
    verify_spawn_output_index_params(entry_id, entry, &index)?;
    verify_spawn_template_params(entry_id, entry, &index)?;
    verify_spawn_param_subjects(entry_id, entry, &index)
}

/// Validates and indexes the spawn declarations of one entry.
///
/// Spawn names and covenant bindings must be unique within the entry. Each
/// spawn must declare at least one output, output handles must be unique within
/// their spawn, and group indices must be contiguous in declaration order. The
/// returned template subject for an actor expression is its first declared
/// spawn output, matching the compiler's witness-deduplication rule.
fn index_spawn_outputs<'a>(entry_id: &str, entry: &'a EntryArtifact) -> Result<SpawnIndex<'a>, TemplatePlanError> {
    let mut spawn_names = BTreeSet::new();
    let mut spawn_covenants = BTreeSet::new();
    let mut outputs = BTreeMap::new();
    let mut template_subjects = BTreeMap::new();

    for spawn in &entry.spawns {
        if !spawn_names.insert(spawn.name.as_str()) {
            return Err(invalid_spawn_metadata(entry_id, format!("duplicate spawn `{}`", spawn.name)));
        }
        if !spawn_covenants.insert(spawn.covenant.as_str()) {
            return Err(invalid_spawn_metadata(entry_id, format!("duplicate covenant binding `{}`", spawn.covenant)));
        }
        if spawn.outputs.is_empty() {
            return Err(invalid_spawn_metadata(entry_id, format!("spawn `{}` has no outputs", spawn.name)));
        }

        for (expected_index, output) in spawn.outputs.iter().enumerate() {
            if output.group_index != expected_index {
                return Err(invalid_spawn_metadata(
                    entry_id,
                    format!(
                        "spawn `{}.{}` has group index {}, expected {expected_index}",
                        spawn.name, output.name, output.group_index
                    ),
                ));
            }
            if outputs.insert((spawn.name.as_str(), output.name.as_str()), output).is_some() {
                return Err(invalid_spawn_metadata(entry_id, format!("spawn `{}` repeats output `{}`", spawn.name, output.name)));
            }
            let template_actor = match &output.target {
                Some(ActorTargetArtifact::StaticActor { app, actor }) => format!("{app}::{actor}"),
                Some(ActorTargetArtifact::DynamicActor { .. }) => {
                    return Err(invalid_spawn_metadata(
                        entry_id,
                        format!("spawn `{}.{}` cannot record a dynamic canonical target", spawn.name, output.name),
                    ));
                }
                None => output.actor.clone(),
            };
            template_subjects.entry(template_actor).or_insert((
                output.actor.as_str(),
                spawn.name.as_str(),
                output.name.as_str(),
                output.state.as_str(),
            ));
        }
    }

    Ok(SpawnIndex { outputs, template_subjects })
}

/// Requires exactly one output-index hidden parameter for each spawned output.
///
/// The parameter subject must identify the declaration by spawn name, output
/// handle, and actor expression. A singleton uses an `int`; a range uses an
/// `int[]` in transaction order.
fn verify_spawn_output_index_params(entry_id: &str, entry: &EntryArtifact, index: &SpawnIndex<'_>) -> Result<(), TemplatePlanError> {
    for ((spawn, handle), output) in &index.outputs {
        let subject = HiddenParamSubjectArtifact::SpawnActor {
            spawn: (*spawn).to_string(),
            handle: (*handle).to_string(),
            actor: output.actor.clone(),
        };
        let params = entry
            .hidden_params
            .iter()
            .filter(|param| param.subject == subject && is_spawn_index_purpose(param.purpose))
            .collect::<Vec<_>>();
        let (purpose, ty) = if output.cardinality.is_one() {
            (HiddenParamPurposeArtifact::SpawnOutputIndex, TypeArtifact::Int)
        } else {
            (HiddenParamPurposeArtifact::SpawnOutputIndices, TypeArtifact::DynamicArray { item: Box::new(TypeArtifact::Int) })
        };
        let [param] = params.as_slice() else {
            return Err(invalid_spawn_metadata(
                entry_id,
                format!("spawn `{spawn}.{handle}` has {} index witnesses, expected one {purpose:?}", params.len()),
            ));
        };
        if param.purpose != purpose || param.ty != ty {
            return Err(invalid_spawn_metadata(
                entry_id,
                format!(
                    "spawn `{spawn}.{handle}` index witness has purpose {:?} and type {:?}, expected {purpose:?} and {ty:?}",
                    param.purpose, param.ty
                ),
            ));
        }
    }
    Ok(())
}

fn is_spawn_index_purpose(purpose: HiddenParamPurposeArtifact) -> bool {
    matches!(purpose, HiddenParamPurposeArtifact::SpawnOutputIndex | HiddenParamPurposeArtifact::SpawnOutputIndices)
}

/// Requires one valid template witness path per actor expression.
///
/// Static selected-app or linked actors use one actor-scoped byte or length
/// pair shared with other covenant groups. A self spawn may use the active
/// template without witnesses. Dynamic expressions retain one source-scoped
/// byte pair supplied by either an observed output or their first spawn output.
fn verify_spawn_template_params(entry_id: &str, entry: &EntryArtifact, index: &SpawnIndex<'_>) -> Result<(), TemplatePlanError> {
    for (actor_subject, (actor_expr, spawn, handle, expected_state)) in &index.template_subjects {
        let source_template_params = entry
            .hidden_params
            .iter()
            .filter(|param| {
                matches!(
                    &param.subject,
                    HiddenParamSubjectArtifact::ObservedActor { actor, .. }
                        | HiddenParamSubjectArtifact::SpawnActor { actor, .. }
                        if actor == *actor_expr
                ) && matches!(
                    param.purpose,
                    HiddenParamPurposeArtifact::TemplatePrefixBytes | HiddenParamPurposeArtifact::TemplateSuffixBytes
                )
            })
            .collect::<Vec<_>>();
        let actor_params = entry
            .hidden_params
            .iter()
            .filter(|param| {
                matches!(&param.subject, HiddenParamSubjectArtifact::Actor { actor } if actor == actor_subject)
                    && matches!(
                        param.purpose,
                        HiddenParamPurposeArtifact::TemplatePrefixBytes
                            | HiddenParamPurposeArtifact::TemplateSuffixBytes
                            | HiddenParamPurposeArtifact::TemplatePrefixLen
                            | HiddenParamPurposeArtifact::TemplateSuffixLen
                    )
            })
            .collect::<Vec<_>>();
        if !actor_params.is_empty() {
            if !source_template_params.is_empty() {
                return Err(invalid_spawn_metadata(
                    entry_id,
                    format!("static spawn actor `{actor_subject}` mixes actor-scoped and source-scoped template witnesses"),
                ));
            }
            let count = |purpose| actor_params.iter().filter(|param| param.purpose == purpose).count();
            let bytes =
                (count(HiddenParamPurposeArtifact::TemplatePrefixBytes), count(HiddenParamPurposeArtifact::TemplateSuffixBytes));
            let lengths = (count(HiddenParamPurposeArtifact::TemplatePrefixLen), count(HiddenParamPurposeArtifact::TemplateSuffixLen));
            if !matches!((bytes, lengths), ((1, 1), (0, 0)) | ((0, 0), (1, 1))) {
                return Err(invalid_spawn_metadata(
                    entry_id,
                    format!("static spawn actor `{actor_subject}` has an invalid shared actor-template witness pair"),
                ));
            }
            continue;
        }
        if actor_subject == &entry.abi.contract {
            if !source_template_params.is_empty() {
                return Err(invalid_spawn_metadata(
                    entry_id,
                    format!("self spawn actor `{actor_subject}` must use the active template without source-scoped witnesses"),
                ));
            }
            continue;
        }

        let prefix_subject = source_template_params
            .iter()
            .find(|param| param.purpose == HiddenParamPurposeArtifact::TemplatePrefixBytes)
            .map(|param| &param.subject);
        let suffix_subject = source_template_params
            .iter()
            .find(|param| param.purpose == HiddenParamPurposeArtifact::TemplateSuffixBytes)
            .map(|param| &param.subject);
        if prefix_subject.is_some() && suffix_subject.is_some() && prefix_subject != suffix_subject {
            return Err(invalid_spawn_metadata(
                entry_id,
                format!("spawn actor expression `{actor_expr}` template witnesses use different providers"),
            ));
        }

        let first_spawn_subject = HiddenParamSubjectArtifact::SpawnActor {
            spawn: (*spawn).to_string(),
            handle: (*handle).to_string(),
            actor: (*actor_expr).to_string(),
        };
        for purpose in [HiddenParamPurposeArtifact::TemplatePrefixBytes, HiddenParamPurposeArtifact::TemplateSuffixBytes] {
            let params = entry
                .hidden_params
                .iter()
                .filter(|param| {
                    matches!(
                        &param.subject,
                        HiddenParamSubjectArtifact::ObservedActor { actor, .. }
                            | HiddenParamSubjectArtifact::SpawnActor { actor, .. }
                            if actor == *actor_expr
                    ) && param.purpose == purpose
                })
                .collect::<Vec<_>>();
            if params.len() != 1 {
                return Err(invalid_spawn_metadata(
                    entry_id,
                    format!("spawn actor expression `{actor_expr}` has {} hidden params for {purpose:?}, expected one", params.len()),
                ));
            }
            if params[0].subject != first_spawn_subject
                && !valid_observed_template_provider(entry, &params[0].subject, actor_expr, expected_state)
            {
                return Err(invalid_spawn_metadata(
                    entry_id,
                    format!(
                        "spawn actor expression `{actor_expr}` {purpose:?} must use an observed output or first spawn output \
                         `{spawn}.{handle}` as its subject"
                    ),
                ));
            }
        }
    }
    Ok(())
}

fn valid_observed_template_provider(
    entry: &EntryArtifact,
    subject: &HiddenParamSubjectArtifact,
    actor_expr: &str,
    expected_state: &str,
) -> bool {
    let HiddenParamSubjectArtifact::ObservedActor { observe, side: ObservedActorSideArtifact::Output, handle, actor } = subject else {
        return false;
    };
    actor == actor_expr
        && entry
            .observes
            .iter()
            .find(|candidate| candidate.name == *observe)
            .and_then(|observe| observe.outputs.iter().find(|output| output.name == *handle))
            .is_some_and(|output| matches!(&output.target, ActorTargetArtifact::DynamicActor { state } if state == expected_state))
}

/// Rejects orphaned or semantically invalid spawn hidden parameters.
///
/// A spawn subject must resolve to a declared output with the same actor
/// expression and may only provide its output indices or shared template bytes.
/// Conversely, an output-index purpose is valid only with a spawn subject.
fn verify_spawn_param_subjects(entry_id: &str, entry: &EntryArtifact, index: &SpawnIndex<'_>) -> Result<(), TemplatePlanError> {
    for param in &entry.hidden_params {
        if let HiddenParamSubjectArtifact::SpawnActor { spawn, handle, actor } = &param.subject {
            let Some(output) = index.outputs.get(&(spawn.as_str(), handle.as_str())) else {
                return Err(invalid_spawn_metadata(
                    entry_id,
                    format!("hidden param `{}` references unknown spawn output `{spawn}.{handle}`", param.name),
                ));
            };
            if actor != &output.actor
                || !matches!(
                    param.purpose,
                    HiddenParamPurposeArtifact::SpawnOutputIndex
                        | HiddenParamPurposeArtifact::SpawnOutputIndices
                        | HiddenParamPurposeArtifact::TemplatePrefixBytes
                        | HiddenParamPurposeArtifact::TemplateSuffixBytes
                )
            {
                return Err(invalid_spawn_metadata(
                    entry_id,
                    format!("hidden param `{}` does not match spawn output `{spawn}.{handle}`", param.name),
                ));
            }
        } else if is_spawn_index_purpose(param.purpose) {
            return Err(invalid_spawn_metadata(
                entry_id,
                format!("spawn output index param `{}` has a non-spawn subject", param.name),
            ));
        }
    }
    Ok(())
}

/// Constructs a spawn-scoped template-plan error for the current entry.
fn invalid_spawn_metadata(entry_id: &str, message: String) -> TemplatePlanError {
    TemplatePlanError::InvalidSpawnMetadata { entry: entry_id.to_string(), message }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{CardinalityArtifact, EmitArtifact, EntryAbiRefArtifact, EntryKindArtifact, HiddenParamArtifact, SpawnArtifact};

    #[test]
    fn spawn_index_witnesses_must_match_each_outputs_cardinality() {
        use HiddenParamPurposeArtifact::{SpawnOutputIndex, SpawnOutputIndices};

        let mut entry = EntryArtifact {
            name: "launch".to_string(),
            kind: EntryKindArtifact::Leader,
            abi: EntryAbiRefArtifact { contract: "Counter".to_string(), entry: "launch".to_string() },
            route_plan: Default::default(),
            hidden_params: Vec::new(),
            template_selectors: Vec::new(),
            observes: Vec::new(),
            spawns: vec![SpawnArtifact { name: "children".to_string(), covenant: "child_id".to_string(), outputs: Vec::new() }],
            witnesses: Vec::new(),
            consumes: Vec::new(),
            emits: EmitArtifact::None,
            routes: Vec::new(),
        };
        let int_array = TypeArtifact::DynamicArray { item: Box::new(TypeArtifact::Int) };
        for (name, cardinality, purpose, ty) in [
            ("first", CardinalityArtifact::One, SpawnOutputIndex, TypeArtifact::Int),
            ("rest", CardinalityArtifact::Range { minimum: 0, maximum: 2 }, SpawnOutputIndices, int_array.clone()),
        ] {
            let spawn = &mut entry.spawns[0];
            spawn.outputs.push(SpawnOutputArtifact {
                name: name.to_string(),
                actor: "Counter".to_string(),
                state: "CounterState".to_string(),
                group_index: spawn.outputs.len(),
                cardinality,
                target: None,
            });
            entry.hidden_params.push(HiddenParamArtifact {
                recipe_id: name.to_string(),
                name: name.to_string(),
                ty,
                subject: HiddenParamSubjectArtifact::SpawnActor {
                    spawn: spawn.name.clone(),
                    handle: name.to_string(),
                    actor: "Counter".to_string(),
                },
                purpose,
                usage: Default::default(),
                route_proof_id: None,
            });
        }

        let check = |entry: &EntryArtifact| verify_entry_spawns("Counter::launch", entry);
        check(&entry).expect("scalar and ranged indices may coexist for distinct handles");
        for (index, purpose, ty) in [
            (0, SpawnOutputIndices, int_array),
            (0, SpawnOutputIndex, TypeArtifact::Bytes),
            (1, SpawnOutputIndex, TypeArtifact::Int),
            (1, SpawnOutputIndices, TypeArtifact::DynamicArray { item: Box::new(TypeArtifact::Bool) }),
        ] {
            let mut malformed = entry.clone();
            malformed.hidden_params[index].purpose = purpose;
            malformed.hidden_params[index].ty = ty;
            assert!(matches!(check(&malformed), Err(TemplatePlanError::InvalidSpawnMetadata { .. })));
        }

        let mut malformed = entry.clone();
        malformed.hidden_params.pop();
        assert!(matches!(check(&malformed), Err(TemplatePlanError::InvalidSpawnMetadata { .. })));

        let mut orphan = entry.hidden_params[1].clone();
        orphan.subject = HiddenParamSubjectArtifact::Actor { actor: "Counter".to_string() };
        let mut malformed = entry.clone();
        malformed.hidden_params.push(orphan);
        assert!(matches!(check(&malformed), Err(TemplatePlanError::InvalidSpawnMetadata { .. })));

        let mut wrong = entry.hidden_params[1].clone();
        wrong.purpose = SpawnOutputIndex;
        wrong.ty = TypeArtifact::Int;
        entry.hidden_params.push(wrong);
        assert!(matches!(check(&entry), Err(TemplatePlanError::InvalidSpawnMetadata { .. })));
    }
}
