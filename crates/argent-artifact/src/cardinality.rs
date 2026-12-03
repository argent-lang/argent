//! Checks interaction cardinalities stored in portable Argent artifacts.
//! The checks cover valid bounds and the range shapes supported by the current
//! compiler and runtime.

use thiserror::Error;

use crate::{ActorTargetArtifact, Artifact, CardinalityArtifact, EmitArtifact, EntryKindArtifact};

/// Maximum range cardinality accepted by Argent compilers and runtimes.
///
/// Keeping the limit in the portable artifact layer prevents compiler and
/// consumer implementations from drifting on generated-loop resource bounds.
pub const MAX_ENTRY_RANGE_CARDINALITY: i64 = 512;

/// Invalid or currently unsupported entry cardinality in an Argent artifact.
#[derive(Debug, Error, PartialEq, Eq)]
pub enum ArtifactCardinalityError {
    #[error("entry `{actor}::{entry}` has invalid cardinality {minimum}..={maximum} for {section} `{handle}`")]
    InvalidRange { actor: String, entry: String, section: &'static str, handle: String, minimum: i64, maximum: i64 },
    #[error("entry `{actor}::{entry}` uses unsupported ranged {section} interaction `{handle}`")]
    UnsupportedRange { actor: String, entry: String, section: &'static str, handle: String },
    #[error("delegate `{actor}::{entry}` must declare exactly one `consumes` leader actor, found {count}")]
    InvalidDelegateConsumeCount { actor: String, entry: String, count: usize },
    #[error("entry `{actor}::{entry}` spawn `{spawn}` must require at least one output")]
    ZeroMinimumSpawnGroup { actor: String, entry: String, spawn: String },
}

impl Artifact {
    /// Checks that every interaction range has valid bounds and uses a
    /// cardinality shape supported by the current compiler and runtime.
    ///
    /// A leader entry may have at most one ranged consume and at most one
    /// ranged emit. A ranged emit must resolve to one actor, not an actor union
    /// or actor-enum domain. Each observe section and each spawn may have one
    /// range. A spawn must require at least one output across all declarations.
    /// Each delegate must declare exactly one singleton leader consume.
    ///
    /// Transaction-specific input and output counts are checked when a runtime
    /// context is bound.
    pub fn check_cardinality_consistency(&self) -> Result<(), ArtifactCardinalityError> {
        for (actor_name, actor) in &self.argent.actors {
            for (entry_name, entry) in &actor.entries {
                let check = |section, handle: &str, cardinality| {
                    if let CardinalityArtifact::Range { minimum, maximum } = cardinality
                        && (minimum < 0 || minimum > maximum || maximum > MAX_ENTRY_RANGE_CARDINALITY)
                    {
                        return Err(ArtifactCardinalityError::InvalidRange {
                            actor: actor_name.clone(),
                            entry: entry_name.clone(),
                            section,
                            handle: handle.to_string(),
                            minimum,
                            maximum,
                        });
                    }
                    Ok(())
                };
                let reject_unsupported_range = |section, handle: &str, cardinality| {
                    check(section, handle, cardinality)?;
                    if matches!(cardinality, CardinalityArtifact::Range { .. }) {
                        return Err(ArtifactCardinalityError::UnsupportedRange {
                            actor: actor_name.clone(),
                            entry: entry_name.clone(),
                            section,
                            handle: handle.to_string(),
                        });
                    }
                    Ok(())
                };

                if entry.kind == EntryKindArtifact::Delegate {
                    if entry.consumes.len() != 1 {
                        return Err(ArtifactCardinalityError::InvalidDelegateConsumeCount {
                            actor: actor_name.clone(),
                            entry: entry_name.clone(),
                            count: entry.consumes.len(),
                        });
                    }
                    let leader = &entry.consumes[0];
                    reject_unsupported_range("delegate consume", &leader.name, leader.cardinality)?;
                } else {
                    let mut has_consume_range = false;
                    for consume in &entry.consumes {
                        check("consume", &consume.name, consume.cardinality)?;
                        if matches!(consume.cardinality, CardinalityArtifact::Range { .. }) {
                            if has_consume_range {
                                reject_unsupported_range("consume", &consume.name, consume.cardinality)?;
                            }
                            has_consume_range = true;
                        }
                    }
                }
                if let EmitArtifact::Outputs { outputs } = &entry.emits {
                    let mut has_emit_range = false;
                    for output in outputs {
                        check("emit", &output.name, output.cardinality)?;
                        if matches!(output.cardinality, CardinalityArtifact::Range { .. }) {
                            if has_emit_range || output.actors.len() != 1 {
                                reject_unsupported_range("emit", &output.name, output.cardinality)?;
                            }
                            has_emit_range = true;
                        }
                    }
                }
                for observe in &entry.observes {
                    for (section, items) in [("observed input", &observe.inputs), ("observed output", &observe.outputs)] {
                        let mut has_range = false;
                        for item in items {
                            let handle = format!("{}.{}", observe.name, item.name);
                            check(section, &handle, item.cardinality)?;
                            if !item.cardinality.is_one() {
                                if has_range {
                                    reject_unsupported_range(section, &handle, item.cardinality)?;
                                }
                                has_range = true;
                            }
                        }
                    }
                }
                for spawn in &entry.spawns {
                    let mut has_range = false;
                    let mut requires_output = false;
                    for output in &spawn.outputs {
                        let handle = format!("{}.{}", spawn.name, output.name);
                        check("spawn output", &handle, output.cardinality)?;
                        let supported_target = match &output.target {
                            Some(ActorTargetArtifact::StaticActor { app, actor }) => {
                                app != &self.app && output.actor == format!("{app}::{actor}")
                            }
                            // Local fixed actors and dynamic actor expressions both omit this field.
                            None => true,
                            Some(ActorTargetArtifact::DynamicActor { .. }) => false,
                        };
                        let CardinalityArtifact::Range { minimum, .. } = output.cardinality else {
                            if !supported_target {
                                return Err(ArtifactCardinalityError::UnsupportedRange {
                                    actor: actor_name.clone(),
                                    entry: entry_name.clone(),
                                    section: "spawn output",
                                    handle,
                                });
                            }
                            requires_output = true;
                            continue;
                        };
                        if has_range || !supported_target {
                            reject_unsupported_range("spawn output", &handle, output.cardinality)?;
                        }
                        has_range = true;
                        requires_output |= minimum > 0;
                    }
                    if !requires_output {
                        return Err(ArtifactCardinalityError::ZeroMinimumSpawnGroup {
                            actor: actor_name.clone(),
                            entry: entry_name.clone(),
                            spawn: spawn.name.clone(),
                        });
                    }
                }
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;

    use super::*;
    use crate::{
        ARTIFACT_SCHEMA_VERSION, ActorAbiRefArtifact, ActorArtifact, ActorTargetArtifact, ArgentArtifact, ConsumeArtifact,
        CovenantIdSourceArtifact, EmitOutputArtifact, EntryAbiRefArtifact, EntryArtifact, EntryRoutePlanArtifact, GeneratorArtifact,
        InterfaceSetArtifact, ObserveArtifact, ObservedActorArtifact, SIL_ABI_SCHEMA_VERSION, SilAbiArtifact, SpawnArtifact,
        SpawnOutputArtifact, TemplatePlanArtifact,
    };

    fn merge_entry_mut(artifact: &mut Artifact) -> &mut EntryArtifact {
        artifact.argent.actors.get_mut("Counter").unwrap().entries.get_mut("merge").unwrap()
    }

    #[test]
    fn accepts_supported_entry_ranges() {
        let mut artifact = artifact_with_entry();
        let entry = merge_entry_mut(&mut artifact);
        entry.consumes.push(ranged_consume("accounts", 0, 3));
        entry.emits = EmitArtifact::Outputs { outputs: vec![ranged_emit("next", &["Counter"], 1, 3)] };
        let mut first = observe("asset", vec![ranged_observed_actor("accounts", 0)]);
        first.outputs.push(ranged_observed_actor("next", 0));
        entry.observes.push(first);
        entry.observes.push(observe("other", vec![ranged_observed_actor("accounts", 1)]));
        let singleton = SpawnOutputArtifact { cardinality: CardinalityArtifact::One, ..ranged_spawn_output("lead", 0) };
        entry.spawns.push(spawn(vec![singleton, ranged_spawn_output("items", 0)]));
        let linked = SpawnOutputArtifact {
            actor: "External::Token".to_string(),
            state: "TokenState".to_string(),
            target: Some(ActorTargetArtifact::StaticActor { app: "External".to_string(), actor: "Token".to_string() }),
            ..ranged_spawn_output("members", 1)
        };
        entry.spawns.push(SpawnArtifact { name: "external".to_string(), covenant: "token_id".to_string(), ..spawn(vec![linked]) });

        artifact.check_cardinality_consistency().expect("supported input and output ranges are consistent");
    }

    #[test]
    fn accepts_open_observed_and_dynamic_spawn_ranges() {
        let mut artifact = artifact_with_entry();
        let entry = merge_entry_mut(&mut artifact);
        let mut observed = observe("asset", vec![ranged_open_actor("inputs", 0)]);
        observed.outputs.push(ranged_open_actor("outputs", 0));
        entry.observes.push(observed);

        entry.spawns.push(spawn(vec![ranged_dynamic_spawn_output("required", 1)]));
        let singleton = SpawnOutputArtifact { cardinality: CardinalityArtifact::One, ..ranged_spawn_output("lead", 0) };
        entry.spawns.push(SpawnArtifact {
            name: "optional_children".to_string(),
            covenant: "optional_id".to_string(),
            ..spawn(vec![singleton, ranged_dynamic_spawn_output("optional", 0)])
        });

        artifact.check_cardinality_consistency().expect("open observed and dynamic spawn ranges are consistent");
    }

    #[test]
    fn rejects_invalid_ranges() {
        for (minimum, maximum) in [(-1, 3), (4, 3), (0, MAX_ENTRY_RANGE_CARDINALITY + 1)] {
            let mut artifact = artifact_with_entry();
            merge_entry_mut(&mut artifact).consumes.push(ranged_consume("accounts", minimum, maximum));

            assert_eq!(
                artifact.check_cardinality_consistency().expect_err("invalid range must be rejected"),
                ArtifactCardinalityError::InvalidRange {
                    actor: "Counter".to_string(),
                    entry: "merge".to_string(),
                    section: "consume",
                    handle: "accounts".to_string(),
                    minimum,
                    maximum,
                }
            );
        }
    }

    #[test]
    fn rejects_unsupported_range_shapes() {
        let mut delegate = artifact_with_entry();
        let entry = merge_entry_mut(&mut delegate);
        entry.kind = EntryKindArtifact::Delegate;
        entry.consumes.push(ranged_consume("accounts", 1, 3));
        assert_unsupported(delegate, "delegate consume", "accounts");

        let mut consumes = artifact_with_entry();
        merge_entry_mut(&mut consumes).consumes = vec![ranged_consume("first", 0, 2), ranged_consume("second", 0, 2)];
        assert_unsupported(consumes, "consume", "second");

        let mut emits = artifact_with_entry();
        merge_entry_mut(&mut emits).emits = EmitArtifact::Outputs {
            outputs: vec![ranged_emit("first", &["Counter"], 0, 2), ranged_emit("second", &["Counter"], 0, 2)],
        };
        assert_unsupported(emits, "emit", "second");

        let mut dynamic_emit = artifact_with_entry();
        merge_entry_mut(&mut dynamic_emit).emits =
            EmitArtifact::Outputs { outputs: vec![ranged_emit("next", &["Counter", "Archive"], 0, 2)] };
        assert_unsupported(dynamic_emit, "emit", "next");

        let mut second_observed_input = artifact_with_entry();
        merge_entry_mut(&mut second_observed_input)
            .observes
            .push(observe("asset", vec![ranged_observed_actor("first", 0), ranged_open_actor("second", 0)]));
        assert_unsupported(second_observed_input, "observed input", "asset.second");

        let mut second_observed_output = artifact_with_entry();
        let mut observed = observe("asset", Vec::new());
        observed.outputs = vec![ranged_open_actor("first", 0), ranged_observed_actor("second", 1)];
        merge_entry_mut(&mut second_observed_output).observes.push(observed);
        assert_unsupported(second_observed_output, "observed output", "asset.second");

        let noncanonical = SpawnOutputArtifact {
            actor: "Alias::Token".to_string(),
            target: Some(ActorTargetArtifact::StaticActor { app: "External".to_string(), actor: "Token".to_string() }),
            ..ranged_spawn_output("items", 1)
        };
        let dynamic_target = SpawnOutputArtifact {
            target: Some(ActorTargetArtifact::DynamicActor { state: "CounterState".to_string() }),
            ..ranged_dynamic_spawn_output("items", 1)
        };
        for outputs in
            [vec![dynamic_target], vec![noncanonical], vec![ranged_spawn_output("first", 1), ranged_dynamic_spawn_output("items", 1)]]
        {
            let mut artifact = artifact_with_entry();
            merge_entry_mut(&mut artifact).spawns.push(spawn(outputs));
            assert_unsupported(artifact, "spawn output", "children.items");
        }
    }

    #[test]
    fn rejects_delegate_without_single_leader_consume() {
        let mut empty = artifact_with_entry();
        merge_entry_mut(&mut empty).kind = EntryKindArtifact::Delegate;
        assert_eq!(
            empty.check_cardinality_consistency().expect_err("delegate with no consumes must be rejected"),
            ArtifactCardinalityError::InvalidDelegateConsumeCount {
                actor: "Counter".to_string(),
                entry: "merge".to_string(),
                count: 0,
            }
        );

        let mut multiple = artifact_with_entry();
        let entry = merge_entry_mut(&mut multiple);
        entry.kind = EntryKindArtifact::Delegate;
        entry.consumes = vec![
            ConsumeArtifact { name: "leader".to_string(), actor: "Counter".to_string(), cardinality: CardinalityArtifact::One },
            ConsumeArtifact { name: "other".to_string(), actor: "Counter".to_string(), cardinality: CardinalityArtifact::One },
        ];
        assert_eq!(
            multiple.check_cardinality_consistency().expect_err("delegate with multiple consumes must be rejected"),
            ArtifactCardinalityError::InvalidDelegateConsumeCount {
                actor: "Counter".to_string(),
                entry: "merge".to_string(),
                count: 2,
            }
        );
    }

    #[test]
    fn rejects_spawn_group_without_required_outputs() {
        for range in [ranged_spawn_output("items", 0), ranged_dynamic_spawn_output("items", 0)] {
            let mut artifact = artifact_with_entry();
            merge_entry_mut(&mut artifact).spawns.push(spawn(vec![range]));
            assert_eq!(
                artifact.check_cardinality_consistency().expect_err("the genesis group must require at least one output"),
                ArtifactCardinalityError::ZeroMinimumSpawnGroup {
                    actor: "Counter".to_string(),
                    entry: "merge".to_string(),
                    spawn: "children".to_string(),
                }
            );
        }
    }

    fn artifact_with_entry() -> Artifact {
        Artifact {
            schema_version: ARTIFACT_SCHEMA_VERSION,
            id: String::new(),
            generator: GeneratorArtifact { name: "argentc".to_string(), version: "0.1.0".to_string() },
            app: "Tiny".to_string(),
            dependencies: BTreeMap::new(),
            root: "tiny.ag".to_string(),
            modules: Vec::new(),
            argent: ArgentArtifact {
                templates: BTreeMap::new(),
                template_plan: TemplatePlanArtifact::default(),
                interfaces: InterfaceSetArtifact::default(),
                states: BTreeMap::new(),
                state_expansions: BTreeMap::new(),
                actor_enums: BTreeMap::new(),
                actors: BTreeMap::from([(
                    "Counter".to_string(),
                    ActorArtifact {
                        state: "CounterState".to_string(),
                        abi: ActorAbiRefArtifact { contract: "Counter".to_string() },
                        leader_for: Vec::new(),
                        entries: BTreeMap::from([(
                            "merge".to_string(),
                            EntryArtifact {
                                kind: EntryKindArtifact::Leader,
                                abi: EntryAbiRefArtifact { contract: "Counter".to_string(), entry: "merge".to_string() },
                                route_plan: EntryRoutePlanArtifact::default(),
                                hidden_params: Vec::new(),
                                template_selectors: Vec::new(),
                                observes: Vec::new(),
                                spawns: Vec::new(),
                                witnesses: Vec::new(),
                                consumes: Vec::new(),
                                emits: EmitArtifact::None,
                                routes: Vec::new(),
                            },
                        )]),
                    },
                )]),
            },
            sil_abi: SilAbiArtifact {
                schema_version: SIL_ABI_SCHEMA_VERSION,
                compiler_version: "test".to_string(),
                structs: BTreeMap::new(),
                contracts: BTreeMap::new(),
            },
        }
    }

    fn ranged_consume(name: &str, minimum: i64, maximum: i64) -> ConsumeArtifact {
        ConsumeArtifact {
            name: name.to_string(),
            actor: "Counter".to_string(),
            cardinality: CardinalityArtifact::Range { minimum, maximum },
        }
    }

    fn ranged_emit(name: &str, actors: &[&str], minimum: i64, maximum: i64) -> EmitOutputArtifact {
        EmitOutputArtifact {
            name: name.to_string(),
            auth_index: None,
            actors: actors.iter().map(|actor| (*actor).to_string()).collect(),
            cardinality: CardinalityArtifact::Range { minimum, maximum },
        }
    }

    fn ranged_observed_actor(name: &str, minimum: i64) -> ObservedActorArtifact {
        ObservedActorArtifact {
            name: name.to_string(),
            target: static_actor_target(),
            cardinality: CardinalityArtifact::Range { minimum, maximum: 3 },
        }
    }

    fn ranged_open_actor(name: &str, minimum: i64) -> ObservedActorArtifact {
        ObservedActorArtifact {
            target: ActorTargetArtifact::DynamicActor { state: "CounterState".to_string() },
            ..ranged_observed_actor(name, minimum)
        }
    }

    fn observe(name: &str, inputs: Vec<ObservedActorArtifact>) -> ObserveArtifact {
        ObserveArtifact {
            name: name.to_string(),
            covenant_expr: "asset_id".to_string(),
            covenant_id_source: CovenantIdSourceArtifact::StateField { field: "asset_id".to_string() },
            inputs,
            outputs: Vec::new(),
        }
    }

    fn static_actor_target() -> ActorTargetArtifact {
        ActorTargetArtifact::StaticActor { app: "Tiny".to_string(), actor: "Counter".to_string() }
    }

    fn spawn(mut outputs: Vec<SpawnOutputArtifact>) -> SpawnArtifact {
        for (group_index, output) in outputs.iter_mut().enumerate() {
            output.group_index = group_index;
        }
        SpawnArtifact { name: "children".to_string(), covenant: "child_id".to_string(), outputs }
    }

    fn ranged_spawn_output(name: &str, minimum: i64) -> SpawnOutputArtifact {
        SpawnOutputArtifact {
            name: name.to_string(),
            actor: "Counter".to_string(),
            state: "CounterState".to_string(),
            group_index: 0,
            cardinality: CardinalityArtifact::Range { minimum, maximum: 3 },
            target: None,
        }
    }

    fn ranged_dynamic_spawn_output(name: &str, minimum: i64) -> SpawnOutputArtifact {
        SpawnOutputArtifact { actor: "selected_type".to_string(), ..ranged_spawn_output(name, minimum) }
    }

    fn assert_unsupported(artifact: Artifact, section: &'static str, handle: &str) {
        assert_eq!(
            artifact.check_cardinality_consistency().expect_err("unsupported range shape must be rejected"),
            ArtifactCardinalityError::UnsupportedRange {
                actor: "Counter".to_string(),
                entry: "merge".to_string(),
                section,
                handle: handle.to_string(),
            }
        );
    }
}
