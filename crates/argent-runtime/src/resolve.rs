use std::collections::{BTreeMap, BTreeSet};

use argent_artifact::{
    ActorArtifact, ActorTargetArtifact, CardinalityArtifact, CovenantIdSourceArtifact, EmitArtifact, EntryArtifact, EntryKindArtifact,
    HiddenParamPurposeArtifact, HiddenParamSubjectArtifact, HiddenParamUsage, ObserveArtifact, ObservedActorArtifact,
    SilContractArtifact, SilEntryArtifact, SpawnArtifact, SpawnOutputArtifact,
    dispatch::{DispatchBus, DispatchError},
};
use kaspa_consensus_core::{
    Hash,
    constants::TX_VERSION_TOCCATA,
    hashing::covenant_id as rk_hashing,
    subnets::SubnetworkId,
    tx::{CovenantBinding, MutableTransaction, ScriptPublicKey, Transaction, TransactionInput, TransactionOutput},
};
use kaspa_txscript::{pay_to_script_hash_script, pay_to_script_hash_signature_script_with_flags};
use silverscript_abi::encode_entry_sig_script;

use crate::{
    ActorInput, ActorPath, Artifact, ArtifactValue, BuilderError, BuilderResult, ContextInput, ContextOutput, ContractRef, EntryArgs,
    HiddenArgContexts, InputActorTypeValues, InputSigScript, ObservedCovenantContext, ObservedInput, ObservedOutput, OrdinaryInput,
    OutputCovenant, OutputOwner, OutputState, ResolvedSpawnOutputs, Side, SpawnedOutputContext, StateContext, TxBuilder, TxContext,
    artifact_app_alias, context::EntryStatement, covenant_engine_flags, execute_transaction_with_covenants,
};

type ResolvedObservations = BTreeMap<String, ObservedCovenantContext>;

#[derive(Clone, Debug, PartialEq, Eq)]
struct ResolvedEntryArgs {
    // Physical ABI prefix containing the optional bus followed by authored values.
    values: Vec<ArtifactValue>,
    template_selectors: BTreeMap<String, String>,
}

impl ResolvedEntryArgs {
    fn authored_values(&self, entry: &EntryArtifact) -> &[ArtifactValue] {
        &self.values[entry.authored_start()..]
    }
}

#[derive(Default)]
struct GenesisGroup {
    output_indices: Vec<usize>,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum GenesisGroupName {
    Launch(String),
    Spawn(String),
}

impl GenesisGroupName {
    fn parse(path: &str) -> BuilderResult<Self> {
        let (namespace, name) = path.split_once("::").ok_or_else(|| BuilderError::InvalidGenesisPath(path.to_string()))?;
        if name.is_empty() || name.contains("::") {
            return Err(BuilderError::InvalidGenesisPath(path.to_string()));
        }
        match namespace {
            "launch" => Ok(Self::Launch(name.to_string())),
            "spawn" => Ok(Self::Spawn(name.to_string())),
            _ => Err(BuilderError::InvalidGenesisPath(path.to_string())),
        }
    }

    fn path(&self) -> String {
        match self {
            Self::Launch(name) => format!("launch::{name}"),
            Self::Spawn(name) => format!("spawn::{name}"),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct GenesisGroupKey {
    authorizing_input: u16,
    name: GenesisGroupName,
}

impl GenesisGroupKey {
    fn parse(authorizing_input: u16, path: &str) -> BuilderResult<Self> {
        Ok(Self { authorizing_input, name: GenesisGroupName::parse(path)? })
    }
}

/// Artifact-bound working representation of a [`TxContext`].
///
/// Actor paths are resolved once into concrete app, contract, and entry
/// metadata while transaction ordering and transaction-wide fields are
/// preserved. Subsequent passes populate entry arguments, observations, and
/// hidden witnesses before the final signature scripts are assembled.
struct ResolveContext<'artifact, 'context, 'args> {
    inputs: Vec<ResolveInput<'artifact, 'context, 'args>>,
    outputs: Vec<ResolvedOutput<'artifact>>,
    lock_time: u64,
    subnetwork_id: SubnetworkId,
    gas: u64,
    payload: &'context [u8],
}

enum ResolveInput<'artifact, 'context, 'args> {
    Actor(ResolveActorInput<'artifact, 'context, 'args>),
    Ordinary(&'context OrdinaryInput<'args>),
}

struct ResolveActorInput<'artifact, 'context, 'args> {
    source: &'context ActorInput<'args>,
    expects_unbound: bool,
    artifact: &'artifact Artifact,
    actor: &'artifact ActorArtifact,
    contract_name: &'artifact str,
    contract: &'artifact SilContractArtifact,
    artifact_entry: &'artifact EntryArtifact,
    sil_entry: &'artifact SilEntryArtifact,
    args: Option<ResolvedEntryArgs>,
    observations: Option<ResolvedObservations>,
    spawned_outputs: Option<ResolvedSpawnOutputs>,
    hidden_args: Option<Vec<ArtifactValue>>,
}

impl<'artifact> ResolveActorInput<'artifact, '_, '_> {
    fn contract_ref(&self) -> ContractRef<'artifact> {
        ContractRef { artifact: self.artifact, name: self.contract_name, contract: self.contract }
    }

    fn actor_type_values(&self) -> InputActorTypeValues<'_> {
        let args = self.args.as_ref().expect("actor-type resolution follows entry argument resolution");
        InputActorTypeValues {
            state: &self.source.state,
            params: self.artifact_entry.authored_params(self.sil_entry).expect("verified entry argument positions"),
            args: args.authored_values(self.artifact_entry),
        }
    }
}

struct ResolvedActor<'artifact> {
    contract: ContractRef<'artifact>,
    state: BTreeMap<String, ArtifactValue>,
}

enum ResolvedOutputOwner<'artifact> {
    Actor(ResolvedActor<'artifact>),
    Spk(ScriptPublicKey),
}

enum ResolvedOutputBinding {
    Unbound,
    Existing(CovenantBinding),
    Genesis { binding: CovenantBinding, group: GenesisGroupName },
}

impl ResolvedOutputBinding {
    fn covenant(&self) -> Option<CovenantBinding> {
        match self {
            Self::Unbound => None,
            Self::Existing(binding) | Self::Genesis { binding, .. } => Some(*binding),
        }
    }
}

struct ResolvedOutput<'artifact> {
    owner: ResolvedOutputOwner<'artifact>,
    binding: ResolvedOutputBinding,
    value: u64,
}

impl<'artifact> TxBuilder<'artifact> {
    fn bind_actor(&self, actor: &ActorPath) -> BuilderResult<ContractRef<'artifact>> {
        let app = actor.app.as_deref().unwrap_or_else(|| self.bundle.primary_alias());
        let artifact = self.bundle.app(app)?;
        self.contract_ref_in_artifact(artifact, &actor.actor)
    }

    /// Bind every actor path to one canonical app and its verified artifact objects.
    fn bind_context<'context, 'args>(
        &self,
        context: &'context TxContext<'args>,
    ) -> BuilderResult<ResolveContext<'artifact, 'context, 'args>> {
        enum BoundOutputOwner<'a, 'c, 's> {
            Actor { path: &'c ActorPath, contract: ContractRef<'a>, state: &'c OutputState<'s> },
            Spk(&'c ScriptPublicKey),
        }

        struct BoundOutput<'a, 'c, 's> {
            source: &'c ContextOutput<'s>,
            owner: BoundOutputOwner<'a, 'c, 's>,
        }

        // Bind input actors and entries to their verified artifact metadata.
        let mut inputs = Vec::with_capacity(context.inputs.len());
        for source in &context.inputs {
            match source {
                ContextInput::Actor(input) | ContextInput::UnboundActor(input) => {
                    let contract_ref = self.bind_actor(&input.actor)?;
                    let actor_ref = self.actor_ref_in_artifact(contract_ref.artifact, &input.actor.actor)?;
                    let artifact_entry = self.entry_ref_for_actor(actor_ref, &input.actor.actor, &input.entry.name)?;
                    let sil_entry = contract_ref.contract.entry(&input.entry.name).ok_or_else(|| BuilderError::UnknownEntry {
                        actor: input.actor.to_string(),
                        entry: input.entry.name.clone(),
                    })?;
                    inputs.push(ResolveInput::Actor(ResolveActorInput {
                        source: input,
                        expects_unbound: matches!(source, ContextInput::UnboundActor(_)),
                        artifact: contract_ref.artifact,
                        actor: actor_ref.actor,
                        contract_name: contract_ref.name,
                        contract: contract_ref.contract,
                        artifact_entry,
                        sil_entry,
                        args: None,
                        observations: None,
                        spawned_outputs: None,
                        hidden_args: None,
                    }));
                }
                ContextInput::Ordinary(input) => inputs.push(ResolveInput::Ordinary(input)),
            }
        }

        // Output phase 1: bind actors, validate genesis declarations, and collect their ordered groups.
        let mut bound_outputs = Vec::with_capacity(context.outputs.len());
        let mut genesis_groups = BTreeMap::<GenesisGroupKey, GenesisGroup>::new();
        for (output_index, output) in context.outputs.iter().enumerate() {
            if let OutputCovenant::Genesis { authorizing_input, subgroup } = &output.covenant {
                if let OutputOwner::Actor { actor, state } = &output.owner
                    && state.is_deferred()
                {
                    return Err(BuilderError::GenesisOutputStateCallback { output_index, actor: actor.to_string() });
                }
                let group = GenesisGroupKey::parse(*authorizing_input, subgroup)?;
                let authorizer =
                    inputs.get(usize::from(*authorizing_input)).ok_or(BuilderError::GenesisAuthorizingInputOutOfRange {
                        authorizing_input: *authorizing_input,
                        input_count: inputs.len(),
                    })?;
                if let GenesisGroupName::Spawn(spawn) = &group.name {
                    let ResolveInput::Actor(input) = authorizer else {
                        return Err(BuilderError::SpawnAuthorizingInputNotActor(*authorizing_input, spawn.clone()));
                    };
                    if !input.artifact_entry.spawns.iter().any(|declared| declared.name == *spawn) {
                        return Err(BuilderError::UnknownSpawn(*authorizing_input, spawn.clone()));
                    }
                }
                genesis_groups.entry(group).or_default().output_indices.push(output_index);
            }
            let owner = match &output.owner {
                OutputOwner::Actor { actor, state } => {
                    let contract = self.bind_actor(actor)?;
                    if let OutputCovenant::Existing(binding) = output.covenant
                        && let Some(ResolveInput::Actor(authorizer)) = inputs.get(usize::from(binding.authorizing_input))
                        && authorizer.artifact.app != contract.artifact.app
                        && !matches!(authorizer.artifact_entry.emits, EmitArtifact::DynamicScript { .. })
                    {
                        return Err(BuilderError::ActorOutputAppMismatch {
                            output_index,
                            authorizing_input: binding.authorizing_input,
                            source_app: authorizer.artifact.app.clone(),
                            target_app: contract.artifact.app.clone(),
                        });
                    }
                    BoundOutputOwner::Actor { path: actor, contract, state }
                }
                OutputOwner::Spk(script_public_key) => BoundOutputOwner::Spk(script_public_key),
            };
            bound_outputs.push(BoundOutput { source: output, owner });
        }

        // Output phase 2: derive every genesis covenant ID before evaluating deferred states.
        let mut state_context = StateContext::default();
        for (key, group) in &genesis_groups {
            let authorizing_input =
                context.inputs.get(usize::from(key.authorizing_input)).ok_or(BuilderError::GenesisAuthorizingInputOutOfRange {
                    authorizing_input: key.authorizing_input,
                    input_count: context.inputs.len(),
                })?;
            let outpoint = match authorizing_input {
                ContextInput::Actor(input) | ContextInput::UnboundActor(input) => input.outpoint,
                ContextInput::Ordinary(input) => input.outpoint,
            };
            let genesis_outputs = group
                .output_indices
                .iter()
                .map(|&output_index| {
                    let output = &bound_outputs[output_index];
                    let spk = match &output.owner {
                        BoundOutputOwner::Actor { contract, state, .. } => {
                            let OutputState::Static(state) = state else { unreachable!("expected by output phase 1") };
                            pay_to_script_hash_script(&self.redeem_script_for_contract(*contract, state.clone())?)
                        }
                        BoundOutputOwner::Spk(spk) => (*spk).clone(),
                    };
                    let output_index =
                        u32::try_from(output_index).map_err(|_| BuilderError::GenesisOutputIndexOverflow(output_index))?;
                    Ok((output_index, TransactionOutput::new(output.source.value, spk)))
                })
                .collect::<BuilderResult<Vec<_>>>()?;
            let covenant_id = rk_hashing::covenant_id(outpoint, genesis_outputs.iter().map(|(index, output)| (*index, output)));
            state_context.insert_genesis_covenant_id(key.authorizing_input, key.name.path(), covenant_id);
        }

        // Output phase 3: attach resolved bindings and evaluate states against the complete genesis context.
        let mut outputs = Vec::with_capacity(bound_outputs.len());
        for (output_index, output) in bound_outputs.into_iter().enumerate() {
            let binding = match &output.source.covenant {
                OutputCovenant::Existing(binding) => ResolvedOutputBinding::Existing(*binding),
                OutputCovenant::Unbound => ResolvedOutputBinding::Unbound,
                OutputCovenant::Genesis { authorizing_input, subgroup } => {
                    let group = GenesisGroupKey::parse(*authorizing_input, subgroup)?;
                    let covenant_id =
                        state_context.genesis_covenant_id(*authorizing_input, subgroup).expect("expected by output phase 2");
                    let binding = CovenantBinding::new(*authorizing_input, covenant_id);
                    ResolvedOutputBinding::Genesis { binding, group: group.name }
                }
            };
            let owner = match output.owner {
                BoundOutputOwner::Actor { path, contract, state } => ResolvedOutputOwner::Actor(ResolvedActor {
                    contract,
                    state: state.resolve(&state_context).map_err(|source| BuilderError::OutputStateCallback {
                        output_index,
                        actor: path.to_string(),
                        source,
                    })?,
                }),
                BoundOutputOwner::Spk(spk) => ResolvedOutputOwner::Spk(spk.clone()),
            };
            outputs.push(ResolvedOutput { owner, binding, value: output.source.value });
        }

        Ok(ResolveContext {
            inputs,
            outputs,
            lock_time: context.lock_time,
            subnetwork_id: context.subnetwork_id,
            gas: context.gas,
            payload: &context.payload,
        })
    }

    /// Materialize the unsigned transaction described by `context`.
    ///
    /// All input sigscripts are empty. This is the single transaction view
    /// against which later resolution passes evaluate argument and sigscript
    /// callbacks.
    fn unsigned_transaction(&self, context: &ResolveContext<'artifact, '_, '_>) -> BuilderResult<MutableTransaction<Transaction>> {
        let mut inputs = Vec::with_capacity(context.inputs.len());
        let mut entries = Vec::with_capacity(context.inputs.len());

        for (input_index, input) in context.inputs.iter().enumerate() {
            match input {
                ResolveInput::Actor(input) => {
                    match (input.expects_unbound, input.source.utxo.covenant_id) {
                        (false, None) => {
                            return Err(BuilderError::MissingActorInputCovenantId {
                                input_index,
                                actor: input.source.actor.to_string(),
                            });
                        }
                        (true, Some(_)) => {
                            return Err(BuilderError::UnexpectedActorInputCovenantId {
                                input_index,
                                actor: input.source.actor.to_string(),
                            });
                        }
                        _ => {}
                    }
                    let expected_script =
                        pay_to_script_hash_script(&self.redeem_script_for_contract(input.contract_ref(), input.source.state.clone())?);
                    if input.source.utxo.script_public_key != expected_script {
                        return Err(BuilderError::ActorInputScriptMismatch { input_index, actor: input.source.actor.to_string() });
                    }
                    inputs.push(TransactionInput::new_with_compute_budget(
                        input.source.outpoint,
                        Vec::new(),
                        input.source.sequence,
                        0,
                    ));
                    entries.push(input.source.utxo.clone());
                }
                ResolveInput::Ordinary(input) => {
                    inputs.push(TransactionInput::new_with_compute_budget(input.outpoint, Vec::new(), input.sequence, 0));
                    entries.push(input.utxo.clone());
                }
            }
        }

        let mut outputs = Vec::with_capacity(context.outputs.len());
        for output in &context.outputs {
            let script_public_key = match &output.owner {
                ResolvedOutputOwner::Actor(actor) => {
                    pay_to_script_hash_script(&self.redeem_script_for_contract(actor.contract, actor.state.clone())?)
                }
                ResolvedOutputOwner::Spk(spk) => spk.clone(),
            };
            outputs.push(TransactionOutput::with_covenant(output.value, script_public_key, output.binding.covenant()));
        }

        let transaction = Transaction::new(
            TX_VERSION_TOCCATA,
            inputs,
            outputs,
            context.lock_time,
            context.subnetwork_id,
            context.gas,
            context.payload.to_vec(),
        );
        Ok(MutableTransaction::with_entries(transaction, entries))
    }

    /// Resolve dispatch statements and user-visible entry arguments for every actor input.
    ///
    /// Resolved values are stored on their corresponding inputs. Hidden
    /// arguments are filled by later passes over the same context.
    fn resolve_context_args(
        &self,
        context: &mut ResolveContext<'artifact, '_, '_>,
        unsigned: &MutableTransaction<Transaction>,
    ) -> BuilderResult<()> {
        for (input_index, input) in context.inputs.iter_mut().enumerate() {
            let ResolveInput::Actor(input) = input else {
                continue;
            };

            let expected_arg_count = input.artifact_entry.authored_params(input.sil_entry).map(<[_]>::len).ok_or_else(|| {
                BuilderError::InvalidTransition {
                    actor: input.source.actor.to_string(),
                    entry: input.source.entry.name.clone(),
                    message: format!(
                        "Sil entry has {} total params, but the dispatch prefix requires {} and the hidden suffix requires {}",
                        input.sil_entry.params.len(),
                        input.artifact_entry.authored_start(),
                        input.artifact_entry.hidden_params.len()
                    ),
                }
            })?;
            let call = &input.source.entry;
            let dispatch = match (&input.artifact_entry.dispatch_bus, call.dispatch()) {
                (_, Some(EntryStatement::Duplicate)) => Err(DispatchError::Duplicate),
                (Some(DispatchBus::Serve { method }), Some(EntryStatement::Static(statement))) => method.encode(statement).map(Some),
                (Some(DispatchBus::Serve { method }), Some(EntryStatement::WithTransaction(build))) => {
                    let statement = build(unsigned, input_index).map_err(|source| BuilderError::EntryStatementCallback {
                        input_index,
                        actor: input.source.actor.to_string(),
                        entry: call.name.clone(),
                        source,
                    })?;
                    method.encode(&statement).map(Some)
                }
                (_, Some(_)) => Err(DispatchError::Unexpected),
                (Some(bus), None) => bus.encode(None).map(Some),
                (None, None) => Ok(None),
            };
            let dispatch_bus = dispatch.map_err(|error| BuilderError::InvalidTransition {
                actor: input.source.actor.to_string(),
                entry: call.name.clone(),
                message: error.to_string(),
            })?;
            let source_args = match &call.args {
                EntryArgs::Static(args) => args.clone(),
                EntryArgs::WithTransaction(build) => {
                    build(unsigned, input_index).map_err(|source| BuilderError::EntryArgsCallback {
                        input_index,
                        actor: input.source.actor.to_string(),
                        entry: input.source.entry.name.clone(),
                        source,
                    })?
                }
            };
            if source_args.len() != expected_arg_count {
                return Err(silverscript_abi::CodecError::WrongArgumentCount {
                    entry: format!("{}::{}", input.source.actor, input.source.entry.name),
                    expected: expected_arg_count,
                    actual: source_args.len(),
                }
                .into());
            }
            let (mut values, template_selectors) = self.lower_arg_values(
                &input.source.actor.actor,
                &input.source.entry.name,
                input.sil_entry,
                input.artifact_entry,
                source_args,
            )?;
            if let Some(bus) = dispatch_bus {
                values.insert(0, ArtifactValue::Bytes(bus));
            }
            input.args = Some(ResolvedEntryArgs { values, template_selectors });
        }

        Ok(())
    }

    /// Resolve every `observes` declaration from the concrete transaction
    /// inputs and outputs selected by its covenant id.
    fn resolve_context_observations(
        &self,
        context: &mut ResolveContext<'artifact, '_, '_>,
        unsigned: &MutableTransaction<Transaction>,
    ) -> BuilderResult<()> {
        for input_index in 0..context.inputs.len() {
            let ResolveInput::Actor(input) = &context.inputs[input_index] else {
                continue;
            };

            let args = input.args.as_ref().expect("argument resolution precedes observation resolution");
            let mut observations = BTreeMap::new();

            for observe in &input.artifact_entry.observes {
                let covenant_id = observed_covenant_id(input.source, args.authored_values(input.artifact_entry), observe)?;
                let observation = resolve_observation(context, unsigned, observe, covenant_id)?;
                observations.insert(observe.name.clone(), observation);
            }

            self.validate_observed_contexts(
                input.artifact,
                &input.source.actor.actor,
                &input.source.entry.name,
                input.artifact_entry,
                &observations,
            )?;
            let ResolveInput::Actor(input) = &mut context.inputs[input_index] else { unreachable!() };
            input.observations = Some(observations);
        }

        Ok(())
    }

    /// Resolve each declared spawn from its explicitly named genesis group.
    fn resolve_context_spawns(&self, context: &mut ResolveContext<'artifact, '_, '_>) -> BuilderResult<()> {
        for input_index in 0..context.inputs.len() {
            let ResolveInput::Actor(input) = &context.inputs[input_index] else {
                continue;
            };

            let mut spawned_outputs = BTreeMap::new();
            let mut previous_first_output = None;
            for spawn in &input.artifact_entry.spawns {
                let authorizing_input =
                    u16::try_from(input_index).map_err(|_| BuilderError::GenesisAuthorizingInputIndexOverflow(input_index))?;
                let key = GenesisGroupKey { authorizing_input, name: GenesisGroupName::Spawn(spawn.name.clone()) };
                let group = named_genesis_group(context, &key)
                    .ok_or_else(|| BuilderError::MissingSpawnGroup(input_index, spawn.name.clone()))?;
                let first_output = group.output_indices[0];
                if previous_first_output.is_some_and(|previous| previous >= first_output) {
                    return Err(BuilderError::InvalidSpawnGroup(
                        spawn.name.clone(),
                        "spawned genesis subgroups must appear in the input's `spawns` clause order (by first output index)"
                            .to_string(),
                    ));
                }
                previous_first_output = Some(first_output);
                spawned_outputs.extend(self.resolve_spawn_group(context, input, spawn, &group)?);
            }

            let ResolveInput::Actor(input) = &mut context.inputs[input_index] else { unreachable!() };
            input.spawned_outputs = Some(spawned_outputs);
        }
        Ok(())
    }

    /// Validate one explicitly named genesis group against a spawn declaration.
    ///
    /// Partition the genesis outputs in transaction order. Each singleton
    /// takes one output; the range takes the rest at its declared position.
    fn resolve_spawn_group(
        &self,
        context: &ResolveContext<'artifact, '_, '_>,
        input: &ResolveActorInput<'artifact, '_, '_>,
        spawn: &SpawnArtifact,
        group: &GenesisGroup,
    ) -> BuilderResult<ResolvedSpawnOutputs> {
        let found = group.output_indices.len();
        let range_len = if let Some(range) = spawn.outputs.iter().find(|output| !output.cardinality.is_one()) {
            let (minimum, maximum) = cardinality_bounds(range.cardinality).expect("checked spawn cardinality");
            let singletons = spawn.outputs.len() - 1;
            let (minimum, maximum) = (minimum + singletons, maximum + singletons);
            if !(minimum..=maximum).contains(&found) {
                return Err(BuilderError::InvalidSpawnGroup(
                    spawn.name.clone(),
                    format!("range `{}` requires {minimum}..={maximum} total genesis outputs, found {found}", range.name),
                ));
            }
            found - singletons
        } else if found != spawn.outputs.len() {
            return Err(BuilderError::InvalidSpawnGroup(
                spawn.name.clone(),
                format!("expected {} outputs, found {found}", spawn.outputs.len()),
            ));
        } else {
            0
        };

        let mut spawned_outputs = BTreeMap::new();
        let mut remaining = group.output_indices.as_slice();
        for output in &spawn.outputs {
            let count = if output.cardinality.is_one() { 1 } else { range_len };
            let (indices, rest) = remaining.split_at(count);
            remaining = rest;
            let resolved = if output.cardinality.is_one() {
                let output_index = indices[0];
                let actor = self.resolve_spawn_output(input, spawn, output, output_index, &context.outputs[output_index])?;
                SpawnedOutputContext::One {
                    app: artifact_app_alias(&actor.contract.artifact.app),
                    actor: actor.contract.name.to_string(),
                    output_index,
                }
            } else {
                let mut first_actor = None;
                for &output_index in indices {
                    let actor = self.resolve_spawn_output(input, spawn, output, output_index, &context.outputs[output_index])?;
                    first_actor
                        .get_or_insert_with(|| (artifact_app_alias(&actor.contract.artifact.app), actor.contract.name.to_string()));
                }
                SpawnedOutputContext::Range { indices: indices.to_vec(), first_actor }
            };
            spawned_outputs.insert((spawn.name.clone(), output.name.clone()), resolved);
        }
        Ok(spawned_outputs)
    }

    fn resolve_spawn_output<'output>(
        &self,
        input: &ResolveActorInput<'artifact, '_, '_>,
        spawn: &SpawnArtifact,
        output: &SpawnOutputArtifact,
        output_index: usize,
        resolved_output: &'output ResolvedOutput<'artifact>,
    ) -> BuilderResult<&'output ResolvedActor<'artifact>> {
        let ResolvedOutputOwner::Actor(actor) = &resolved_output.owner else {
            return Err(BuilderError::InvalidSpawnGroup(
                spawn.name.clone(),
                format!("output `{}` at transaction index {output_index} has no actor metadata", output.name),
            ));
        };
        let actor_name = actor.contract.name;
        let target_matches = if let Some(ActorTargetArtifact::StaticActor { app, actor: target_actor }) = &output.target {
            let expected = self.observed_contract_ref(input.artifact, app, target_actor)?;
            actor.contract.artifact.app == expected.artifact.app
                && actor_name == expected.name
                && actor.contract.contract.compiled.template_hash == expected.contract.compiled.template_hash
        } else if input.artifact.argent.actors.contains_key(&output.actor) {
            let expected = self.contract_in_artifact(input.artifact, &output.actor)?;
            let same_target = actor.contract.artifact.app == input.artifact.app && actor_name == output.actor;
            same_target && actor.contract.contract.compiled.template_hash == expected.compiled.template_hash
        } else {
            let expected = dynamic_spawn_actor_type_handle(input, &output.actor)?;
            let found = match self.actor_type_template_for_observed_state(
                input.artifact,
                actor.contract.artifact,
                actor_name,
                &output.state,
            ) {
                Ok(template) => template.hash,
                Err(BuilderError::MissingActorTypeHandle { .. }) => {
                    return Err(BuilderError::InvalidSpawnGroup(
                        spawn.name.clone(),
                        format!(
                            "output `{}` actor `{}::{actor_name}` does not expose actor_type<{}>",
                            output.name,
                            artifact_app_alias(&actor.contract.artifact.app),
                            output.state
                        ),
                    ));
                }
                Err(error) => return Err(error),
            };
            found == expected.as_slice()
        };
        if !target_matches {
            return Err(BuilderError::InvalidSpawnGroup(
                spawn.name.clone(),
                format!(
                    "output `{}` actor `{}::{actor_name}` does not match `{}`",
                    output.name,
                    artifact_app_alias(&actor.contract.artifact.app),
                    output.actor
                ),
            ));
        }
        Ok(actor)
    }

    /// Omit only static bytes the compiler marks as used by current outputs alone.
    fn unused_output_template_actors(
        outputs: &[ResolvedOutput<'artifact>],
        input_index: usize,
        input: &ResolveActorInput<'artifact, '_, '_>,
    ) -> Vec<&'artifact str> {
        let Some(covenant_id) = input.source.utxo.covenant_id else { return Vec::new() };
        let mut candidates = BTreeSet::new();
        for hidden in &input.artifact_entry.hidden_params {
            if hidden.usage != HiddenParamUsage::CurrentOutputsOnly
                || !matches!(
                    hidden.purpose,
                    HiddenParamPurposeArtifact::TemplatePrefixBytes | HiddenParamPurposeArtifact::TemplateSuffixBytes
                )
            {
                continue;
            }
            let HiddenParamSubjectArtifact::Actor { actor } = &hidden.subject else { continue };
            candidates.insert(actor.as_str());
        }
        if candidates.is_empty() {
            return Vec::new();
        }

        let mut required = BTreeSet::new();
        for output in outputs {
            // Genesis and other inputs' continuations do not use this input's witnesses.
            let ResolvedOutputBinding::Existing(binding) = output.binding else { continue };
            if usize::from(binding.authorizing_input) != input_index || binding.covenant_id != covenant_id {
                continue;
            }
            let ResolvedOutputOwner::Actor(actor) = &output.owner else {
                // A raw script may be any declared successor. Keep its witnesses.
                return Vec::new();
            };
            required.insert((actor.contract.artifact.app.as_str(), actor.contract.name));
        }
        // CurrentOutputsOnly targets belong to this input's app,
        // so candidates only need to store their contract names.
        candidates.retain(|actor| !required.contains(&(input.artifact.app.as_str(), *actor)));
        candidates.into_iter().collect()
    }

    /// Resolve compiler-generated arguments from artifact-local routes and the
    /// concrete observed actors selected by the transaction.
    fn resolve_context_hidden_args(&self, context: &mut ResolveContext<'artifact, '_, '_>) -> BuilderResult<()> {
        for (input_index, input) in context.inputs.iter_mut().enumerate() {
            let ResolveInput::Actor(input) = input else {
                continue;
            };
            let omitted_template_actors = Self::unused_output_template_actors(&context.outputs, input_index, input);
            let args = input.args.as_ref().expect("argument resolution precedes hidden-argument resolution");
            let observations = input.observations.as_ref().expect("observation resolution precedes hidden-argument resolution");
            let spawned_outputs = input.spawned_outputs.as_ref().expect("spawn resolution precedes hidden-argument resolution");
            input.hidden_args = Some(self.resolve_hidden_args_in_artifact(
                input.contract_ref(),
                input.artifact_entry,
                &args.template_selectors,
                HiddenArgContexts {
                    input_values: input.actor_type_values(),
                    observed: Some(observations),
                    spawned: Some(spawned_outputs),
                    omitted_template_actors: &omitted_template_actors,
                },
            )?);
        }

        Ok(())
    }

    /// Enforce the current-covenant input shape carried by leader-actor metadata.
    ///
    /// A leader entry of a leader actor may share its covenant ID only with
    /// the sum of its declared singleton and ranged consumes. The generated
    /// script enforces the same interval; this pass reports the source-level
    /// reason before callbacks and script execution obscure it.
    fn validate_leader_actor_input_counts(&self, context: &ResolveContext<'artifact, '_, '_>) -> BuilderResult<()> {
        for (input_index, input) in context.inputs.iter().enumerate() {
            let ResolveInput::Actor(input) = input else {
                continue;
            };
            if input.artifact_entry.kind != EntryKindArtifact::Leader {
                continue;
            }
            if input.actor.leader_for.is_empty() {
                continue;
            }
            let Some(covenant_id) = input.source.utxo.covenant_id else {
                continue;
            };

            let (minimum, maximum) = input
                .artifact_entry
                .consumes
                .iter()
                .try_fold((1usize, 1usize), |(minimum, maximum), consume| {
                    let (consume_minimum, consume_maximum) = cardinality_bounds(consume.cardinality)?;
                    Some((minimum.checked_add(consume_minimum)?, maximum.checked_add(consume_maximum)?))
                })
                .ok_or_else(|| BuilderError::InvalidTransition {
                    actor: input.source.actor.to_string(),
                    entry: input.source.entry.name.clone(),
                    message: "artifact contains invalid or overflowing consume cardinality".to_string(),
                })?;
            let found = context
                .inputs
                .iter()
                .filter(|candidate| match candidate {
                    ResolveInput::Actor(candidate) => candidate.source.utxo.covenant_id == Some(covenant_id),
                    ResolveInput::Ordinary(candidate) => candidate.utxo.covenant_id == Some(covenant_id),
                })
                .count();
            if found < minimum || found > maximum {
                let leader_for = input.actor.leader_for.iter().map(|reason| format!("{}::{}", reason.actor, reason.entry)).collect();
                if minimum == maximum {
                    return Err(BuilderError::LeaderActorInputCountMismatch {
                        input_index,
                        actor: input.source.actor.to_string(),
                        entry: input.source.entry.name.clone(),
                        expected: minimum,
                        found,
                        leader_for,
                    });
                }
                return Err(BuilderError::LeaderActorInputCardinalityMismatch {
                    input_index,
                    actor: input.source.actor.to_string(),
                    entry: input.source.entry.name.clone(),
                    minimum,
                    maximum,
                    found,
                    leader_for,
                });
            }
        }
        Ok(())
    }

    /// Build, validate, and finalize the transaction described by `context`.
    ///
    /// Artifact-local routes and concrete observed actors supply all
    /// compiler-generated witness arguments. Unused static output-template bytes
    /// are omitted when no other declared use needs them. ABI positions are unchanged.
    pub fn build(&self, context: &TxContext<'_>) -> BuilderResult<Transaction> {
        let mut context = self.bind_context(context)?;
        let unsigned = self.unsigned_transaction(&context)?;
        self.validate_leader_actor_input_counts(&context)?;
        self.resolve_context_args(&mut context, &unsigned)?;
        self.resolve_context_observations(&mut context, &unsigned)?;
        self.resolve_context_spawns(&mut context)?;
        self.resolve_context_hidden_args(&mut context)?;
        let mut signature_scripts = Vec::with_capacity(context.inputs.len());
        let script_limit = silverscript_abi::MAX_SIGNATURE_SCRIPT_LEN.min(kaspa_txscript::MAX_SCRIPTS_SIZE);

        for (input_index, input) in context.inputs.iter().enumerate() {
            let signature_script = match input {
                ResolveInput::Actor(input) => {
                    let mut args = input.args.as_ref().expect("argument resolution precedes sigscript construction").values.clone();
                    args.extend(
                        input
                            .hidden_args
                            .as_ref()
                            .expect("hidden-argument resolution precedes sigscript construction")
                            .iter()
                            .cloned(),
                    );
                    let abi_script = encode_entry_sig_script(
                        &input.artifact.sil_abi,
                        input.contract_name,
                        input.contract,
                        &input.artifact_entry.abi.entry,
                        input.sil_entry,
                        &args,
                    )?;
                    pay_to_script_hash_signature_script_with_flags(
                        self.redeem_script_for_contract(input.contract_ref(), input.source.state.clone())?,
                        abi_script,
                        covenant_engine_flags(),
                    )?
                }
                ResolveInput::Ordinary(input) => match &input.signature_script {
                    InputSigScript::Static(script) => script.clone(),
                    InputSigScript::WithTransaction(build) => {
                        build(&unsigned, input_index).map_err(|source| BuilderError::InputSigScriptCallback { input_index, source })?
                    }
                },
            };
            if let ResolveInput::Actor(input) = input
                && input.artifact_entry.dispatch_bus.is_some()
                && signature_script.len() > script_limit
            {
                return Err(BuilderError::InvalidTransition {
                    actor: input.source.actor.to_string(),
                    entry: input.source.entry.name.clone(),
                    message: format!("signature script of {} bytes exceeds the limit of {script_limit}", signature_script.len()),
                });
            }
            signature_scripts.push(signature_script);
        }

        let mut transaction = unsigned.tx;
        for (input, signature_script) in transaction.inputs.iter_mut().zip(signature_scripts) {
            input.signature_script = signature_script;
        }
        let entries =
            unsigned.entries.into_iter().map(|entry| entry.expect("context transaction inputs always carry UTXO entries")).collect();
        execute_transaction_with_covenants(&mut transaction, entries)?;
        Ok(transaction)
    }
}

fn cardinality_bounds(cardinality: CardinalityArtifact) -> Option<(usize, usize)> {
    match cardinality {
        CardinalityArtifact::One => Some((1, 1)),
        CardinalityArtifact::Range { minimum, maximum } if 0 <= minimum && minimum <= maximum => {
            Some((usize::try_from(minimum).ok()?, usize::try_from(maximum).ok()?))
        }
        CardinalityArtifact::Range { .. } => None,
    }
}

/// Collect one explicitly named genesis group in global output order.
fn named_genesis_group(context: &ResolveContext<'_, '_, '_>, key: &GenesisGroupKey) -> Option<GenesisGroup> {
    let output_indices = context
        .outputs
        .iter()
        .enumerate()
        .filter_map(|(output_index, output)| match &output.binding {
            ResolvedOutputBinding::Genesis { binding, group }
                if binding.authorizing_input == key.authorizing_input && group == &key.name =>
            {
                Some(output_index)
            }
            _ => None,
        })
        .collect::<Vec<_>>();
    (!output_indices.is_empty()).then_some(GenesisGroup { output_indices })
}

/// Resolve a spawn actor expression from the input's source state or user
/// arguments into its concrete 32-byte actor-type handle.
fn dynamic_spawn_actor_type_handle(input: &ResolveActorInput<'_, '_, '_>, actor: &str) -> BuilderResult<Vec<u8>> {
    let Some(ArtifactValue::Bytes(handle)) = input.actor_type_values().get(actor) else {
        return Err(BuilderError::InvalidTransition {
            actor: input.source.actor.to_string(),
            entry: input.source.entry.name.clone(),
            message: format!("spawn actor expression `{actor}` does not resolve to an actor-type handle"),
        });
    };
    if handle.len() != 32 {
        return Err(BuilderError::InvalidTransition {
            actor: input.source.actor.to_string(),
            entry: input.source.entry.name.clone(),
            message: format!("spawn actor expression `{actor}` resolved to {} bytes, expected 32", handle.len()),
        });
    }
    Ok(handle.clone())
}

fn observed_covenant_id(input: &ActorInput<'_>, args: &[ArtifactValue], observe: &ObserveArtifact) -> BuilderResult<Hash> {
    let value = match &observe.covenant_id_source {
        CovenantIdSourceArtifact::StateField { field } => input.state.get(field).ok_or_else(|| BuilderError::InvalidTransition {
            actor: input.actor.to_string(),
            entry: input.entry.name.clone(),
            message: format!("observe `{}` references missing state field `{field}`", observe.name),
        })?,
        CovenantIdSourceArtifact::EntryArgument { index } => args.get(*index).ok_or_else(|| BuilderError::InvalidTransition {
            actor: input.actor.to_string(),
            entry: input.entry.name.clone(),
            message: format!("observe `{}` references missing entry argument {index}", observe.name),
        })?,
    };
    let ArtifactValue::Bytes(bytes) = value else {
        return Err(BuilderError::InvalidObservedCovenantId { observe: observe.name.clone() });
    };
    let bytes: [u8; 32] =
        bytes.as_slice().try_into().map_err(|_| BuilderError::InvalidObservedCovenantId { observe: observe.name.clone() })?;
    Ok(Hash::from_bytes(bytes))
}

fn resolve_observation(
    context: &ResolveContext<'_, '_, '_>,
    unsigned: &MutableTransaction<Transaction>,
    observe: &ObserveArtifact,
    covenant_id: Hash,
) -> BuilderResult<ObservedCovenantContext> {
    let matching_inputs = matching_observed_inputs(context, covenant_id);
    let input_range_len = observed_range_len(&observe.name, Side::In, &observe.inputs, matching_inputs.len())?;
    let matching_outputs = matching_observed_outputs(unsigned, covenant_id);
    let output_range_len = observed_range_len(&observe.name, Side::Out, &observe.outputs, matching_outputs.len())?;

    let mut app = None;
    let inputs = resolve_observed_members(&observe.inputs, matching_inputs, input_range_len, |declaration, index| {
        resolve_observed_input(&observe.name, declaration, index, &context.inputs[index], &mut app)
    })?;
    let outputs = resolve_observed_members(&observe.outputs, matching_outputs, output_range_len, |declaration, index| {
        resolve_observed_output(&observe.name, declaration, index, &context.outputs[index], &mut app)
    })?;

    Ok(ObservedCovenantContext { app, inputs, outputs })
}

fn resolve_observed_members<T>(
    declarations: &[ObservedActorArtifact],
    matching_indices: Vec<usize>,
    range_len: usize,
    mut resolve: impl FnMut(&ObservedActorArtifact, usize) -> BuilderResult<T>,
) -> BuilderResult<BTreeMap<String, Vec<T>>> {
    // Assign covenant members in transaction order to declarations in source order.
    // A range takes its share of the group before any trailing singletons.
    let mut indices = matching_indices.into_iter();
    declarations
        .iter()
        .map(|declaration| {
            let count = if declaration.cardinality.is_one() { 1 } else { range_len };
            let members = indices.by_ref().take(count).map(|index| resolve(declaration, index)).collect::<BuilderResult<_>>()?;
            Ok((declaration.name.clone(), members))
        })
        .collect()
}

fn observed_range_len(observe: &str, side: Side, declarations: &[ObservedActorArtifact], found: usize) -> BuilderResult<usize> {
    let Some(range) = declarations.iter().find(|actor| !actor.cardinality.is_one()) else {
        require_observed_count(observe, side, declarations.len(), found)?;
        return Ok(0);
    };
    // Artifact checks guarantee at most one range with valid bounds per section.
    let (minimum, maximum) = cardinality_bounds(range.cardinality).expect("checked observed cardinality");
    let singleton_count = declarations.len() - 1;
    let (minimum, maximum) = (minimum + singleton_count, maximum + singleton_count);
    if !(minimum..=maximum).contains(&found) {
        return Err(BuilderError::ObservedCardinalityMismatch {
            observe: observe.to_string(),
            side,
            handle: range.name.clone(),
            minimum,
            maximum,
            found,
        });
    }
    Ok(found - singleton_count)
}

fn matching_observed_inputs(context: &ResolveContext<'_, '_, '_>, covenant_id: Hash) -> Vec<usize> {
    context
        .inputs
        .iter()
        .enumerate()
        .filter(|(_, candidate)| match candidate {
            ResolveInput::Actor(candidate) => candidate.source.utxo.covenant_id == Some(covenant_id),
            ResolveInput::Ordinary(candidate) => candidate.utxo.covenant_id == Some(covenant_id),
        })
        .map(|(index, _)| index)
        .collect()
}

fn matching_observed_outputs(unsigned: &MutableTransaction<Transaction>, covenant_id: Hash) -> Vec<usize> {
    unsigned
        .tx
        .outputs
        .iter()
        .enumerate()
        .filter_map(|(index, output)| {
            let binding = output.covenant?;
            let authorizer = unsigned.entries.get(usize::from(binding.authorizing_input))?.as_ref()?;
            // OpCovOutputCount/Idx include continuations, not genesis outputs.
            (binding.covenant_id == covenant_id && authorizer.covenant_id == Some(covenant_id)).then_some(index)
        })
        .collect()
}

fn require_observed_count(observe: &str, side: Side, expected: usize, found: usize) -> BuilderResult<()> {
    if found != expected {
        return Err(BuilderError::ObservedCountMismatch { observe: observe.to_string(), side, expected, found });
    }
    Ok(())
}

fn resolve_observed_input(
    observe: &str,
    declaration: &ObservedActorArtifact,
    index: usize,
    candidate: &ResolveInput<'_, '_, '_>,
    app: &mut Option<String>,
) -> BuilderResult<ObservedInput> {
    let ResolveInput::Actor(candidate) = candidate else {
        return Err(BuilderError::MissingObservedActorMetadata {
            observe: observe.to_string(),
            side: Side::In,
            handle: declaration.name.clone(),
            index,
        });
    };
    merge_observed_app(observe, app, &artifact_app_alias(&candidate.artifact.app))?;
    Ok(ObservedInput {
        actor: candidate.source.actor.actor.clone(),
        state: candidate.source.state.clone(),
        utxo: candidate.source.utxo.clone(),
    })
}

fn resolve_observed_output(
    observe: &str,
    declaration: &ObservedActorArtifact,
    index: usize,
    candidate: &ResolvedOutput<'_>,
    app: &mut Option<String>,
) -> BuilderResult<ObservedOutput> {
    let ResolvedOutputOwner::Actor(actor) = &candidate.owner else {
        return Err(BuilderError::MissingObservedActorMetadata {
            observe: observe.to_string(),
            side: Side::Out,
            handle: declaration.name.clone(),
            index,
        });
    };
    merge_observed_app(observe, app, &artifact_app_alias(&actor.contract.artifact.app))?;
    Ok(ObservedOutput { actor: actor.contract.name.to_string(), state: actor.state.clone() })
}

fn merge_observed_app(observe: &str, app: &mut Option<String>, candidate: &str) -> BuilderResult<()> {
    match app {
        Some(expected) if expected != candidate => Err(BuilderError::ObservedAppMismatch {
            observe: observe.to_string(),
            expected: expected.clone(),
            found: candidate.to_string(),
        }),
        Some(_) => Ok(()),
        None => {
            *app = Some(candidate.to_string());
            Ok(())
        }
    }
}

#[cfg(test)]
mod tests {
    use std::{cell::Cell, collections::BTreeMap};

    use argent_artifact::{
        ARTIFACT_SCHEMA_VERSION, ActorAbiRefArtifact, ActorArtifact, ArgentArtifact, CardinalityArtifact, CompiledContractArtifact,
        ConsumeArtifact, DispatchTag, EmitArtifact, EntryAbiRefArtifact, EntryArtifact, EntryKindArtifact, EntryRefArtifact,
        GeneratorArtifact, InterfaceSetArtifact, RuntimeFieldArtifact, RuntimeStateArtifact, SIL_ABI_SCHEMA_VERSION, SilAbiArtifact,
        SilContractArtifact, SilEntryArtifact, StateSpanArtifact, TemplatePlanArtifact, TemplateSelectorArtifact, TypeArtifact,
        dispatch::{BUS_PARAMETER, DISPATCH_CODEC_VERSION, DispatchMethod, DispatchStatement, DispatchType, bus_parameter_name},
    };
    use kaspa_consensus_core::{
        Hash,
        subnets::SubnetworkId,
        tx::{CovenantBinding, ScriptPublicKey, TransactionId, TransactionOutpoint, UtxoEntry},
    };

    use super::*;
    use crate::{ArgValue, ArtifactBundle, ArtifactValue, EntryCall, InputSigScript, actor, state_with, try_state_with};

    fn artifact(app: &str, actor: &str, entry: &str) -> Artifact {
        artifact_with_entry(app, actor, entry, Vec::new(), Vec::new())
    }

    fn artifact_with_entry(
        app: &str,
        actor: &str,
        entry: &str,
        params: Vec<argent_artifact::ParamArtifact>,
        template_selectors: Vec<TemplateSelectorArtifact>,
    ) -> Artifact {
        let state = format!("{actor}State");
        let runtime_state = RuntimeStateArtifact {
            source: "State".to_string(),
            fields: vec![RuntimeFieldArtifact { name: "count".to_string(), ty: TypeArtifact::Int }],
        };
        let codec_abi = SilAbiArtifact {
            schema_version: SIL_ABI_SCHEMA_VERSION,
            compiler_version: "test".to_string(),
            structs: BTreeMap::new(),
            contracts: BTreeMap::new(),
        };
        let state_script = silverscript_abi::encode_runtime_state_script(
            &codec_abi,
            &runtime_state,
            &BTreeMap::from([("count".to_string(), ArtifactValue::Int(0))]),
        )
        .expect("test runtime state encodes");
        let template_hash = silverscript_abi::template_hash(&[], &[]);
        let template_id = format!("template/{}", actor.to_ascii_lowercase());
        let template_symbol = format!("gen__{}_template", actor.to_ascii_lowercase());
        let mut artifact = Artifact {
            schema_version: ARTIFACT_SCHEMA_VERSION,
            id: String::new(),
            generator: GeneratorArtifact { name: "test".to_string(), version: "0".to_string() },
            app: app.to_string(),
            dependencies: BTreeMap::new(),
            root: "app.ag".to_string(),
            modules: Vec::new(),
            argent: ArgentArtifact {
                dispatch_methods: Vec::new(),
                open_lineage: false,
                template_plan: TemplatePlanArtifact {
                    templates: BTreeMap::from([(
                        template_id,
                        argent_artifact::TemplateReceiptArtifact {
                            actor: actor.to_string(),
                            contract: actor.to_string(),
                            symbol: template_symbol,
                            sil_template_hash: template_hash,
                            fixed_p2sh: None,
                            actor_type_handle: argent_artifact::ActorTypeHandleArtifact {
                                state: state.clone(),
                                context_fields: Vec::new(),
                                template: argent_artifact::ActorTemplateArtifact {
                                    prefix: Vec::new(),
                                    suffix: Vec::new(),
                                    hash: template_hash,
                                },
                            },
                        },
                    )]),
                    ..TemplatePlanArtifact::default()
                },
                interfaces: InterfaceSetArtifact::default(),
                states: BTreeMap::from([(
                    state.clone(),
                    argent_artifact::ArgentStateArtifact {
                        fields: vec![argent_artifact::ArgentFieldArtifact {
                            name: "count".to_string(),
                            ty: TypeArtifact::Int,
                            source_type: None,
                            virtual_slot: false,
                        }],
                    },
                )]),
                state_expansions: BTreeMap::new(),
                actor_enums: BTreeMap::new(),
                actors: BTreeMap::from([(
                    actor.to_string(),
                    ActorArtifact {
                        state: state.clone(),
                        abi: ActorAbiRefArtifact { contract: actor.to_string() },
                        leader_for: Vec::new(),
                        entries: BTreeMap::from([(
                            entry.to_string(),
                            EntryArtifact {
                                kind: EntryKindArtifact::Leader,
                                abi: EntryAbiRefArtifact { contract: actor.to_string(), entry: entry.to_string() },
                                hidden_params: Vec::new(),
                                dispatch_bus: None,
                                template_selectors,
                                observes: Vec::new(),
                                spawns: Vec::new(),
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
                contracts: BTreeMap::from([(
                    actor.to_string(),
                    SilContractArtifact {
                        source_path: format!("sil/{actor}.sil"),
                        runtime_state,
                        entries: BTreeMap::from([(
                            entry.to_string(),
                            SilEntryArtifact { dispatch_tag: DispatchTag::from([0; 4]), params },
                        )]),
                        cov_decl_to_abi: BTreeMap::new(),
                        delegate_entry_abi: None,
                        compiled: CompiledContractArtifact {
                            bytecode: state_script.clone(),
                            template_hash,
                            state_span: StateSpanArtifact { offset: 0, len: state_script.len() },
                        },
                    },
                )]),
            },
        };
        artifact.argent.interfaces.exports = artifact.compute_exported_actor_interfaces().expect("test exported interfaces compute");
        artifact.id = artifact.computed_id_hex().expect("test artifact id computes");
        artifact
    }

    fn dispatch_artifact() -> Artifact {
        let method = DispatchMethod {
            version: DISPATCH_CODEC_VERSION,
            interface: "Service".to_string(),
            method: "read".to_string(),
            params: vec![DispatchType::Int],
            result: DispatchType::Int,
        };
        let mut artifact = artifact_with_entry(
            "primary",
            "Counter",
            "serve",
            vec![
                argent_artifact::ParamArtifact { name: bus_parameter_name(0), ty: TypeArtifact::Bytes },
                argent_artifact::ParamArtifact { name: "delta".to_string(), ty: TypeArtifact::Int },
            ],
            Vec::new(),
        );
        artifact.argent.dispatch_methods.push(method.clone());
        let entries = &mut artifact.argent.actors.get_mut("Counter").unwrap().entries;
        let mut empty_entry = entries["serve"].clone();
        empty_entry.abi.entry = "ping".to_string();
        empty_entry.dispatch_bus = Some(DispatchBus::Empty);
        entries.insert("ping".to_string(), empty_entry);
        entries.get_mut("serve").unwrap().dispatch_bus = Some(DispatchBus::Serve { method });
        artifact.sil_abi.contracts.get_mut("Counter").unwrap().entries.insert(
            "ping".to_string(),
            SilEntryArtifact {
                dispatch_tag: DispatchTag::from([1, 0, 0, 0]),
                params: vec![argent_artifact::ParamArtifact { name: BUS_PARAMETER.to_string(), ty: TypeArtifact::Bytes }],
            },
        );
        artifact.argent.interfaces.exports = artifact.compute_exported_actor_interfaces().expect("test exported interfaces compute");
        artifact.id = artifact.computed_id_hex().expect("test artifact id computes");
        artifact
    }

    fn state(count: i64) -> BTreeMap<String, ArtifactValue> {
        BTreeMap::from([("count".to_string(), ArtifactValue::Int(count))])
    }

    fn outpoint(byte: u8) -> TransactionOutpoint {
        TransactionOutpoint::new(TransactionId::from_bytes([byte; 32]), 0)
    }

    fn resolved_args<'a>(context: &'a ResolveContext<'_, '_, '_>, input_index: usize) -> Option<&'a ResolvedEntryArgs> {
        match &context.inputs[input_index] {
            ResolveInput::Actor(input) => input.args.as_ref(),
            ResolveInput::Ordinary(_) => None,
        }
    }

    #[test]
    fn observed_output_membership_excludes_genesis() {
        let continuation_id = Hash::from_bytes([0x11; 32]);
        let spk = ScriptPublicKey::default();
        let continuation = TransactionOutput::with_covenant(100, spk.clone(), Some(CovenantBinding::new(0, continuation_id)));
        let mut genesis = TransactionOutput::new(100, spk.clone());
        let genesis_id = rk_hashing::covenant_id(outpoint(2), [(1, &genesis)].into_iter());
        genesis.covenant = Some(CovenantBinding::new(1, genesis_id));
        let tx = TxBuilder::transaction(
            vec![TxBuilder::transaction_input(outpoint(1), Vec::new()), TxBuilder::transaction_input(outpoint(2), Vec::new())],
            vec![continuation, genesis],
        );
        let unsigned = MutableTransaction::with_entries(
            tx,
            vec![UtxoEntry::new(100, spk.clone(), 0, false, Some(continuation_id)), UtxoEntry::new(100, spk, 0, false, None)],
        );
        assert_eq!(matching_observed_outputs(&unsigned, continuation_id), [0]);
        assert!(matching_observed_outputs(&unsigned, genesis_id).is_empty());
    }

    #[test]
    fn unsigned_transaction_materializes_ordered_primary_qualified_and_ordinary_items() {
        let primary = artifact("primary", "Counter", "bump");
        let attached = artifact("asset", "Reserve", "move");
        let bundle =
            ArtifactBundle::new(&primary).expect("primary artifact builds").with_app("asset", &attached).expect("app attaches");
        let builder = TxBuilder::from_bundle(&bundle).expect("builder accepts bundle");
        let counter_id = Hash::from_bytes([0x11; 32]);
        let reserve_id = Hash::from_bytes([0x22; 32]);
        let counter_utxo = builder.covenant_utxo("Counter", state(2), 1_000, 0, false, Some(counter_id)).expect("counter UTXO builds");
        let reserve_utxo =
            builder.covenant_utxo("asset::Reserve", state(7), 2_000, 0, false, Some(reserve_id)).expect("reserve UTXO builds");
        let ordinary_utxo = UtxoEntry::new(500, ScriptPublicKey::default(), 0, false, None);
        let args_called = Cell::new(false);
        let script_called = Cell::new(false);

        let context = TxContext::new()
            .actor_input(
                "Counter",
                state(2),
                EntryCall::new("bump").args_with(|_, _| {
                    args_called.set(true);
                    vec![ArgValue::Value(ArtifactValue::Int(1))]
                }),
                outpoint(1),
                counter_utxo.clone(),
                11,
            )
            .input(
                outpoint(2),
                ordinary_utxo.clone(),
                InputSigScript::with_transaction(|_, _| {
                    script_called.set(true);
                    vec![0xaa]
                }),
                12,
            )
            .actor_input("asset::Reserve", state(7), "move", outpoint(3), reserve_utxo.clone(), 13)
            .actor_output("Counter", state(3), CovenantBinding::new(0, counter_id), 900)
            .output(ScriptPublicKey::default(), Some(CovenantBinding::new(0, counter_id)), 100)
            .actor_output("asset::Reserve", state(8), CovenantBinding::new(2, reserve_id), 2_000)
            .lock_time(14)
            .lane(SubnetworkId::from_namespace([1, 2, 3, 4]), 15)
            .payload([0xaa, 0xbb]);

        let resolved = builder.bind_context(&context).expect("context binds");
        assert!(matches!(&resolved.inputs[0], ResolveInput::Actor(input) if artifact_app_alias(&input.artifact.app) == "primary"));
        assert!(matches!(&resolved.inputs[2], ResolveInput::Actor(input) if artifact_app_alias(&input.artifact.app) == "asset"));
        assert!(
            matches!(&resolved.outputs[0].owner, ResolvedOutputOwner::Actor(actor) if artifact_app_alias(&actor.contract.artifact.app) == "primary")
        );
        assert!(
            matches!(&resolved.outputs[2].owner, ResolvedOutputOwner::Actor(actor) if artifact_app_alias(&actor.contract.artifact.app) == "asset")
        );

        let unsigned = builder.unsigned_transaction(&resolved).expect("context materializes");

        assert_eq!(unsigned.tx.version, TX_VERSION_TOCCATA);
        assert_eq!(unsigned.tx.inputs.len(), 3);
        assert!(unsigned.tx.inputs.iter().all(|input| input.signature_script.is_empty()));
        assert_eq!(unsigned.tx.inputs[0].previous_outpoint, outpoint(1));
        assert_eq!(unsigned.tx.inputs[1].previous_outpoint, outpoint(2));
        assert_eq!(unsigned.tx.inputs[2].previous_outpoint, outpoint(3));
        assert_eq!(unsigned.tx.inputs.iter().map(|input| input.sequence).collect::<Vec<_>>(), vec![11, 12, 13]);
        assert_eq!(unsigned.tx.lock_time, 14);
        assert_eq!(unsigned.tx.subnetwork_id, SubnetworkId::from_namespace([1, 2, 3, 4]));
        assert_eq!(unsigned.tx.gas, 15);
        assert_eq!(unsigned.tx.payload, [0xaa, 0xbb]);
        assert_eq!(unsigned.entries, vec![Some(counter_utxo), Some(ordinary_utxo), Some(reserve_utxo)]);
        assert_eq!(
            unsigned.tx.outputs[0].script_public_key,
            builder
                .covenant_utxo("Counter", state(3), 900, 0, false, Some(counter_id))
                .expect("counter output script builds")
                .script_public_key
        );
        assert_eq!(
            unsigned.tx.outputs[2].script_public_key,
            builder
                .covenant_utxo("asset::Reserve", state(8), 2_000, 0, false, Some(reserve_id))
                .expect("reserve output script builds")
                .script_public_key
        );
        assert_eq!(unsigned.tx.outputs[0].covenant, Some(CovenantBinding::new(0, counter_id)));
        assert_eq!(unsigned.tx.outputs[1].covenant, Some(CovenantBinding::new(0, counter_id)));
        assert_eq!(unsigned.tx.outputs[2].covenant, Some(CovenantBinding::new(2, reserve_id)));
        assert!(!args_called.get());
        assert!(!script_called.get());
    }

    #[test]
    fn leader_input_validation_accepts_resolved_consume_ranges() {
        let mut artifact = artifact("primary", "Counter", "merge");
        let actor = artifact.argent.actors.get_mut("Counter").expect("Counter actor");
        actor.leader_for.push(EntryRefArtifact { actor: "Peer".to_string(), entry: "join".to_string() });
        actor.entries.get_mut("merge").expect("merge entry").consumes.push(ConsumeArtifact {
            name: "peers".to_string(),
            actor: "Counter".to_string(),
            cardinality: CardinalityArtifact::Range { minimum: 1, maximum: 3 },
        });
        artifact.id = artifact.computed_id_hex().expect("mutated artifact id computes");

        let builder = TxBuilder::new(&artifact).expect("range artifact builds");
        let covenant_id = Hash::from_bytes([0x41; 32]);
        let active = builder.covenant_utxo("Counter", state(0), 1_000, 0, false, Some(covenant_id)).expect("active actor UTXO builds");
        let peer = UtxoEntry::new(100, ScriptPublicKey::default(), 0, false, Some(covenant_id));

        let valid = TxContext::new()
            .actor_input("Counter", state(0), "merge", outpoint(1), active.clone(), 0)
            .input(outpoint(2), peer.clone(), Vec::new(), 0)
            .input(outpoint(3), peer.clone(), Vec::new(), 0);
        let resolved = builder.bind_context(&valid).expect("valid range context binds");
        builder.validate_leader_actor_input_counts(&resolved).expect("two range items are accepted");

        let too_few = TxContext::new().actor_input("Counter", state(0), "merge", outpoint(1), active.clone(), 0);
        let resolved = builder.bind_context(&too_few).expect("short context binds");
        assert!(matches!(
            builder.validate_leader_actor_input_counts(&resolved),
            Err(BuilderError::LeaderActorInputCardinalityMismatch { minimum: 2, maximum: 4, found: 1, .. })
        ));

        let too_many = TxContext::new()
            .actor_input("Counter", state(0), "merge", outpoint(1), active, 0)
            .input(outpoint(2), peer.clone(), Vec::new(), 0)
            .input(outpoint(3), peer.clone(), Vec::new(), 0)
            .input(outpoint(4), peer.clone(), Vec::new(), 0)
            .input(outpoint(5), peer, Vec::new(), 0);
        let resolved = builder.bind_context(&too_many).expect("long context binds");
        assert!(matches!(
            builder.validate_leader_actor_input_counts(&resolved),
            Err(BuilderError::LeaderActorInputCardinalityMismatch { minimum: 2, maximum: 4, found: 5, .. })
        ));
    }

    #[test]
    fn output_state_callback_reads_launch_covenant_id_before_materialization() {
        let artifact = artifact("primary", "Counter", "bump");
        let builder = TxBuilder::new(&artifact).expect("artifact builds");
        let existing_id = Hash::from_bytes([0x31; 32]);
        let calls = Cell::new(0);
        let launch_id = Cell::new(None);
        let authorizing_utxo = UtxoEntry::new(1_000, ScriptPublicKey::default(), 0, false, None);
        let context = TxContext::new()
            .input(outpoint(9), authorizing_utxo, Vec::new(), 0)
            .actor_genesis_output(0, "launch::child", "Counter", state(1), 100)
            .actor_output(
                "Counter",
                state_with(|context| {
                    calls.set(calls.get() + 1);
                    launch_id.set(context.genesis_covenant_id(0, "launch::child"));
                    state(3)
                }),
                CovenantBinding::new(0, existing_id),
                900,
            )
            .genesis_output(0, "launch::child", ScriptPublicKey::default(), 50);

        let resolved = builder.bind_context(&context).expect("deferred state resolves");
        assert_eq!(calls.get(), 1);
        let launch_id = launch_id.get().expect("callback sees launch covenant ID");
        assert!(matches!(&resolved.outputs[1].owner, ResolvedOutputOwner::Actor(actor) if actor.state == state(3)));
        let unsigned = builder.unsigned_transaction(&resolved).expect("resolved state materializes");
        assert_eq!(calls.get(), 1);
        assert_eq!(unsigned.tx.outputs[0].covenant, Some(CovenantBinding::new(0, launch_id)));
        assert_eq!(unsigned.tx.outputs[2].covenant, Some(CovenantBinding::new(0, launch_id)));
        assert_eq!(
            unsigned.tx.outputs[1].script_public_key,
            builder
                .covenant_utxo("Counter", state(3), 900, 0, false, Some(existing_id))
                .expect("expected output script builds")
                .script_public_key
        );
    }

    #[test]
    fn state_context_scopes_genesis_subgroups_by_authorizing_input() {
        let artifact = artifact("primary", "Counter", "bump");
        let builder = TxBuilder::new(&artifact).expect("artifact builds");
        let first = UtxoEntry::new(1_000, ScriptPublicKey::default(), 0, false, None);
        let second = UtxoEntry::new(1_000, ScriptPublicKey::default(), 0, false, None);
        let ids = Cell::new(None);
        let context = TxContext::new()
            .input(outpoint(1), first, Vec::new(), 0)
            .input(outpoint(2), second, Vec::new(), 0)
            .actor_genesis_output(0, "launch::child", "Counter", state(1), 100)
            .actor_genesis_output(1, "launch::child", "Counter", state(1), 100)
            .actor_output(
                "Counter",
                state_with(|context| {
                    ids.set(Some((
                        context.genesis_covenant_id(0, "launch::child").expect("first launch exists"),
                        context.genesis_covenant_id(1, "launch::child").expect("second launch exists"),
                    )));
                    state(2)
                }),
                CovenantBinding::new(0, Hash::from_bytes([0x41; 32])),
                100,
            );

        builder.bind_context(&context).expect("context binds");
        let (first, second) = ids.get().expect("callback sees both launches");
        assert_ne!(first, second);
    }

    #[test]
    fn context_binding_rejects_out_of_range_genesis_authorizing_input() {
        let artifact = artifact("primary", "Counter", "bump");
        let builder = TxBuilder::new(&artifact).expect("artifact builds");
        let context = TxContext::new().actor_genesis_output(1, "launch::child", "Counter", state(1), 100);

        assert!(matches!(
            builder.bind_context(&context),
            Err(BuilderError::GenesisAuthorizingInputOutOfRange { authorizing_input: 1, input_count: 0 })
        ));
    }

    #[test]
    fn output_state_callback_error_reports_output_context() {
        let artifact = artifact("primary", "Counter", "bump");
        let builder = TxBuilder::new(&artifact).expect("artifact builds");
        let covenant_id = Hash::from_bytes([0x31; 32]);
        let fallible = TxContext::new().actor_output(
            "Counter",
            try_state_with(|_| -> Result<_, std::io::Error> { Err(std::io::Error::other("state failed")) }),
            CovenantBinding::new(0, covenant_id),
            900,
        );
        assert!(matches!(
            builder.bind_context(&fallible),
            Err(BuilderError::OutputStateCallback { output_index: 0, actor, .. }) if actor == "Counter"
        ));
    }

    #[test]
    fn genesis_output_rejects_deferred_state_without_calling_it() {
        let artifact = artifact("primary", "Counter", "bump");
        let builder = TxBuilder::new(&artifact).expect("artifact builds");
        let genesis_calls = Cell::new(0);
        let mut genesis = TxContext::new();
        genesis.outputs.push(ContextOutput {
            owner: OutputOwner::Actor {
                actor: ActorPath::primary("Counter"),
                state: state_with(|_| {
                    genesis_calls.set(genesis_calls.get() + 1);
                    state(3)
                }),
            },
            covenant: OutputCovenant::Genesis { authorizing_input: 0, subgroup: "launch::counter".to_string() },
            value: 900,
        });
        assert!(matches!(
            builder.bind_context(&genesis),
            Err(BuilderError::GenesisOutputStateCallback { output_index: 0, actor }) if actor == "Counter"
        ));
        assert_eq!(genesis_calls.get(), 0);
    }

    #[test]
    fn unsigned_transaction_rejects_missing_covenant_id_and_mismatched_state() {
        let artifact = artifact("primary", "Counter", "bump");
        let builder = TxBuilder::new(&artifact).expect("artifact builds");
        let covenant_id = Hash::from_bytes([0x33; 32]);
        let matching_utxo =
            builder.covenant_utxo("Counter", state(2), 1_000, 0, false, Some(covenant_id)).expect("counter UTXO builds");
        let mut unbound_utxo = matching_utxo.clone();
        unbound_utxo.covenant_id = None;

        let missing_id = TxContext::new().actor_input("Counter", state(2), "bump", outpoint(1), unbound_utxo, 0);
        let missing_id = builder.bind_context(&missing_id).expect("context binds");
        assert!(matches!(
            builder.unsigned_transaction(&missing_id),
            Err(BuilderError::MissingActorInputCovenantId { input_index: 0, actor }) if actor == "Counter"
        ));

        let wrong_state = TxContext::new().actor_input("Counter", state(3), "bump", outpoint(1), matching_utxo, 0);
        let wrong_state = builder.bind_context(&wrong_state).expect("context binds");
        assert!(matches!(
            builder.unsigned_transaction(&wrong_state),
            Err(BuilderError::ActorInputScriptMismatch { input_index: 0, actor }) if actor == "Counter"
        ));
    }

    #[test]
    fn context_binding_rejects_unknown_paths_and_entries() {
        let artifact = artifact("primary", "Counter", "bump");
        let builder = TxBuilder::new(&artifact).expect("artifact builds");
        let covenant_id = Hash::from_bytes([0x44; 32]);
        let utxo = builder.covenant_utxo("Counter", state(2), 1_000, 0, false, Some(covenant_id)).expect("counter UTXO builds");

        let unknown_app = TxContext::new().actor_input("missing::Counter", state(2), "bump", outpoint(1), utxo.clone(), 0);
        assert!(matches!(builder.bind_context(&unknown_app), Err(BuilderError::UnknownAppAlias(app)) if app == "missing"));

        let unknown_actor = TxContext::new().actor_input("Missing", state(2), "bump", outpoint(1), utxo.clone(), 0);
        assert!(matches!(builder.bind_context(&unknown_actor), Err(BuilderError::UnknownActor(actor)) if actor == "Missing"));

        let unknown_entry = TxContext::new().actor_input("Counter", state(2), "missing", outpoint(1), utxo, 0);
        assert!(matches!(
            builder.bind_context(&unknown_entry),
            Err(BuilderError::UnknownEntry { actor, entry }) if actor == "Counter" && entry == "missing"
        ));
    }

    #[test]
    fn context_args_resolve_static_and_transaction_dependent_values_by_input_index() {
        let artifact = artifact_with_entry(
            "primary",
            "Counter",
            "bump",
            vec![argent_artifact::ParamArtifact { name: "delta".to_string(), ty: TypeArtifact::Int }],
            Vec::new(),
        );
        let builder = TxBuilder::new(&artifact).expect("artifact builds");
        let covenant_id = Hash::from_bytes([0x55; 32]);
        let counter_utxo =
            builder.covenant_utxo("Counter", state(2), 1_000, 0, false, Some(covenant_id)).expect("counter UTXO builds");
        let ordinary_utxo = UtxoEntry::new(100, ScriptPublicKey::default(), 0, false, None);
        let entry_callback_called = Cell::new(false);
        let ordinary_callback_called = Cell::new(false);
        let context = TxContext::new()
            .actor_input(
                "Counter",
                state(2),
                EntryCall::new("bump").args(vec![ArgValue::Value(ArtifactValue::Int(3))]),
                outpoint(1),
                counter_utxo.clone(),
                0,
            )
            .input(
                outpoint(2),
                ordinary_utxo,
                InputSigScript::with_transaction(|_, _| {
                    ordinary_callback_called.set(true);
                    vec![0xaa]
                }),
                0,
            )
            .actor_input(
                "Counter",
                state(2),
                EntryCall::new("bump").args_with(|tx, input_index| {
                    entry_callback_called.set(true);
                    assert_eq!(input_index, 2);
                    assert_eq!(tx.tx.inputs.len(), 3);
                    assert_eq!(tx.tx.outputs.len(), 1);
                    assert!(tx.entries.iter().all(Option::is_some));
                    assert!(tx.tx.inputs.iter().all(|input| input.signature_script.is_empty()));
                    vec![ArgValue::Value(ArtifactValue::Int(4))]
                }),
                outpoint(3),
                counter_utxo,
                0,
            )
            .actor_output("Counter", state(3), CovenantBinding::new(0, covenant_id), 900);
        let mut resolved = builder.bind_context(&context).expect("context binds");
        let unsigned = builder.unsigned_transaction(&resolved).expect("context materializes");

        builder.resolve_context_args(&mut resolved, &unsigned).expect("arguments resolve");

        assert_eq!(resolved_args(&resolved, 0).expect("input 0 is an actor").values, vec![ArtifactValue::Int(3)]);
        assert!(resolved_args(&resolved, 1).is_none());
        assert_eq!(resolved_args(&resolved, 2).expect("input 2 is an actor").values, vec![ArtifactValue::Int(4)]);
        assert!(entry_callback_called.get());
        assert!(!ordinary_callback_called.get());
    }

    #[test]
    fn context_resolves_deferred_statement_before_authored_arguments_in_the_abi() {
        let artifact = dispatch_artifact();
        let builder = TxBuilder::new(&artifact).expect("dispatch artifact builds");
        let covenant_id = Hash::from_bytes([0x55; 32]);
        let utxo = builder.covenant_utxo("Counter", state(2), 1_000, 0, false, Some(covenant_id)).expect("counter UTXO builds");
        let call = EntryCall::new("serve")
            .statement_with(|tx, input_index| {
                assert_eq!(input_index, 1);
                assert_eq!(tx.tx.inputs.len(), 2);
                assert!(tx.tx.inputs.iter().all(|input| input.signature_script.is_empty()));
                assert_eq!(tx.entries[input_index].as_ref().unwrap().amount, 1_000);
                DispatchStatement::new(vec![ArtifactValue::Int(3)], ArtifactValue::Int(tx.tx.outputs[0].value as i64))
            })
            .args_with(|tx, input_index| vec![ArgValue::Value(ArtifactValue::Int(tx.tx.inputs[input_index].sequence as i64))]);
        let context = TxContext::new()
            .actor_input("Counter", state(2), "ping", outpoint(1), utxo.clone(), 0)
            .actor_input("Counter", state(2), call, outpoint(2), utxo, 4)
            .actor_output("Counter", state(3), CovenantBinding::new(1, covenant_id), 900);
        let mut resolved = builder.bind_context(&context).expect("context binds");
        let unsigned = builder.unsigned_transaction(&resolved).expect("context materializes");

        builder.resolve_context_args(&mut resolved, &unsigned).expect("dispatch and arguments resolve");

        let statement = DispatchStatement::new(vec![ArtifactValue::Int(3)], ArtifactValue::Int(900));
        let bus = artifact.argent.dispatch_methods[0].encode(&statement).expect("statement encodes");
        assert_eq!(resolved_args(&resolved, 0).unwrap().values, vec![ArtifactValue::Bytes(Vec::new())]);
        assert_eq!(resolved_args(&resolved, 1).unwrap().values, vec![ArtifactValue::Bytes(bus), ArtifactValue::Int(4)]);
    }

    #[test]
    fn build_rejects_missing_unexpected_and_duplicate_dispatch_statements() {
        let artifact = dispatch_artifact();
        let builder = TxBuilder::new(&artifact).expect("dispatch artifact builds");
        let covenant_id = Hash::from_bytes([0x55; 32]);
        let utxo = builder.covenant_utxo("Counter", state(2), 1_000, 0, false, Some(covenant_id)).expect("counter UTXO builds");
        let statement = || DispatchStatement::new(vec![ArtifactValue::Int(3)], ArtifactValue::Int(9));
        let unused = |_: &MutableTransaction<Transaction>, _: usize| panic!("invalid dispatch must not invoke the callback");
        for (call, expected) in [
            (EntryCall::new("serve"), DispatchError::Missing),
            (EntryCall::new("ping").statement(statement()), DispatchError::Unexpected),
            (EntryCall::new("ping").statement_with(unused), DispatchError::Unexpected),
            (EntryCall::new("serve").statement(statement()).statement(statement()), DispatchError::Duplicate),
            (EntryCall::new("serve").statement(statement()).statement_with(unused), DispatchError::Duplicate),
            (EntryCall::new("serve").statement_with(unused).statement(statement()), DispatchError::Duplicate),
            (EntryCall::new("serve").statement_with(unused).statement_with(unused), DispatchError::Duplicate),
        ] {
            let context = TxContext::new().actor_input("Counter", state(2), call, outpoint(1), utxo.clone(), 0);
            assert!(matches!(
                builder.build(&context),
                Err(BuilderError::InvalidTransition { message, .. }) if message == expected.to_string()
            ));
        }

        let plain_artifact = self::artifact("primary", "Counter", "bump");
        let builder = TxBuilder::new(&plain_artifact).expect("plain artifact builds");
        let utxo = builder.covenant_utxo("Counter", state(2), 1_000, 0, false, Some(covenant_id)).expect("counter UTXO builds");
        let context =
            TxContext::new().actor_input("Counter", state(2), EntryCall::new("bump").statement_with(unused), outpoint(1), utxo, 0);
        assert!(matches!(
            builder.build(&context),
            Err(BuilderError::InvalidTransition { message, .. }) if message == DispatchError::Unexpected.to_string()
        ));
    }

    #[test]
    fn build_reports_a_fallible_statement_callback_with_input_identity() {
        let artifact = dispatch_artifact();
        let builder = TxBuilder::new(&artifact).expect("dispatch artifact builds");
        let covenant_id = Hash::from_bytes([0x55; 32]);
        let utxo = builder.covenant_utxo("Counter", state(2), 1_000, 0, false, Some(covenant_id)).expect("counter UTXO builds");
        let call = EntryCall::new("serve").try_statement_with(|_, _| Err(std::io::Error::other("service unavailable")));
        let context = TxContext::new().actor_input("Counter", state(2), "ping", outpoint(1), utxo.clone(), 0).actor_input(
            "Counter",
            state(2),
            call,
            outpoint(2),
            utxo,
            0,
        );

        assert!(matches!(
            builder.build(&context),
            Err(BuilderError::EntryStatementCallback { input_index: 1, actor, entry, source })
                if actor == "Counter" && entry == "serve" && source.to_string() == "service unavailable"
        ));
    }

    #[test]
    fn context_args_lower_actor_values_and_retain_template_selection() {
        let artifact = artifact_with_entry(
            "primary",
            "Router",
            "choose",
            vec![argent_artifact::ParamArtifact { name: "target".to_string(), ty: TypeArtifact::Int }],
            vec![TemplateSelectorArtifact {
                name: "target".to_string(),
                actor_enum: "Target".to_string(),
                state: "TargetState".to_string(),
                variants: vec!["Alpha".to_string(), "Beta".to_string()],
                fixed_actor: None,
            }],
        );
        let builder = TxBuilder::new(&artifact).expect("artifact builds");
        let covenant_id = Hash::from_bytes([0x66; 32]);
        let router_utxo = builder.covenant_utxo("Router", state(2), 1_000, 0, false, Some(covenant_id)).expect("router UTXO builds");
        let context = TxContext::new().actor_input(
            "Router",
            state(2),
            EntryCall::new("choose").args(vec![actor("Beta")]),
            outpoint(1),
            router_utxo,
            0,
        );
        let mut resolved = builder.bind_context(&context).expect("context binds");
        let unsigned = builder.unsigned_transaction(&resolved).expect("context materializes");

        builder.resolve_context_args(&mut resolved, &unsigned).expect("arguments resolve");
        let resolved = resolved_args(&resolved, 0).expect("input is an actor");

        assert_eq!(resolved.values, vec![ArtifactValue::Int(1)]);
        assert_eq!(resolved.template_selectors, BTreeMap::from([("target".to_string(), "Beta".to_string())]));
    }

    #[test]
    fn context_args_preserve_source_state_values() {
        let artifact = artifact_with_entry(
            "primary",
            "Counter",
            "replace",
            vec![argent_artifact::ParamArtifact {
                name: "next".to_string(),
                ty: TypeArtifact::Struct { name: "CounterState".to_string() },
            }],
            Vec::new(),
        );
        let builder = TxBuilder::new(&artifact).expect("artifact builds");
        let covenant_id = Hash::from_bytes([0x76; 32]);
        let counter_utxo =
            builder.covenant_utxo("Counter", state(2), 1_000, 0, false, Some(covenant_id)).expect("counter UTXO builds");
        let context = TxContext::new().actor_input(
            "Counter",
            state(2),
            EntryCall::new("replace").args(vec![ArgValue::Value(ArtifactValue::Object(state(9)))]),
            outpoint(1),
            counter_utxo,
            0,
        );
        let mut resolved = builder.bind_context(&context).expect("context binds");
        let unsigned = builder.unsigned_transaction(&resolved).expect("context materializes");

        builder.resolve_context_args(&mut resolved, &unsigned).expect("arguments resolve");

        assert_eq!(resolved_args(&resolved, 0).expect("input is an actor").values, vec![ArtifactValue::Object(state(9))]);
    }

    #[test]
    fn context_args_reject_wrong_user_argument_count() {
        let artifact = artifact_with_entry(
            "primary",
            "Counter",
            "bump",
            vec![argent_artifact::ParamArtifact { name: "delta".to_string(), ty: TypeArtifact::Int }],
            Vec::new(),
        );
        let builder = TxBuilder::new(&artifact).expect("artifact builds");
        let covenant_id = Hash::from_bytes([0x77; 32]);
        let counter_utxo =
            builder.covenant_utxo("Counter", state(2), 1_000, 0, false, Some(covenant_id)).expect("counter UTXO builds");
        let context = TxContext::new().actor_input("Counter", state(2), "bump", outpoint(1), counter_utxo, 0);
        let mut resolved = builder.bind_context(&context).expect("context binds");
        let unsigned = builder.unsigned_transaction(&resolved).expect("context materializes");

        assert!(matches!(
            builder.resolve_context_args(&mut resolved, &unsigned),
            Err(BuilderError::Codec(silverscript_abi::CodecError::WrongArgumentCount { expected: 1, actual: 0, .. }))
        ));
    }

    #[test]
    fn template_pruning_uses_only_existing_authorized_outputs() {
        let primary = artifact("PrimaryApp", "Counter", "bump");
        let builder = TxBuilder::new(&primary).expect("builder");
        let covenant_id = Hash::from_bytes([0x80; 32]);
        let utxo = builder.covenant_utxo("Counter", state(2), 1_000, 0, false, Some(covenant_id)).expect("input UTXO");
        let context = TxContext::new().actor_input("Counter", state(2), "bump", outpoint(1), utxo, 0).actor_output(
            "primary_app::Counter",
            state(3),
            CovenantBinding::new(0, covenant_id),
            1_000,
        );

        // The compiler owns usage classification. Supply its annotation explicitly
        // to test only transaction-specific output selection here.
        let mut entry = primary.actor("Counter").expect("Counter actor").entry("bump").expect("bump entry").clone();
        entry.hidden_params.push(argent_artifact::HiddenParamArtifact {
            recipe_id: "test".to_string(),
            name: "prefix".to_string(),
            ty: TypeArtifact::Bytes,
            subject: HiddenParamSubjectArtifact::Actor { actor: "Counter".to_string() },
            purpose: HiddenParamPurposeArtifact::TemplatePrefixBytes,
            usage: HiddenParamUsage::CurrentOutputsOnly,
            route_proof_id: None,
        });
        let mut resolved = builder.bind_context(&context).expect("context binds");
        let ResolveInput::Actor(input) = &mut resolved.inputs[0] else { unreachable!() };
        input.artifact_entry = &entry;
        let omissions = |resolved: &ResolveContext<'_, '_, '_>| {
            let ResolveInput::Actor(input) = &resolved.inputs[0] else { unreachable!() };
            TxBuilder::unused_output_template_actors(&resolved.outputs, 0, input).into_iter().map(str::to_owned).collect::<Vec<_>>()
        };

        assert!(omissions(&resolved).is_empty());
        resolved.outputs[0].owner = ResolvedOutputOwner::Spk(ScriptPublicKey::default());
        assert!(omissions(&resolved).is_empty(), "raw successor retains all bytes");
        resolved.outputs[0].binding = ResolvedOutputBinding::Existing(CovenantBinding::new(1, covenant_id));
        assert_eq!(omissions(&resolved), ["Counter"], "another authorizer's raw output is unrelated");
        resolved.outputs[0].binding = ResolvedOutputBinding::Existing(CovenantBinding::new(0, Hash::from_bytes([0x81; 32])));
        assert_eq!(omissions(&resolved), ["Counter"], "another covenant is unrelated even under the same authorizer");
        resolved.outputs[0].binding = ResolvedOutputBinding::Genesis {
            binding: CovenantBinding::new(0, covenant_id),
            group: GenesisGroupName::Spawn("test".to_string()),
        };
        assert_eq!(omissions(&resolved), ["Counter"], "genesis is not a continuation");
        resolved.outputs[0].binding = ResolvedOutputBinding::Unbound;
        assert_eq!(omissions(&resolved), ["Counter"], "an ordinary raw output is unrelated");
    }

    #[test]
    fn ordinary_authorizers_do_not_impose_an_actor_app_on_outputs() {
        let primary = artifact("primary", "Counter", "bump");
        let attached = artifact("asset", "Counter", "bump");
        let bundle = ArtifactBundle::new(&primary).expect("primary").with_app("asset", &attached).expect("attached app");
        let builder = TxBuilder::from_bundle(&bundle).expect("builder");
        let covenant_id = Hash::from_bytes([0x83; 32]);
        let context = TxContext::new()
            .input(outpoint(1), UtxoEntry::new(1_000, ScriptPublicKey::default(), 0, false, Some(covenant_id)), Vec::new(), 0)
            .actor_output("asset::Counter", state(3), CovenantBinding::new(0, covenant_id), 1_000);
        let resolved = builder.bind_context(&context).expect("ordinary input has no nominal app restriction");
        assert!(matches!(&resolved.outputs[0].owner, ResolvedOutputOwner::Actor(actor) if actor.contract.artifact.app == "asset"));
    }

    #[test]
    fn context_reports_fallible_callback_errors_with_input_identity() {
        let artifact = artifact("primary", "Counter", "bump");
        let builder = TxBuilder::new(&artifact).expect("artifact builds");
        let covenant_id = Hash::from_bytes([0x78; 32]);
        let counter_utxo =
            builder.covenant_utxo("Counter", state(2), 1_000, 0, false, Some(covenant_id)).expect("counter UTXO builds");
        let context = TxContext::new().actor_input(
            "Counter",
            state(2),
            EntryCall::new("bump").try_args_with(|_, _| Err::<Vec<ArgValue>, _>(std::io::Error::other("signer unavailable"))),
            outpoint(1),
            counter_utxo,
            0,
        );

        let error = builder.build(&context).expect_err("argument callback fails");
        assert!(matches!(
            error,
            BuilderError::EntryArgsCallback { input_index: 0, actor, entry, source }
                if actor == "Counter" && entry == "bump" && source.to_string() == "signer unavailable"
        ));

        let ordinary_utxo = UtxoEntry::new(100, ScriptPublicKey::default(), 0, false, None);
        let context = TxContext::new().input(
            outpoint(2),
            ordinary_utxo,
            InputSigScript::try_with_transaction(|_, _| Err::<Vec<u8>, _>(std::io::Error::other("script signer unavailable"))),
            0,
        );

        let error = builder.build(&context).expect_err("sigscript callback fails");
        assert!(matches!(
            error,
            BuilderError::InputSigScriptCallback { input_index: 0, source }
                if source.to_string() == "script signer unavailable"
        ));
    }
}
