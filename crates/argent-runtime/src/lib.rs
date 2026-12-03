//! Runtime helpers for compiled Argent artifacts.
//!
//! This crate provides the consumer-side transaction-building surface for
//! Argent artifacts: hidden witness material, template receipts, route-family
//! data, and covenant transaction helpers.
//!
//! It intentionally has no dependency on the Argent compiler or
//! `silverscript-lang`. Treat it as a thin, copyable runtime layer for any
//! language or SDK that can speak Kaspa transactions and scripts. It is still
//! Argent-specific for now; lower-level Silverscript runtime abstractions can
//! split out later if the artifact model becomes generic enough.

mod context;
mod resolve;
mod script;
pub mod stdlib;

use std::{collections::BTreeMap, error::Error, fmt};

pub use argent_artifact::Artifact;
pub use context::{
    ActorInput, ActorPath, ContextInput, ContextOutput, EntryArgs, EntryCall, InputSigScript, OrdinaryInput, OutputCovenant,
    OutputOwner, OutputState, StateContext, TxContext, state_with, try_state_with,
};
pub use script::materialize_redeem_script;
pub use silverscript_abi::ArtifactValue;

use argent_artifact::{
    ActorArtifact, ActorInterfaceArtifact, ActorTemplateArtifact, ArgentStateArtifact, ArtifactVerificationError, EntryArtifact,
    HiddenParamArtifact, HiddenParamPurposeArtifact, HiddenParamSubjectArtifact, HiddenParamUsage, ObserveArtifact,
    ObservedActorArtifact, ObservedActorSideArtifact, ObservedTargetArtifact, RouteTemplateLeafArtifact, RouteTemplateProofArtifact,
    RuntimeFieldRoleArtifact, RuntimeStatePlanArtifact, SilContractArtifact, SilEntryArtifact, fixed_runtime_context_value,
};
use kaspa_consensus_core::{
    Hash,
    config::params::MAINNET_PARAMS,
    constants::TX_VERSION_TOCCATA,
    errors::tx::PopulateGenesisCovenantsError,
    hashing::sighash::SigHashReusedValuesUnsync,
    mass::{ComputeBudget, MassCalculator, ScriptUnits},
    tx::{
        GenesisCovenantGroup, PopulatedTransaction, Transaction, TransactionInput, TransactionOutpoint, TransactionOutput, UtxoEntry,
        VerifiableTransaction,
    },
};
use kaspa_txscript::{
    EngineCtx, EngineFlags, SigCacheKey, TxScriptEngine, caches::Cache, covenants::CovenantsContext, pay_to_script_hash_script,
    script_builder::ScriptBuilderError,
};
use kaspa_txscript_errors::TxScriptError;
use silverscript_abi::{CodecError, decode_hex, encode_struct_payload};
use thiserror::Error;

pub type BuilderResult<T> = std::result::Result<T, BuilderError>;

/// Source-level entrypoint argument accepted by `TxBuilder`.
///
/// Plain values lower directly to Silverscript ABI values. Actor values name an
/// Argent actor and are lowered through the artifact to the matching actor-enum
/// selector index.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ArgValue {
    Value(ArtifactValue),
    /// An Argent-only user-facing argument.
    ///
    /// Actor handles are the only entrypoint args that do not map directly to
    /// the Silverscript ABI. The runtime resolves the actor name through the
    /// artifact and passes the matching selector index to the contract.
    Actor(String),
}

/// Build an actor-valued argument for `args!`.
///
/// Use this when an Argent entrypoint takes an `actor enum` parameter.
pub fn actor(actor: impl Into<String>) -> ArgValue {
    ArgValue::Actor(actor.into())
}

impl<T> From<T> for ArgValue
where
    T: IntoArtifactValue,
{
    fn from(value: T) -> Self {
        Self::Value(value.into_artifact_value())
    }
}

pub trait IntoArtifactValue {
    fn into_artifact_value(self) -> ArtifactValue;
}

impl IntoArtifactValue for ArtifactValue {
    fn into_artifact_value(self) -> ArtifactValue {
        self
    }
}

macro_rules! impl_int_artifact_value {
    ($($ty:ty),* $(,)?) => {
        $(
            impl IntoArtifactValue for $ty {
                fn into_artifact_value(self) -> ArtifactValue {
                    ArtifactValue::Int(self as i64)
                }
            }
        )*
    };
}

impl_int_artifact_value!(i8, i16, i32, i64, isize, u16, u32);

impl IntoArtifactValue for bool {
    fn into_artifact_value(self) -> ArtifactValue {
        ArtifactValue::Bool(self)
    }
}

impl IntoArtifactValue for u8 {
    fn into_artifact_value(self) -> ArtifactValue {
        ArtifactValue::Byte(self)
    }
}

impl IntoArtifactValue for Vec<u8> {
    fn into_artifact_value(self) -> ArtifactValue {
        ArtifactValue::Bytes(self)
    }
}

impl IntoArtifactValue for &[u8] {
    fn into_artifact_value(self) -> ArtifactValue {
        ArtifactValue::Bytes(self.to_vec())
    }
}

impl<const N: usize> IntoArtifactValue for [u8; N] {
    fn into_artifact_value(self) -> ArtifactValue {
        ArtifactValue::Bytes(self.to_vec())
    }
}

impl<const N: usize> IntoArtifactValue for &[u8; N] {
    fn into_artifact_value(self) -> ArtifactValue {
        ArtifactValue::Bytes(self.to_vec())
    }
}

impl IntoArtifactValue for Hash {
    fn into_artifact_value(self) -> ArtifactValue {
        ArtifactValue::Bytes(self.as_bytes().to_vec())
    }
}

impl IntoArtifactValue for &Hash {
    fn into_artifact_value(self) -> ArtifactValue {
        ArtifactValue::Bytes(self.as_bytes().to_vec())
    }
}

impl IntoArtifactValue for String {
    fn into_artifact_value(self) -> ArtifactValue {
        ArtifactValue::Text(self)
    }
}

impl IntoArtifactValue for &str {
    fn into_artifact_value(self) -> ArtifactValue {
        ArtifactValue::Text(self.to_string())
    }
}

impl IntoArtifactValue for BTreeMap<String, ArtifactValue> {
    fn into_artifact_value(self) -> ArtifactValue {
        ArtifactValue::Object(self)
    }
}

impl IntoArtifactValue for Vec<BTreeMap<String, ArtifactValue>> {
    fn into_artifact_value(self) -> ArtifactValue {
        ArtifactValue::Array(self.into_iter().map(ArtifactValue::Object).collect())
    }
}

impl IntoArtifactValue for &[BTreeMap<String, ArtifactValue>] {
    fn into_artifact_value(self) -> ArtifactValue {
        ArtifactValue::Array(self.iter().cloned().map(ArtifactValue::Object).collect())
    }
}

/// Build an Argent source-state object for `TxBuilder` calls.
///
/// Returns a `BTreeMap<String, ArtifactValue>` keyed by Argent source field
/// name. Each value is converted through `IntoArtifactValue`.
///
/// ```
/// use argent_runtime::state;
///
/// // Builds:
/// // BTreeMap::from([("count".to_string(), ArtifactValue::Int(2))])
/// let counter = state! {
///     count: 2,
/// };
/// ```
#[macro_export]
macro_rules! state {
    ($($field:ident : $value:expr),* $(,)?) => {{
        let mut state = ::std::collections::BTreeMap::new();
        $(
            state.insert(
                ::std::string::ToString::to_string(stringify!($field)),
                $crate::IntoArtifactValue::into_artifact_value($value),
            );
        )*
        state
    }};
}

/// Build Argent entrypoint argument values for `TxBuilder` calls.
///
/// Returns a `Vec<ArgValue>` in the provided order. Most values convert
/// directly into ABI values; actor handles stay as actor names until the runtime
/// lowers them through the artifact.
///
/// ```
/// use argent_runtime::{args, actor};
///
/// // Builds:
/// // vec![ArgValue::Value(ArtifactValue::Int(3)), ArgValue::Actor("Alpha".to_string())]
/// let args = args![3, actor("Alpha")];
/// ```
///
/// Vectors and slices of source-state maps become one array argument. Byte
/// vectors and slices retain their bytes representation. Borrowed state maps
/// are cloned into owned ABI objects.
///
/// ```
/// use argent_runtime::{args, state};
///
/// let next_states = vec![state! { amount: 90 }, state! { amount: 10 }];
/// let witness = vec![0u8; 65];
/// let arguments = args![next_states.as_slice(), witness];
/// assert_eq!(arguments.len(), 2);
/// ```
#[macro_export]
macro_rules! args {
    ($($value:expr),* $(,)?) => {{
        vec![
            $(
                ::std::convert::Into::<$crate::ArgValue>::into($value),
            )*
        ]
    }};
}

/// The input or output side of an observed covenant.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Side {
    /// Observed inputs.
    In,
    /// Observed outputs.
    Out,
}

impl fmt::Display for Side {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(match self {
            Self::In => "input",
            Self::Out => "output",
        })
    }
}

impl From<ObservedActorSideArtifact> for Side {
    fn from(side: ObservedActorSideArtifact) -> Self {
        match side {
            ObservedActorSideArtifact::Input => Self::In,
            ObservedActorSideArtifact::Output => Self::Out,
        }
    }
}

#[derive(Debug, Error)]
pub enum BuilderError {
    #[error("artifact bundle app `{app}` is invalid: {source}")]
    ArtifactVerification {
        app: String,
        #[source]
        source: Box<ArtifactVerificationError>,
    },
    #[error(transparent)]
    Codec(#[from] CodecError),
    #[error(transparent)]
    ScriptBuilder(#[from] ScriptBuilderError),
    #[error(transparent)]
    TxScript(#[from] TxScriptError),
    #[error(transparent)]
    PopulateGenesisCovenants(#[from] PopulateGenesisCovenantsError),
    #[error("unknown actor `{0}`")]
    UnknownActor(String),
    #[error("artifact bundle app alias `{0}` is already attached")]
    DuplicateAppAlias(String),
    #[error("artifact bundle has no app alias `{0}`")]
    UnknownAppAlias(String),
    #[error("artifact `{app}` must be attached as `{expected}`, got `{found}`")]
    AppAliasMismatch { app: String, expected: String, found: String },
    #[error(
        "artifact bundle app `{app}` requires dependency `{dependency}` artifact `{expected_artifact_id}`, but it is not attached"
    )]
    MissingDependencyArtifact { app: String, dependency: String, expected_artifact_id: String },
    #[error(
        "artifact bundle app `{app}` requires dependency `{dependency}` artifact `{expected_artifact_id}`, found app \
         `{found_dependency}` artifact `{found_artifact_id}`"
    )]
    DependencyArtifactMismatch {
        app: String,
        dependency: String,
        expected_artifact_id: String,
        found_dependency: String,
        found_artifact_id: String,
    },
    #[error("artifact bundle app `{app}` is missing {direction} interface for actor `{actor}`")]
    MissingInterface { app: String, direction: &'static str, actor: String },
    #[error(
        "artifact bundle app `{app}` actor `{actor}` interface mismatch: expected {expected_fingerprint}, found {found_fingerprint}"
    )]
    InterfaceMismatch { app: String, actor: String, expected_fingerprint: String, found_fingerprint: String },
    #[error("runtime state plan for contract `{contract}` is invalid: {message}")]
    RuntimeStatePlanMismatch { contract: String, message: String },
    #[error("runtime state field `{field}` for contract `{contract}` is generated and must be filled by the runtime")]
    HiddenRuntimeFieldProvided { contract: String, field: String },
    #[error("state expansion preimage `{contract}.{field}` as `{memory_state}` cannot be built from the source state")]
    MissingStateExpansionPreimage { contract: String, field: String, memory_state: String },
    #[error("hidden param `{param}` is missing route proof metadata")]
    MissingHiddenRouteProof { param: String },
    #[error("unknown route proof `{0}`")]
    UnknownRouteProof(String),
    #[error("unknown route table `{0}`")]
    UnknownRouteTable(String),
    #[error("route proof `{route_proof_id}` has no leaf `{leaf}`")]
    MissingRouteProofLeaf { route_proof_id: String, leaf: String },
    #[error("unknown route family `{0}`")]
    UnknownRouteFamily(String),
    #[error("route family table `{table_id}` contains nested route family `{family_id}`")]
    NestedRouteFamilyTableLeaf { table_id: String, family_id: String },
    #[error("hidden param `{param}` has the wrong subject kind; expected {expected}")]
    UnexpectedHiddenSubject { param: String, expected: &'static str },
    #[error("entry `{actor}::{entry}` does not define template selector `{selector}`")]
    UnknownTemplateSelector { actor: String, entry: String, selector: String },
    #[error("template selector `{selector}` requires a selected actor")]
    MissingTemplateSelectorChoice { selector: String },
    #[error("template selector `{selector}` cannot select actor `{actor}`")]
    InvalidTemplateSelectorChoice { selector: String, actor: String },
    #[error("argument `{param}` for `{actor}::{entry}` is actor `{selected_actor}`, but `{param}` is not an actor selector")]
    ActorArgumentWithoutSelector { actor: String, entry: String, param: String, selected_actor: String },
    #[error("entry `{actor}::{entry}` does not define observe `{observe}`")]
    UnknownObserve { actor: String, entry: String, observe: String },
    #[error("missing observed covenant context `{observe}`")]
    MissingObservedCovenant { observe: String },
    #[error("missing observed {side} `{observe}.{handle}`")]
    MissingObservedActor { observe: String, side: Side, handle: String },
    #[error("unknown observed {side} `{observe}.{handle}`")]
    UnknownObservedActor { observe: String, side: Side, handle: String },
    #[error("observed {side} `{observe}.{handle}` expected actor `{expected}`, got `{found}`")]
    ObservedActorMismatch { observe: String, side: Side, handle: String, expected: String, found: String },
    #[error("observed {side} `{observe}.{handle}` state `{state}` layout does not match attached actor `{actor}`")]
    ObservedStateLayoutMismatch { observe: String, side: Side, handle: String, state: String, actor: String },
    #[error("attached actor `{actor}` does not expose actor_type<{state}>")]
    MissingActorTypeHandle { actor: String, state: String },
    #[error("artifact `{app}` has no state `{state}`")]
    UnknownState { app: String, state: String },
    #[error("observed input `{observe}.{handle}` UTXO does not match actor `{actor}` and state")]
    ObservedUtxoScriptMismatch { observe: String, handle: String, actor: String },
    #[error("observe `{observe}` covenant id source must resolve to exactly 32 bytes")]
    InvalidObservedCovenantId { observe: String },
    #[error("observe `{observe}` expects {expected} {side}s for its covenant id, found {found}")]
    ObservedCountMismatch { observe: String, side: Side, expected: usize, found: usize },
    #[error("observed range `{observe}.{side}s.{handle}` requires {minimum}..={maximum} total covenant {side}s, found {found}")]
    ObservedCardinalityMismatch { observe: String, side: Side, handle: String, minimum: usize, maximum: usize, found: usize },
    #[error("observed {side} `{observe}.{handle}` at transaction index {index} has no actor metadata")]
    MissingObservedActorMetadata { observe: String, side: Side, handle: String, index: usize },
    #[error("spawn `{spawn}` has no genesis output `{handle}` at group index {group_index}")]
    MissingSpawnOutput { spawn: String, handle: String, group_index: usize },
    #[error("input {0} has no explicit genesis group `spawn::{1}`")]
    MissingSpawnGroup(usize, String),
    #[error("spawn `{0}` group is invalid: {1}")]
    InvalidSpawnGroup(String, String),
    #[error("spawn `{1}` requires actor authorizing input {0}")]
    SpawnAuthorizingInputNotActor(u16, String),
    #[error("input {0}'s selected entry does not declare spawn `{1}`")]
    UnknownSpawn(u16, String),
    #[error("invalid genesis path `{0}`; expected `launch::<name>` or `spawn::<clause>`")]
    InvalidGenesisPath(String),
    #[error("genesis authorizing input index {authorizing_input} is out of range for {input_count} inputs")]
    GenesisAuthorizingInputOutOfRange { authorizing_input: u16, input_count: usize },
    #[error("transaction input index {0} does not fit a genesis authorizing input")]
    GenesisAuthorizingInputIndexOverflow(usize),
    #[error("genesis output index {0} does not fit a covenant group")]
    GenesisOutputIndexOverflow(usize),
    #[error("actor output {output_index} `{actor}` must have an existing or genesis covenant binding")]
    UnboundActorOutput { output_index: usize, actor: String },
    #[error(
        "actor output {output_index} from app `{target_app}` cannot continue actor input {authorizing_input} from app `{source_app}`"
    )]
    ActorOutputAppMismatch { output_index: usize, authorizing_input: u16, source_app: String, target_app: String },
    #[error("genesis actor output {output_index} `{actor}` must have static state")]
    GenesisOutputStateCallback { output_index: usize, actor: String },
    #[error("failed to build state for actor output {output_index} `{actor}`: {source}")]
    OutputStateCallback {
        output_index: usize,
        actor: String,
        #[source]
        source: Box<dyn Error + Send + Sync + 'static>,
    },
    #[error("observe `{observe}` spans apps `{expected}` and `{found}`")]
    ObservedAppMismatch { observe: String, expected: String, found: String },
    #[error("unknown entry `{actor}::{entry}`")]
    UnknownEntry { actor: String, entry: String },
    #[error("actor input {input_index} `{actor}` has no covenant id")]
    MissingActorInputCovenantId { input_index: usize, actor: String },
    #[error("actor input {input_index} `{actor}` UTXO script does not match its declared state")]
    ActorInputScriptMismatch { input_index: usize, actor: String },
    #[error(
        "actor input {input_index} `{actor}::{entry}` requires exactly {expected} same-covenant inputs, found {found}; actor is a leader actor trusted by delegates {leader_for:?}"
    )]
    LeaderActorInputCountMismatch {
        input_index: usize,
        actor: String,
        entry: String,
        expected: usize,
        found: usize,
        leader_for: Vec<String>,
    },
    #[error(
        "actor input {input_index} `{actor}::{entry}` requires between {minimum} and {maximum} same-covenant inputs, found {found}; actor is a leader actor trusted by delegates {leader_for:?}"
    )]
    LeaderActorInputCardinalityMismatch {
        input_index: usize,
        actor: String,
        entry: String,
        minimum: usize,
        maximum: usize,
        found: usize,
        leader_for: Vec<String>,
    },
    #[error("failed to build arguments for actor input {input_index} `{actor}::{entry}`: {source}")]
    EntryArgsCallback {
        input_index: usize,
        actor: String,
        entry: String,
        #[source]
        source: Box<dyn Error + Send + Sync + 'static>,
    },
    #[error("failed to build signature script for input {input_index}: {source}")]
    InputSigScriptCallback {
        input_index: usize,
        #[source]
        source: Box<dyn Error + Send + Sync + 'static>,
    },
    #[error("cannot build transition `{actor}::{entry}`: {message}")]
    InvalidTransition { actor: String, entry: String, message: String },
    #[error("input {input_index} requires {script_units} script units, which do not fit a compute budget")]
    ComputeBudgetOverflow { input_index: usize, script_units: u64 },
    #[error("input {input_index} script failed: {source}")]
    InputScript {
        input_index: usize,
        #[source]
        source: TxScriptError,
    },
    #[error("transaction has {input_count} inputs but {entry_count} UTXO entries")]
    InputEntryCountMismatch { input_count: usize, entry_count: usize },
    #[error("transaction version {found} is not supported; expected {expected}")]
    UnsupportedTransactionVersion { expected: u16, found: u16 },
    #[error("transaction compute mass {compute_mass} exceeds limit {limit}")]
    ComputeMassLimitExceeded { compute_mass: u64, limit: u64 },
    #[error("transaction transient mass {transient_mass} exceeds limit {limit}")]
    TransientMassLimitExceeded { transient_mass: u64, limit: u64 },
    #[error("transaction output {0} has no covenant binding")]
    MissingOutputCovenant(u32),
    #[error("transaction output {0} does not exist")]
    UnknownTransactionOutput(u32),
    #[error("genesis covenant output {0} does not exist")]
    UnknownGenesisOutput(u32),
}

#[derive(Clone, Debug)]
pub struct ArtifactBundle<'a> {
    primary_alias: String,
    apps: BTreeMap<String, &'a Artifact>,
}

pub struct TxBuilder<'a> {
    bundle: ArtifactBundle<'a>,
}

/// Result of populating genesis covenant bindings on a transaction.
///
/// A launch transaction may create several covenant groups, and each group may
/// bind several outputs to the same covenant id.
pub struct GenesisCovenants {
    pub groups: Vec<GenesisCovenant>,
}

impl GenesisCovenants {
    /// Return the populated genesis output by transaction output index.
    pub fn output(&self, index: u32) -> BuilderResult<&CovenantOutput> {
        self.groups
            .iter()
            .flat_map(|group| group.outputs.iter())
            .find(|output| output.index == index)
            .ok_or(BuilderError::UnknownGenesisOutput(index))
    }
}

/// One populated genesis covenant group.
///
/// Mirrors one `GenesisCovenantGroup`: all `outputs` share `covenant_id`, which
/// is derived from the authorizing input outpoint and the exact output list.
pub struct GenesisCovenant {
    pub authorizing_input: u16,
    pub covenant_id: Hash,
    pub outputs: Vec<CovenantOutput>,
}

/// A concrete covenant output and the handles needed to spend it.
pub struct CovenantOutput {
    pub index: u32,
    pub covenant_id: Hash,
    pub outpoint: TransactionOutpoint,
    pub utxo: UtxoEntry,
}

impl CovenantOutput {
    /// Derive a covenant output and its spendable UTXO metadata from a transaction output index.
    pub fn from_tx(tx: &Transaction, index: u32) -> BuilderResult<Self> {
        let output = tx.outputs.get(index as usize).ok_or(BuilderError::UnknownTransactionOutput(index))?;
        let covenant_id = output.covenant.ok_or(BuilderError::MissingOutputCovenant(index))?.covenant_id;
        Ok(Self {
            index,
            covenant_id,
            outpoint: TransactionOutpoint::new(tx.id(), index),
            utxo: UtxoEntry::new(output.value, output.script_public_key.clone(), 0, tx.is_coinbase(), Some(covenant_id)),
        })
    }
}

#[derive(Clone, Copy)]
struct ContractRef<'a> {
    artifact: &'a Artifact,
    name: &'a str,
    contract: &'a SilContractArtifact,
}

#[derive(Clone, Copy)]
enum TemplateRef<'a> {
    Sil(&'a SilContractArtifact),
    ActorType(&'a ActorTemplateArtifact),
    /// Keep the prefix/suffix slots for an empty, explicit open range.
    Unused,
}

impl TemplateRef<'_> {
    fn prefix_bytes(self) -> BuilderResult<Vec<u8>> {
        match self {
            Self::Sil(contract) => {
                let (prefix, _, _) = contract
                    .compiled
                    .script_parts(&contract.compiled.bytecode)
                    .expect("Sil ABI state span was verified when the artifact was attached");
                Ok(prefix.to_vec())
            }
            Self::ActorType(template) => Ok(template.prefix.clone()),
            Self::Unused => Ok(Vec::new()),
        }
    }

    fn suffix_bytes(self) -> BuilderResult<Vec<u8>> {
        match self {
            Self::Sil(contract) => {
                let (_, _, suffix) = contract
                    .compiled
                    .script_parts(&contract.compiled.bytecode)
                    .expect("Sil ABI state span was verified when the artifact was attached");
                Ok(suffix.to_vec())
            }
            Self::ActorType(template) => Ok(template.suffix.clone()),
            Self::Unused => Ok(Vec::new()),
        }
    }

    fn hash_bytes(self) -> BuilderResult<Vec<u8>> {
        match self {
            Self::Sil(contract) => Ok(contract.compiled.template_hash.to_vec()),
            Self::ActorType(template) => Ok(template.hash.to_vec()),
            Self::Unused => unreachable!("an inferred template hash must come from an observed member"),
        }
    }

    fn prefix_len(self) -> BuilderResult<usize> {
        match self {
            Self::Sil(contract) => Ok(contract.compiled.state_span.offset),
            Self::ActorType(template) => Ok(template.prefix.len()),
            Self::Unused => Ok(0),
        }
    }

    fn suffix_len(self) -> BuilderResult<usize> {
        match self {
            Self::Sil(contract) => {
                let (_, _, suffix) = contract
                    .compiled
                    .script_parts(&contract.compiled.bytecode)
                    .expect("Sil ABI state span was verified when the artifact was attached");
                Ok(suffix.len())
            }
            Self::ActorType(template) => Ok(template.suffix.len()),
            Self::Unused => Ok(0),
        }
    }
}

#[derive(Clone, Copy)]
struct ActorRef<'a> {
    artifact: &'a Artifact,
    actor: &'a ActorArtifact,
}

#[derive(Clone, Debug)]
struct ObservedInput {
    actor: String,
    state: BTreeMap<String, ArtifactValue>,
    utxo: UtxoEntry,
}

#[derive(Clone, Debug)]
struct ObservedOutput {
    actor: String,
    state: BTreeMap<String, ArtifactValue>,
}

#[derive(Clone, Debug)]
struct ObservedCovenantContext {
    // No app is resolved when the observation has no members.
    app: Option<String>,
    inputs: BTreeMap<String, Vec<ObservedInput>>,
    outputs: BTreeMap<String, Vec<ObservedOutput>>,
}

impl ObservedCovenantContext {
    fn require_app(&self, observe: &str) -> BuilderResult<&str> {
        self.app.as_deref().ok_or_else(|| BuilderError::MissingObservedCovenant { observe: observe.to_string() })
    }
}

#[derive(Clone, Debug)]
enum SpawnedOutputContext {
    One { app: String, actor: String, output_index: usize },
    // An open range can use its first resolved member as a template provider.
    Range { indices: Vec<usize>, first_actor: Option<(String, String)> },
}

type ResolvedSpawnOutputs = BTreeMap<(String, String), SpawnedOutputContext>;

#[derive(Clone, Copy)]
struct HiddenArgContexts<'a> {
    input_values: InputActorTypeValues<'a>,
    observed: Option<&'a BTreeMap<String, ObservedCovenantContext>>,
    spawned: Option<&'a ResolvedSpawnOutputs>,
    omitted_template_actors: &'a [&'a str],
}

#[derive(Clone, Copy)]
struct InputActorTypeValues<'a> {
    state: &'a BTreeMap<String, ArtifactValue>,
    entry: &'a SilEntryArtifact,
    args: &'a [ArtifactValue],
}

impl<'a> InputActorTypeValues<'a> {
    fn get(self, actor: &str) -> Option<&'a ArtifactValue> {
        if let Some(field) = actor.strip_prefix("self.") {
            self.state.get(field)
        } else {
            self.entry.params.iter().zip(self.args).find_map(|(param, value)| (param.name == actor).then_some(value))
        }
    }
}

impl<'a> HiddenArgContexts<'a> {
    fn spawn_output(self, entry: &EntryArtifact, spawn: &str, handle: &str) -> BuilderResult<&'a SpawnedOutputContext> {
        self.spawned.and_then(|contexts| contexts.get(&(spawn.to_string(), handle.to_string()))).ok_or_else(|| {
            BuilderError::MissingSpawnOutput {
                spawn: spawn.to_string(),
                handle: handle.to_string(),
                group_index: entry
                    .spawns
                    .iter()
                    .find(|candidate| candidate.name == spawn)
                    .and_then(|spawn| spawn.outputs.iter().find(|output| output.name == handle))
                    .map(|output| output.group_index)
                    .unwrap_or_default(),
            }
        })
    }
}

impl<'a> ArtifactBundle<'a> {
    /// Check the primary artifact and create a bundle under its canonical app alias.
    pub fn new(primary: &'a Artifact) -> BuilderResult<Self> {
        let primary_alias = artifact_app_alias(&primary.app);
        Self::named(primary_alias, primary)
    }

    /// Create a bundle with an explicitly named primary app.
    pub fn named(alias: impl Into<String>, primary: &'a Artifact) -> BuilderResult<Self> {
        let alias = alias.into();
        let expected = artifact_app_alias(&primary.app);
        if alias != expected {
            return Err(BuilderError::AppAliasMismatch { app: primary.app.clone(), expected, found: alias });
        }
        check_artifact_consistency(&alias, primary)?;
        let apps = BTreeMap::from([(alias.clone(), primary)]);
        Ok(Self { primary_alias: alias, apps })
    }

    /// Check and attach an artifact under its canonical app alias.
    pub fn with_app(mut self, alias: impl Into<String>, artifact: &'a Artifact) -> BuilderResult<Self> {
        let alias = alias.into();
        let expected = artifact_app_alias(&artifact.app);
        if alias != expected {
            return Err(BuilderError::AppAliasMismatch { app: artifact.app.clone(), expected, found: alias });
        }
        if self.apps.contains_key(&alias) {
            return Err(BuilderError::DuplicateAppAlias(alias));
        }
        check_artifact_consistency(&alias, artifact)?;
        self.apps.insert(alias, artifact);
        Ok(self)
    }

    /// Attach an app under the canonical alias derived from its artifact name.
    pub fn with_artifact(self, artifact: &'a Artifact) -> BuilderResult<Self> {
        let alias = artifact_app_alias(&artifact.app);
        self.with_app(alias, artifact)
    }

    fn app_entry(&self, alias: &str) -> BuilderResult<(&str, &'a Artifact)> {
        if let Some((key, artifact)) = self.apps.get_key_value(alias) {
            return Ok((key.as_str(), *artifact));
        }
        let normalized = artifact_app_alias(alias);
        if let Some((key, artifact)) = self.apps.get_key_value(&normalized)
            && artifact.app == alias
        {
            return Ok((key.as_str(), *artifact));
        }
        Err(BuilderError::UnknownAppAlias(alias.to_string()))
    }

    fn app(&self, alias: &str) -> BuilderResult<&'a Artifact> {
        self.app_entry(alias).map(|(_, artifact)| artifact)
    }

    /// Return the primary app's checked artifact.
    pub fn primary(&self) -> &'a Artifact {
        self.apps.get(&self.primary_alias).copied().expect("bundle contains its primary app")
    }

    /// Return the canonical app alias used by qualified primary [`ActorPath`] values.
    pub fn primary_alias(&self) -> &str {
        &self.primary_alias
    }

    /// Return whether an [`ActorPath`] app qualifier resolves to the primary app.
    pub fn is_primary_app(&self, qualifier: &str) -> bool {
        self.app_entry(qualifier).is_ok_and(|(alias, _)| alias == self.primary_alias)
    }

    /// Return attached non-primary artifacts in canonical app-alias order.
    ///
    /// This includes every attached artifact, not only direct dependencies.
    pub fn dependencies(&self) -> impl Iterator<Item = &'a Artifact> + '_ {
        self.apps.iter().filter(|(alias, _)| alias.as_str() != self.primary_alias()).map(|(_, artifact)| *artifact)
    }
}

impl<'a> TxBuilder<'a> {
    pub fn new(artifact: &'a Artifact) -> BuilderResult<Self> {
        let bundle = ArtifactBundle::new(artifact)?;
        Self::from_bundle(&bundle)
    }

    /// Create a builder after checking dependency identities and imported actor interfaces.
    pub fn from_bundle(bundle: &ArtifactBundle<'a>) -> BuilderResult<Self> {
        let builder = Self { bundle: bundle.clone() };
        builder.validate_bundle_dependencies()?;
        builder.validate_bundle_interfaces()?;
        Ok(builder)
    }

    fn validate_bundle_dependencies(&self) -> BuilderResult<()> {
        for artifact in self.bundle.apps.values() {
            for dependency in &artifact.dependencies {
                let alias = artifact_app_alias(&dependency.app);
                let Some(found) = self.bundle.apps.get(&alias) else {
                    return Err(BuilderError::MissingDependencyArtifact {
                        app: artifact.app.clone(),
                        dependency: dependency.app.clone(),
                        expected_artifact_id: dependency.artifact_id.clone(),
                    });
                };
                if found.app != dependency.app || found.id != dependency.artifact_id {
                    return Err(BuilderError::DependencyArtifactMismatch {
                        app: artifact.app.clone(),
                        dependency: dependency.app.clone(),
                        expected_artifact_id: dependency.artifact_id.clone(),
                        found_dependency: found.app.clone(),
                        found_artifact_id: found.id.clone(),
                    });
                }
            }
        }
        Ok(())
    }

    fn validate_bundle_interfaces(&self) -> BuilderResult<()> {
        for observing_artifact in self.bundle.apps.values() {
            for interface in &observing_artifact.argent.interfaces.imports {
                let app = artifact_app_alias(&interface.app);
                self.validate_actor_interface(observing_artifact, &app, &interface.actor)?;
            }
        }
        Ok(())
    }

    /// Materialize authored state and insert it into the compiled contract frame.
    fn redeem_script_for_contract(
        &self,
        contract_ref: ContractRef<'a>,
        source_state: BTreeMap<String, ArtifactValue>,
    ) -> BuilderResult<Vec<u8>> {
        let state = self.runtime_state_values(contract_ref.artifact, contract_ref.name, contract_ref.contract, source_state)?;
        Ok(materialize_redeem_script(&contract_ref.artifact.sil_abi, contract_ref.contract, &state)?)
    }

    fn script_public_key_for_actor(
        &self,
        actor: ActorPath,
        source_state: BTreeMap<String, ArtifactValue>,
    ) -> BuilderResult<kaspa_consensus_core::tx::ScriptPublicKey> {
        let contract_ref = match &actor.app {
            Some(app) => self.contract_ref_in_app(app, &actor.actor)?,
            None => self.contract_ref_in_artifact(self.bundle.primary(), &actor.actor)?,
        };
        Ok(pay_to_script_hash_script(&self.redeem_script_for_contract(contract_ref, source_state)?))
    }

    /// Derive physical state fields from authored state for an actor in the primary app.
    ///
    /// Hashes expansion preimages and derives compiler-owned route commitments,
    /// rejecting caller-supplied generated fields. Actor names resolve only in
    /// the primary artifact; this does not accept app-qualified paths.
    pub fn materialize_actor_state(
        &self,
        actor_name: &str,
        source_state: BTreeMap<String, ArtifactValue>,
    ) -> BuilderResult<BTreeMap<String, ArtifactValue>> {
        let contract_ref = self.contract_ref_in_artifact(self.bundle.primary(), actor_name)?;
        self.runtime_state_values(contract_ref.artifact, contract_ref.name, contract_ref.contract, source_state)
    }

    /// Build an actor output before it has a covenant id.
    ///
    /// The returned output has the correct P2SH script for `actor_name(state)`
    /// and `covenant: None`, ready for `Transaction::populate_genesis_covenants`.
    pub fn genesis_output(
        &self,
        actor: impl Into<ActorPath>,
        source_state: BTreeMap<String, ArtifactValue>,
        value: u64,
    ) -> BuilderResult<TransactionOutput> {
        Ok(TransactionOutput::new(value, self.script_public_key_for_actor(actor.into(), source_state)?))
    }

    /// Populate genesis covenant bindings and return first-spend handles.
    ///
    /// This wraps `Transaction::populate_genesis_covenants`, finalizes the tx
    /// after mutation, and reports covenant ids, outpoints, and UTXO entries for
    /// the populated outputs.
    pub fn populate_genesis_covenants(tx: &mut Transaction, groups: &[GenesisCovenantGroup]) -> BuilderResult<GenesisCovenants> {
        tx.populate_genesis_covenants(groups)?;
        tx.finalize();

        let mut populated_groups = Vec::with_capacity(groups.len());
        for group in groups {
            let outputs = group.outputs.iter().map(|&index| CovenantOutput::from_tx(tx, index)).collect::<BuilderResult<Vec<_>>>()?;
            let covenant_id = outputs.first().ok_or(PopulateGenesisCovenantsError::EmptyOutputs)?.covenant_id;
            populated_groups.push(GenesisCovenant { authorizing_input: group.authorizing_input, covenant_id, outputs });
        }

        Ok(GenesisCovenants { groups: populated_groups })
    }

    fn resolve_hidden_args_in_artifact(
        &self,
        contract_ref: ContractRef<'a>,
        artifact_entry: &'a EntryArtifact,
        template_selectors: &BTreeMap<String, String>,
        contexts: HiddenArgContexts<'_>,
    ) -> BuilderResult<Vec<ArtifactValue>> {
        let artifact = contract_ref.artifact;
        let contract = contract_ref.contract;
        let mut args = Vec::with_capacity(artifact_entry.hidden_params.len());
        for hidden in &artifact_entry.hidden_params {
            args.push(match &hidden.purpose {
                HiddenParamPurposeArtifact::SpawnOutputIndex | HiddenParamPurposeArtifact::SpawnOutputIndices => {
                    let HiddenParamSubjectArtifact::SpawnActor { spawn, handle, .. } = &hidden.subject else {
                        return Err(BuilderError::UnexpectedHiddenSubject { param: hidden.name.clone(), expected: "spawn actor" });
                    };
                    match (hidden.purpose, contexts.spawn_output(artifact_entry, spawn, handle)?) {
                        (HiddenParamPurposeArtifact::SpawnOutputIndex, SpawnedOutputContext::One { output_index, .. }) => {
                            ArtifactValue::Int(*output_index as i64)
                        }
                        (HiddenParamPurposeArtifact::SpawnOutputIndices, SpawnedOutputContext::Range { indices, .. }) => {
                            ArtifactValue::Array(indices.iter().map(|&index| ArtifactValue::Int(index as i64)).collect())
                        }
                        _ => {
                            return Err(BuilderError::InvalidSpawnGroup(
                                spawn.clone(),
                                format!("output `{handle}` has the wrong cardinality for witness `{}`", hidden.name),
                            ));
                        }
                    }
                }
                HiddenParamPurposeArtifact::TemplatePrefixBytes | HiddenParamPurposeArtifact::TemplateSuffixBytes
                    if hidden.usage == HiddenParamUsage::CurrentOutputsOnly
                        && matches!(&hidden.subject, HiddenParamSubjectArtifact::Actor { actor } if contexts.omitted_template_actors.contains(&actor.as_str())) =>
                {
                    // The compiler marks this argument as current-output-only, and the
                    // supplied context has no continuation to its actor from this input.
                    // Keep the ABI slot but omit the unused template bytes.
                    ArtifactValue::Bytes(Vec::new())
                }
                HiddenParamPurposeArtifact::TemplatePrefixBytes => {
                    let template = self.hidden_template(artifact, hidden, artifact_entry, template_selectors, contexts)?;
                    ArtifactValue::Bytes(template.prefix_bytes()?)
                }
                HiddenParamPurposeArtifact::TemplateSuffixBytes => {
                    let template = self.hidden_template(artifact, hidden, artifact_entry, template_selectors, contexts)?;
                    ArtifactValue::Bytes(template.suffix_bytes()?)
                }
                HiddenParamPurposeArtifact::TemplatePrefixLen => {
                    let template = self.hidden_template(artifact, hidden, artifact_entry, template_selectors, contexts)?;
                    ArtifactValue::Int(template.prefix_len()? as i64)
                }
                HiddenParamPurposeArtifact::TemplateSuffixLen => {
                    let template = self.hidden_template(artifact, hidden, artifact_entry, template_selectors, contexts)?;
                    ArtifactValue::Int(template.suffix_len()? as i64)
                }
                HiddenParamPurposeArtifact::TemplateHash => {
                    let template = self.hidden_template(artifact, hidden, artifact_entry, template_selectors, contexts)?;
                    ArtifactValue::Bytes(template.hash_bytes()?)
                }
                HiddenParamPurposeArtifact::RouteTemplateLeaf => {
                    let actor = hidden_actor_subject(hidden)?;
                    ArtifactValue::Bytes(self.contract_ref_in_artifact(artifact, actor)?.contract.compiled.template_hash.to_vec())
                }
                HiddenParamPurposeArtifact::RouteTemplateProof => {
                    let actor = hidden_actor_subject(hidden)?;
                    let route_proof_id = hidden
                        .route_proof_id
                        .as_deref()
                        .ok_or_else(|| BuilderError::MissingHiddenRouteProof { param: hidden.name.clone() })?;
                    ArtifactValue::Bytes(self.route_template_proof_bytes_for_actor(artifact, route_proof_id, actor)?)
                }
                HiddenParamPurposeArtifact::RouteFamilyTable => {
                    let family_id = hidden_family_subject(hidden)?;
                    ArtifactValue::Bytes(self.route_family_table_bytes_in_artifact(artifact, family_id)?)
                }
                HiddenParamPurposeArtifact::RouteFamilyProof => {
                    let family_id = hidden_family_subject(hidden)?;
                    let route_proof_id = hidden
                        .route_proof_id
                        .as_deref()
                        .ok_or_else(|| BuilderError::MissingHiddenRouteProof { param: hidden.name.clone() })?;
                    ArtifactValue::Bytes(self.route_template_proof_bytes_for_family(artifact, route_proof_id, family_id)?)
                }
                HiddenParamPurposeArtifact::StateExpansionPreimage => {
                    self.state_expansion_preimage_arg(artifact, contract_ref.name, contract, hidden, contexts.input_values.state)?
                }
                HiddenParamPurposeArtifact::ObservedOutputFieldValue => {
                    self.observed_output_field_arg(artifact, hidden, contexts.observed)?
                }
            });
        }
        Ok(args)
    }

    fn lower_arg_values(
        &self,
        actor_name: &str,
        entry_name: &str,
        sil_entry: &SilEntryArtifact,
        artifact_entry: &EntryArtifact,
        user_args: Vec<ArgValue>,
    ) -> BuilderResult<(Vec<ArtifactValue>, BTreeMap<String, String>)> {
        let mut artifact_args = Vec::with_capacity(user_args.len());
        let mut template_selectors = BTreeMap::new();

        for (idx, arg) in user_args.into_iter().enumerate() {
            match arg {
                ArgValue::Value(value) => {
                    if let Some(param) = sil_entry.params.get(idx)
                        && let Some(selector) = artifact_entry.template_selectors.iter().find(|selector| selector.name == param.name)
                        && let Some(fixed) = &selector.fixed_actor
                        && let ArtifactValue::Int(choice) = &value
                    {
                        let selected =
                            usize::try_from(*choice).ok().and_then(|index| selector.variants.get(index)).ok_or_else(|| {
                                BuilderError::InvalidTemplateSelectorChoice {
                                    selector: selector.name.clone(),
                                    actor: choice.to_string(),
                                }
                            })?;
                        if selected != fixed {
                            return Err(BuilderError::InvalidTemplateSelectorChoice {
                                selector: selector.name.clone(),
                                actor: selected.clone(),
                            });
                        }
                        template_selectors.insert(selector.name.clone(), selected.clone());
                    }
                    artifact_args.push(value);
                }
                ArgValue::Actor(selected_actor) => {
                    let Some(param) = sil_entry.params.get(idx) else {
                        return Err(BuilderError::ActorArgumentWithoutSelector {
                            actor: actor_name.to_string(),
                            entry: entry_name.to_string(),
                            param: format!("#{idx}"),
                            selected_actor,
                        });
                    };
                    let selector =
                        artifact_entry.template_selectors.iter().find(|selector| selector.name == param.name).ok_or_else(|| {
                            BuilderError::ActorArgumentWithoutSelector {
                                actor: actor_name.to_string(),
                                entry: entry_name.to_string(),
                                param: param.name.clone(),
                                selected_actor: selected_actor.clone(),
                            }
                        })?;
                    let variant_index = selector.variants.iter().position(|variant| variant == &selected_actor).ok_or_else(|| {
                        BuilderError::InvalidTemplateSelectorChoice { selector: selector.name.clone(), actor: selected_actor.clone() }
                    })?;
                    if let Some(fixed) = &selector.fixed_actor
                        && &selected_actor != fixed
                    {
                        return Err(BuilderError::InvalidTemplateSelectorChoice {
                            selector: selector.name.clone(),
                            actor: selected_actor,
                        });
                    }
                    template_selectors.insert(selector.name.clone(), selected_actor);
                    artifact_args.push(ArtifactValue::Int(variant_index as i64));
                }
            }
        }

        Ok((artifact_args, template_selectors))
    }

    pub fn covenant_utxo(
        &self,
        actor: impl Into<ActorPath>,
        source_state: BTreeMap<String, ArtifactValue>,
        value: u64,
        block_daa_score: u64,
        is_coinbase: bool,
        covenant_id: Option<Hash>,
    ) -> BuilderResult<UtxoEntry> {
        Ok(UtxoEntry::new(
            value,
            self.script_public_key_for_actor(actor.into(), source_state)?,
            block_daa_score,
            is_coinbase,
            covenant_id,
        ))
    }

    pub fn transaction_input(previous_outpoint: TransactionOutpoint, signature_script: Vec<u8>) -> TransactionInput {
        TransactionInput::new_with_compute_budget(previous_outpoint, signature_script, 0, 0)
    }

    pub fn transaction(inputs: Vec<TransactionInput>, outputs: Vec<TransactionOutput>) -> Transaction {
        Transaction::new(TX_VERSION_TOCCATA, inputs, outputs, 0, Default::default(), 0, vec![])
    }

    /// Return the template handle by which an external app observes `actor` as
    /// `actor_type<state>`.
    ///
    /// A physical storage state and its authored expanded state are two views
    /// of the same handle. Expansion changes state decoding, not actor identity.
    pub fn actor_type_handle(&self, actor: impl Into<ActorPath>, state: &str) -> BuilderResult<Vec<u8>> {
        let actor = actor.into();
        let artifact = match &actor.app {
            Some(app) => self.bundle.app(app)?,
            None => self.bundle.primary(),
        };
        Ok(self.actor_type_template_in_artifact(artifact, &actor.actor, state)?.hash.to_vec())
    }

    /// Look up the exported template for `actor_type<state>` in the actor's
    /// defining artifact. Callers use it for both the hash and the witnesses.
    fn actor_type_template_in_artifact(
        &self,
        artifact: &'a Artifact,
        actor: &str,
        state: &str,
    ) -> BuilderResult<&'a ActorTemplateArtifact> {
        let actor_artifact = artifact
            .argent
            .actors
            .iter()
            .find(|candidate| candidate.name == actor)
            .ok_or_else(|| BuilderError::UnknownActor(actor.to_string()))?;
        // An expanded actor supports both the authored and base state names.
        // Its handle leaves only the base layout open between prefix and suffix.
        let expanded_base = artifact
            .argent
            .state_expansions
            .iter()
            .find(|expansion| expansion.state == actor_artifact.state)
            .map(|expansion| expansion.base.as_str());
        let storage_state = expanded_base.unwrap_or(&actor_artifact.state);
        let supports_view = state == storage_state || state == actor_artifact.state;
        let handle = artifact
            .argent
            .template_plan
            .templates
            .iter()
            .find(|template| template.actor == actor)
            .ok_or_else(|| BuilderError::MissingActorTypeHandle { actor: actor.to_string(), state: state.to_string() })?;
        let handle = &handle.actor_type_handle;
        if handle.state != storage_state || !supports_view {
            return Err(BuilderError::MissingActorTypeHandle { actor: actor.to_string(), state: state.to_string() });
        }
        Ok(&handle.template)
    }

    /// Look up the exported template for a dynamic `actor_type<expected_state>`
    /// declared in `observing_artifact`, allowing structurally equivalent
    /// lowered layouts across independently authored apps (for example a
    /// non-virtual copy of an abstract base state).
    fn actor_type_template_for_observed_state(
        &self,
        observing_artifact: &'a Artifact,
        artifact: &'a Artifact,
        actor: &str,
        expected_state: &str,
    ) -> BuilderResult<&'a ActorTemplateArtifact> {
        let actor_artifact = artifact
            .argent
            .actors
            .iter()
            .find(|candidate| candidate.name == actor)
            .ok_or_else(|| BuilderError::UnknownActor(actor.to_string()))?;
        let expanded_base = artifact
            .argent
            .state_expansions
            .iter()
            .find(|expansion| expansion.state == actor_artifact.state)
            .map(|expansion| expansion.base.as_str());
        let storage_state = expanded_base.unwrap_or(&actor_artifact.state);
        let expected_layout = state_artifact(observing_artifact, expected_state)?;
        let found_layout = state_artifact(artifact, &actor_artifact.state)?;
        let handle = artifact
            .argent
            .template_plan
            .templates
            .iter()
            .find(|template| template.actor == actor)
            .ok_or_else(|| BuilderError::MissingActorTypeHandle { actor: actor.to_string(), state: expected_state.to_string() })?;
        let handle = &handle.actor_type_handle;
        if handle.state != storage_state || !same_lowered_state_layout(expected_layout, found_layout) {
            return Err(BuilderError::MissingActorTypeHandle { actor: actor.to_string(), state: expected_state.to_string() });
        }
        Ok(&handle.template)
    }

    fn validate_actor_interface(&self, observing_artifact: &Artifact, app: &str, actor: &str) -> BuilderResult<()> {
        let artifact = self.bundle.app(app)?;
        let observing_app = artifact_app_alias(&observing_artifact.app);
        let expected = find_interface(&observing_artifact.argent.interfaces.imports, &artifact.app, actor)
            .ok_or_else(|| BuilderError::MissingInterface { app: observing_app, direction: "import", actor: actor.to_string() })?;
        let found = find_interface(&artifact.argent.interfaces.exports, &artifact.app, actor)
            .ok_or_else(|| BuilderError::MissingInterface { app: app.to_string(), direction: "export", actor: actor.to_string() })?;
        if expected.id != found.id
            || expected.app != found.app
            || expected.actor != found.actor
            || expected.state != found.state
            || expected.fingerprint_hex != found.fingerprint_hex
        {
            return Err(BuilderError::InterfaceMismatch {
                app: app.to_string(),
                actor: actor.to_string(),
                expected_fingerprint: expected.fingerprint_hex.clone(),
                found_fingerprint: found.fingerprint_hex.clone(),
            });
        }
        Ok(())
    }

    fn observed_contract_ref(&self, observing_artifact: &'a Artifact, app: &str, contract: &str) -> BuilderResult<ContractRef<'a>> {
        let alias = artifact_app_alias(app);
        self.validate_actor_interface(observing_artifact, &alias, contract)?;
        self.contract_ref_in_app(&alias, contract)
    }

    /// Resolve a shared actor-template subject in the primary or an imported app.
    fn actor_subject_contract_ref(&self, primary_artifact: &'a Artifact, actor: &str) -> BuilderResult<ContractRef<'a>> {
        if primary_artifact.sil_abi.contract(actor).is_some() {
            return self.contract_ref_in_artifact(primary_artifact, actor);
        }
        let (app, contract) = actor.split_once("::").ok_or_else(|| BuilderError::UnknownActor(actor.to_string()))?;
        self.observed_contract_ref(primary_artifact, app, contract)
    }

    /// Find a compiled contract by its exact name in this artifact only.
    fn contract_in_artifact(&self, artifact: &'a Artifact, name: &str) -> BuilderResult<&'a SilContractArtifact> {
        artifact.sil_abi.contract(name).ok_or_else(|| BuilderError::UnknownActor(name.to_string()))
    }

    fn contract_ref_in_artifact(&self, artifact: &'a Artifact, name: &str) -> BuilderResult<ContractRef<'a>> {
        let contract = self.contract_in_artifact(artifact, name)?;
        let name =
            artifact.sil_abi.contracts.get_key_value(name).map(|(name, _)| name.as_str()).expect("contract lookup just succeeded");
        Ok(ContractRef { artifact, name, contract })
    }

    fn contract_ref_in_app(&self, app: &str, name: &str) -> BuilderResult<ContractRef<'a>> {
        self.contract_ref_in_artifact(self.bundle.app(app)?, name)
    }

    /// Resolve the target actor for a hidden parameter and choose the template
    /// the generated check expects. Fixed targets in this app use the Sil
    /// template. Linked and open targets use the exported actor template.
    fn hidden_template(
        &self,
        primary_artifact: &'a Artifact,
        hidden: &HiddenParamArtifact,
        entry: &'a EntryArtifact,
        template_selectors: &BTreeMap<String, String>,
        contexts: HiddenArgContexts<'_>,
    ) -> BuilderResult<TemplateRef<'a>> {
        let contract_ref = self.hidden_template_contract_ref(primary_artifact, hidden, entry, template_selectors, contexts)?;
        // For an open target, the transaction supplies the actor, but the
        // entry declaration says which state view that actor must expose.
        let open_state = match &hidden.subject {
            HiddenParamSubjectArtifact::ObservedActor { observe, side, handle, .. } => {
                match &self.observed_actor(entry, observe, *side, handle)?.target {
                    ObservedTargetArtifact::DynamicActor { state } => Some(state.as_str()),
                    ObservedTargetArtifact::StaticActor { .. } => None,
                }
            }
            HiddenParamSubjectArtifact::SpawnActor { spawn, handle, .. } => entry
                .spawns
                .iter()
                .find(|candidate| candidate.name == *spawn)
                .and_then(|spawn| spawn.outputs.iter().find(|output| output.name == *handle))
                .map(|output| output.state.as_str()),
            _ => None,
        };
        let Some(contract_ref) = contract_ref else {
            let state = open_state.expect("only an empty open range needs a template fallback");
            return self.empty_open_template(primary_artifact, hidden, entry, state, contexts.input_values);
        };
        let imported_app = match &hidden.subject {
            HiddenParamSubjectArtifact::Actor { actor } => actor.split_once("::").map(|(app, _)| app),
            HiddenParamSubjectArtifact::ObservedActor { observe, side, handle, .. } => {
                match &self.observed_actor(entry, observe, *side, handle)?.target {
                    ObservedTargetArtifact::StaticActor { app, .. } => Some(app.as_str()),
                    ObservedTargetArtifact::DynamicActor { .. } => None,
                }
            }
            _ => None,
        };
        if let Some(imported_app) = imported_app {
            // An explicit app name can still refer to the current app.
            if imported_app == primary_artifact.app {
                return Ok(TemplateRef::Sil(contract_ref.contract));
            }
            let actor_state = self.actor_ref_in_artifact(contract_ref.artifact, contract_ref.name)?.actor.state.clone();
            let template = contract_ref
                .artifact
                .argent
                .template_plan
                .templates
                .iter()
                .find(|template| template.actor == contract_ref.name)
                .ok_or_else(|| BuilderError::MissingActorTypeHandle { actor: contract_ref.name.to_string(), state: actor_state })?;
            return Ok(TemplateRef::ActorType(&template.actor_type_handle.template));
        }
        let Some(open_state) = open_state else {
            return Ok(TemplateRef::Sil(contract_ref.contract));
        };
        // Witnesses for an `actor_type<State>` target must match its exported template hash.
        // The exported template fixes compiler-owned route fields in its prefix;
        // the canonical Sil template leaves them in the state span.
        let template =
            self.actor_type_template_for_observed_state(primary_artifact, contract_ref.artifact, contract_ref.name, open_state)?;
        Ok(TemplateRef::ActorType(template))
    }

    /// An empty range may be the designated provider for another use of the
    /// same actor type. Resolve the shared witness from the explicit handle,
    /// not from a different transaction member at an adjacent position.
    fn empty_open_template(
        &self,
        observing_artifact: &'a Artifact,
        hidden: &HiddenParamArtifact,
        entry: &EntryArtifact,
        state: &str,
        input_values: InputActorTypeValues<'_>,
    ) -> BuilderResult<TemplateRef<'a>> {
        let actor = match &hidden.subject {
            HiddenParamSubjectArtifact::ObservedActor { actor, .. } | HiddenParamSubjectArtifact::SpawnActor { actor, .. } => actor,
            _ => unreachable!("only observations and spawns can have an empty open range"),
        };
        let error =
            |message| BuilderError::InvalidTransition { actor: entry.abi.contract.clone(), entry: entry.name.clone(), message };
        if hidden.purpose == HiddenParamPurposeArtifact::TemplateHash {
            return Err(error(format!("cannot infer actor type `{actor}` from an empty observed range")));
        }
        let Some(ArtifactValue::Bytes(hash)) = input_values.get(actor) else {
            return Err(error(format!("open range actor expression `{actor}` does not resolve to an actor-type handle")));
        };
        let hash = <&[u8; 32]>::try_from(hash.as_slice())
            .map_err(|_| error(format!("open range actor expression `{actor}` resolved to {} bytes, expected 32", hash.len())))?;
        for artifact in self.bundle.apps.values().copied() {
            for receipt in &artifact.argent.template_plan.templates {
                if &receipt.actor_type_handle.template.hash == hash
                    && let Ok(template) =
                        self.actor_type_template_for_observed_state(observing_artifact, artifact, &receipt.actor, state)
                {
                    return Ok(TemplateRef::ActorType(template));
                }
            }
        }
        // No attached artifact exposes this handle. All uses of the witness are
        // template checks; unused ABI slots can carry zero lengths or empty bytes.
        Ok(TemplateRef::Unused)
    }

    fn hidden_template_contract_ref(
        &self,
        primary_artifact: &'a Artifact,
        hidden: &HiddenParamArtifact,
        entry: &'a EntryArtifact,
        template_selectors: &BTreeMap<String, String>,
        contexts: HiddenArgContexts<'_>,
    ) -> BuilderResult<Option<ContractRef<'a>>> {
        match &hidden.subject {
            HiddenParamSubjectArtifact::Actor { actor } => self.actor_subject_contract_ref(primary_artifact, actor),
            HiddenParamSubjectArtifact::ObservedActor { observe, side, handle, actor } => {
                let declaration = self.observed_actor(entry, observe, *side, handle)?;
                match &declaration.target {
                    ObservedTargetArtifact::StaticActor { app, actor } if app == &primary_artifact.app => {
                        self.contract_ref_in_artifact(primary_artifact, actor)
                    }
                    ObservedTargetArtifact::StaticActor { app, actor } => self.observed_contract_ref(primary_artifact, app, actor),
                    ObservedTargetArtifact::DynamicActor { .. } => {
                        let context = contexts
                            .observed
                            .and_then(|contexts| contexts.get(observe))
                            .ok_or_else(|| BuilderError::MissingObservedCovenant { observe: observe.clone() })?;
                        let observed_actor = match side {
                            ObservedActorSideArtifact::Input => {
                                context.inputs.get(handle).map(|items| items.first().map(|observed| observed.actor.as_str()))
                            }
                            ObservedActorSideArtifact::Output => {
                                context.outputs.get(handle).map(|items| items.first().map(|observed| observed.actor.as_str()))
                            }
                        };
                        if matches!(observed_actor, Some(None)) && !declaration.cardinality.is_one() {
                            return Ok(None);
                        }
                        let observed_actor = observed_actor.flatten().unwrap_or(actor.as_str());
                        self.contract_ref_in_app(context.require_app(observe)?, observed_actor)
                    }
                }
            }
            HiddenParamSubjectArtifact::SpawnActor { spawn, handle, .. } => {
                let (app, actor) = match contexts.spawn_output(entry, spawn, handle)? {
                    SpawnedOutputContext::One { app, actor, .. } => (app, actor),
                    SpawnedOutputContext::Range { first_actor: Some((app, actor)), .. } => (app, actor),
                    SpawnedOutputContext::Range { first_actor: None, .. } => return Ok(None),
                };
                self.contract_ref_in_app(app, actor)
            }
            HiddenParamSubjectArtifact::TemplateSelector { .. } => {
                let actor = hidden_template_actor(hidden, entry, template_selectors)?;
                self.contract_ref_in_artifact(primary_artifact, &actor)
            }
            HiddenParamSubjectArtifact::RouteFamily { .. }
            | HiddenParamSubjectArtifact::StateExpansion { .. }
            | HiddenParamSubjectArtifact::ObservedOutputField { .. } => {
                Err(BuilderError::UnexpectedHiddenSubject { param: hidden.name.clone(), expected: "actor or template selector" })
            }
        }
        .map(Some)
    }

    fn runtime_state_plan(&self, artifact: &'a Artifact, contract_name: &str) -> Option<&'a RuntimeStatePlanArtifact> {
        artifact.argent.template_plan.runtime_states.iter().find(|state| state.contract == contract_name)
    }

    fn actor_ref_in_artifact(&self, artifact: &'a Artifact, name: &str) -> BuilderResult<ActorRef<'a>> {
        artifact
            .argent
            .actors
            .iter()
            .find(|actor| actor.name == name)
            .map(|actor| ActorRef { artifact, actor })
            .ok_or_else(|| BuilderError::UnknownActor(name.to_string()))
    }

    fn entry_ref_for_actor(&self, actor_ref: ActorRef<'a>, actor_name: &str, entry_name: &str) -> BuilderResult<&'a EntryArtifact> {
        actor_ref
            .actor
            .entries
            .iter()
            .find(|entry| entry.name == entry_name)
            .ok_or_else(|| BuilderError::UnknownEntry { actor: actor_name.to_string(), entry: entry_name.to_string() })
    }

    fn observe(
        &self,
        actor_name: &str,
        entry_name: &str,
        entry: &'a EntryArtifact,
        observe_name: &str,
    ) -> BuilderResult<&'a ObserveArtifact> {
        entry.observes.iter().find(|observe| observe.name == observe_name).ok_or_else(|| BuilderError::UnknownObserve {
            actor: actor_name.to_string(),
            entry: entry_name.to_string(),
            observe: observe_name.to_string(),
        })
    }

    fn observed_actor(
        &self,
        entry: &'a EntryArtifact,
        observe_name: &str,
        side: ObservedActorSideArtifact,
        handle: &str,
    ) -> BuilderResult<&'a ObservedActorArtifact> {
        let observe = self.observe(&entry.abi.contract, &entry.name, entry, observe_name)?;
        let actors = match side {
            ObservedActorSideArtifact::Input => &observe.inputs,
            ObservedActorSideArtifact::Output => &observe.outputs,
        };
        actors.iter().find(|actor| actor.name == handle).ok_or_else(|| BuilderError::MissingObservedActor {
            observe: observe_name.to_string(),
            side: side.into(),
            handle: handle.to_string(),
        })
    }

    fn validate_observed_contexts(
        &self,
        observing_artifact: &'a Artifact,
        actor_name: &str,
        entry_name: &str,
        entry: &EntryArtifact,
        observed: &BTreeMap<String, ObservedCovenantContext>,
    ) -> BuilderResult<()> {
        for observe_name in observed.keys() {
            self.observe(actor_name, entry_name, entry, observe_name)?;
        }
        for observe in &entry.observes {
            let context =
                observed.get(&observe.name).ok_or_else(|| BuilderError::MissingObservedCovenant { observe: observe.name.clone() })?;
            self.validate_observed_covenant(observing_artifact, &observe.name, observe, context)?;
        }
        Ok(())
    }

    fn validate_observed_covenant(
        &self,
        observing_artifact: &'a Artifact,
        observe_name: &str,
        observe: &ObserveArtifact,
        context: &ObservedCovenantContext,
    ) -> BuilderResult<()> {
        let Some(app) = context.app.as_deref() else {
            // Both counts have been checked, and there are no members to validate.
            return Ok(());
        };
        self.bundle.app(app)?;
        self.validate_observed_inputs(observing_artifact, app, observe_name, &observe.inputs, &context.inputs)?;
        self.validate_observed_outputs(observing_artifact, app, observe_name, &observe.outputs, &context.outputs)
    }

    fn validate_observed_inputs(
        &self,
        observing_artifact: &'a Artifact,
        app: &str,
        observe_name: &str,
        expected: &[ObservedActorArtifact],
        inputs: &BTreeMap<String, Vec<ObservedInput>>,
    ) -> BuilderResult<()> {
        for handle in inputs.keys() {
            if expected.iter().all(|input| &input.name != handle) {
                return Err(BuilderError::UnknownObservedActor {
                    observe: observe_name.to_string(),
                    side: Side::In,
                    handle: handle.clone(),
                });
            }
        }
        for input in expected {
            let members = inputs.get(&input.name).ok_or_else(|| BuilderError::MissingObservedActor {
                observe: observe_name.to_string(),
                side: Side::In,
                handle: input.name.clone(),
            })?;
            for observed in members {
                self.validate_observed_actor(
                    observing_artifact,
                    app,
                    observe_name,
                    ObservedActorSideArtifact::Input,
                    input,
                    &observed.actor,
                )?;
                let contract_ref = self.contract_ref_in_app(app, &observed.actor)?;
                let expected_script_public_key =
                    pay_to_script_hash_script(&self.redeem_script_for_contract(contract_ref, observed.state.clone())?);
                if observed.utxo.script_public_key != expected_script_public_key {
                    return Err(BuilderError::ObservedUtxoScriptMismatch {
                        observe: observe_name.to_string(),
                        handle: input.name.clone(),
                        actor: observed.actor.clone(),
                    });
                }
            }
        }
        Ok(())
    }

    fn validate_observed_outputs(
        &self,
        observing_artifact: &'a Artifact,
        app: &str,
        observe_name: &str,
        expected: &[ObservedActorArtifact],
        outputs: &BTreeMap<String, Vec<ObservedOutput>>,
    ) -> BuilderResult<()> {
        for handle in outputs.keys() {
            if expected.iter().all(|output| &output.name != handle) {
                return Err(BuilderError::UnknownObservedActor {
                    observe: observe_name.to_string(),
                    side: Side::Out,
                    handle: handle.clone(),
                });
            }
        }
        for output in expected {
            let members = outputs.get(&output.name).ok_or_else(|| BuilderError::MissingObservedActor {
                observe: observe_name.to_string(),
                side: Side::Out,
                handle: output.name.clone(),
            })?;
            for observed in members {
                self.validate_observed_actor(
                    observing_artifact,
                    app,
                    observe_name,
                    ObservedActorSideArtifact::Output,
                    output,
                    &observed.actor,
                )?;
                let contract_ref = self.contract_ref_in_app(app, &observed.actor)?;
                self.redeem_script_for_contract(contract_ref, observed.state.clone())?;
            }
        }
        Ok(())
    }

    fn validate_observed_actor(
        &self,
        observing_artifact: &'a Artifact,
        app: &str,
        observe_name: &str,
        side: ObservedActorSideArtifact,
        expected: &ObservedActorArtifact,
        found_actor: &str,
    ) -> BuilderResult<()> {
        match &expected.target {
            ObservedTargetArtifact::DynamicActor { state: expected_state } => {
                let found = self.actor_ref_in_artifact(self.bundle.app(app)?, found_actor)?;
                let expected_layout = state_artifact(observing_artifact, expected_state)?;
                let found_layout = state_artifact(found.artifact, &found.actor.state)?;
                if !same_lowered_state_layout(expected_layout, found_layout) {
                    return Err(BuilderError::ObservedStateLayoutMismatch {
                        observe: observe_name.to_string(),
                        side: side.into(),
                        handle: expected.name.clone(),
                        state: expected_state.clone(),
                        actor: found_actor.to_string(),
                    });
                }
                Ok(())
            }
            ObservedTargetArtifact::StaticActor { app: expected_app, actor: expected_actor } => {
                let expected_alias = artifact_app_alias(expected_app);
                if app != expected_alias {
                    return Err(BuilderError::ObservedAppMismatch {
                        observe: observe_name.to_string(),
                        expected: expected_alias,
                        found: app.to_string(),
                    });
                }
                if expected_actor != found_actor {
                    return Err(BuilderError::ObservedActorMismatch {
                        observe: observe_name.to_string(),
                        side: side.into(),
                        handle: expected.name.clone(),
                        expected: expected_actor.clone(),
                        found: found_actor.to_string(),
                    });
                }
                if expected_app == &observing_artifact.app {
                    self.contract_in_artifact(observing_artifact, expected_actor)?;
                    Ok(())
                } else {
                    self.validate_actor_interface(observing_artifact, app, expected_actor)
                }
            }
        }
    }

    /// Convert authored state to physical fields, hashing expansions and deriving route commitments.
    fn runtime_state_values(
        &self,
        artifact: &'a Artifact,
        contract_name: &str,
        contract: &SilContractArtifact,
        mut source_state: BTreeMap<String, ArtifactValue>,
    ) -> BuilderResult<BTreeMap<String, ArtifactValue>> {
        let mut role_by_field = BTreeMap::new();
        let actor_state = &self.actor_ref_in_artifact(artifact, contract_name)?.actor.state;
        if let Some(runtime_plan) = self.runtime_state_plan(artifact, contract_name) {
            if runtime_plan.source != *actor_state {
                return Err(BuilderError::RuntimeStatePlanMismatch {
                    contract: contract_name.to_string(),
                    message: format!("source `{}` does not match actor state `{actor_state}`", runtime_plan.source),
                });
            }
            let sil_fields_by_name =
                contract.runtime_state.fields.iter().map(|field| field.name.as_str()).collect::<std::collections::BTreeSet<_>>();
            for field_role in &runtime_plan.field_roles {
                if !sil_fields_by_name.contains(field_role.name.as_str()) {
                    return Err(BuilderError::RuntimeStatePlanMismatch {
                        contract: contract_name.to_string(),
                        message: format!("field role `{}` does not match any Sil ABI runtime field", field_role.name),
                    });
                }
                if role_by_field.insert(field_role.name.as_str(), field_role).is_some() {
                    return Err(BuilderError::RuntimeStatePlanMismatch {
                        contract: contract_name.to_string(),
                        message: format!("field role `{}` is duplicated", field_role.name),
                    });
                }
            }
        }

        let actor_state_artifact = state_artifact(artifact, actor_state)?;
        let mut values = BTreeMap::new();
        for field in &contract.runtime_state.fields {
            match role_by_field.get(field.name.as_str()) {
                None => {
                    let value = if let Some(memory_state) = state_expansion_memory_for_field(artifact, actor_state, &field.name) {
                        let payload = self.state_expansion_preimage_payload(
                            artifact,
                            contract_name,
                            contract,
                            &field.name,
                            memory_state,
                            &mut source_state,
                        )?;
                        ArtifactValue::Bytes(blake3_32(&payload))
                    } else if actor_state_artifact
                        .fields
                        .iter()
                        .any(|candidate| candidate.name == field.name && candidate.virtual_slot)
                    {
                        if source_state.contains_key(&field.name) {
                            return Err(BuilderError::HiddenRuntimeFieldProvided {
                                contract: contract_name.to_string(),
                                field: field.name.clone(),
                            });
                        }
                        ArtifactValue::Bytes(vec![0u8; 32])
                    } else {
                        source_state.remove(&field.name).ok_or_else(|| CodecError::MissingField(field.name.clone()))?
                    };
                    values.insert(field.name.clone(), value);
                }
                Some(field_role) => {
                    if source_state.contains_key(&field.name) {
                        return Err(BuilderError::HiddenRuntimeFieldProvided {
                            contract: contract_name.to_string(),
                            field: field.name.clone(),
                        });
                    }
                    match &field_role.role {
                        RuntimeFieldRoleArtifact::Template { .. }
                        | RuntimeFieldRoleArtifact::TemplateTable { .. }
                        | RuntimeFieldRoleArtifact::TemplateDigest { .. }
                        | RuntimeFieldRoleArtifact::TemplateRoot { .. } => {
                            let runtime_plan = self
                                .runtime_state_plan(artifact, contract_name)
                                .expect("generated field roles come from a runtime state plan");
                            values.insert(
                                field.name.clone(),
                                ArtifactValue::Bytes(
                                    fixed_runtime_context_value(&artifact.argent.template_plan, runtime_plan, field_role).map_err(
                                        |source| BuilderError::ArtifactVerification {
                                            app: artifact_app_alias(&artifact.app),
                                            source: Box::new(source.into()),
                                        },
                                    )?,
                                ),
                            );
                        }
                    }
                }
            }
        }
        if let Some(extra) = source_state.into_keys().next() {
            return Err(CodecError::UnknownField(extra).into());
        }
        Ok(values)
    }

    fn state_expansion_preimage_arg(
        &self,
        artifact: &'a Artifact,
        contract_name: &str,
        contract: &SilContractArtifact,
        hidden: &HiddenParamArtifact,
        source_state: &BTreeMap<String, ArtifactValue>,
    ) -> BuilderResult<ArtifactValue> {
        let HiddenParamSubjectArtifact::StateExpansion { state, field, memory_state } = &hidden.subject else {
            return Err(BuilderError::UnexpectedHiddenSubject { param: hidden.name.clone(), expected: "state expansion" });
        };
        let actor_state = &self.actor_ref_in_artifact(artifact, contract_name)?.actor.state;
        if state != actor_state {
            return Err(BuilderError::UnexpectedHiddenSubject {
                param: hidden.name.clone(),
                expected: "current contract state expansion",
            });
        }
        let mut source_state = source_state.clone();
        Ok(ArtifactValue::Bytes(self.state_expansion_preimage_payload(
            artifact,
            contract_name,
            contract,
            field,
            memory_state,
            &mut source_state,
        )?))
    }

    fn observed_output_field_arg(
        &self,
        observing_artifact: &'a Artifact,
        hidden: &HiddenParamArtifact,
        observed: Option<&BTreeMap<String, ObservedCovenantContext>>,
    ) -> BuilderResult<ArtifactValue> {
        let HiddenParamSubjectArtifact::ObservedOutputField { observe, handle, state, field } = &hidden.subject else {
            return Err(BuilderError::UnexpectedHiddenSubject { param: hidden.name.clone(), expected: "observed output field" });
        };
        let context = observed
            .and_then(|contexts| contexts.get(observe))
            .ok_or_else(|| BuilderError::MissingObservedCovenant { observe: observe.clone() })?;
        // Virtual output fields are supplied only for singleton open observations.
        let output = context
            .outputs
            .get(handle)
            .and_then(|members| match members.as_slice() {
                [output] => Some(output),
                _ => None,
            })
            .ok_or_else(|| BuilderError::MissingObservedActor { observe: observe.clone(), side: Side::Out, handle: handle.clone() })?;
        let contract_ref = self.contract_ref_in_app(context.require_app(observe)?, &output.actor)?;
        let actor_state = &self.actor_ref_in_artifact(contract_ref.artifact, contract_ref.name)?.actor.state;
        let expected_layout = state_artifact(observing_artifact, state)?;
        let found_layout = state_artifact(contract_ref.artifact, actor_state)?;
        if !same_lowered_state_layout(expected_layout, found_layout) {
            return Err(BuilderError::ObservedStateLayoutMismatch {
                observe: observe.clone(),
                side: Side::Out,
                handle: handle.clone(),
                state: state.clone(),
                actor: output.actor.clone(),
            });
        }
        let values =
            self.runtime_state_values(contract_ref.artifact, contract_ref.name, contract_ref.contract, output.state.clone())?;
        values.get(field).cloned().ok_or_else(|| CodecError::MissingField(field.clone()).into())
    }

    fn state_expansion_preimage_payload(
        &self,
        artifact: &'a Artifact,
        contract_name: &str,
        contract: &SilContractArtifact,
        digest_field: &str,
        memory_state: &str,
        source_state: &mut BTreeMap<String, ArtifactValue>,
    ) -> BuilderResult<Vec<u8>> {
        let memory = state_artifact(artifact, memory_state)?;
        let Some(ArtifactValue::Object(fields)) = source_state.remove(digest_field) else {
            return Err(BuilderError::MissingStateExpansionPreimage {
                contract: contract_name.to_string(),
                field: digest_field.to_string(),
                memory_state: memory_state.to_string(),
            });
        };
        for field in &memory.fields {
            if !fields.contains_key(&field.name) {
                return Err(BuilderError::MissingStateExpansionPreimage {
                    contract: contract_name.to_string(),
                    field: digest_field.to_string(),
                    memory_state: memory_state.to_string(),
                });
            }
        }
        Ok(encode_struct_payload(&artifact.sil_abi, contract, memory_state, &fields)?)
    }

    fn route_template_proof_in_artifact(
        &self,
        artifact: &'a Artifact,
        route_proof_id: &str,
    ) -> BuilderResult<&'a RouteTemplateProofArtifact> {
        artifact
            .argent
            .template_plan
            .route_proofs
            .iter()
            .find(|proof| proof.id == route_proof_id)
            .ok_or_else(|| BuilderError::UnknownRouteProof(route_proof_id.to_string()))
    }

    fn route_template_proof_bytes_for_family(
        &self,
        artifact: &'a Artifact,
        route_proof_id: &str,
        family_id: &str,
    ) -> BuilderResult<Vec<u8>> {
        let proof_receipt = self.route_template_proof_in_artifact(artifact, route_proof_id)?;
        let leaf = proof_receipt
            .leaves
            .iter()
            .find(|leaf| {
                matches!(&leaf.leaf, RouteTemplateLeafArtifact::RouteFamily { family_id: leaf_family, .. } if leaf_family == family_id)
            })
            .ok_or_else(|| BuilderError::MissingRouteProofLeaf {
                route_proof_id: route_proof_id.to_string(),
                leaf: family_id.to_string(),
            })?;
        encode_route_proof_steps(&leaf.proof)
    }

    fn route_template_proof_bytes_for_actor(
        &self,
        artifact: &'a Artifact,
        route_proof_id: &str,
        actor: &str,
    ) -> BuilderResult<Vec<u8>> {
        let proof_receipt = self.route_template_proof_in_artifact(artifact, route_proof_id)?;
        let leaf = proof_receipt
            .leaves
            .iter()
            .find(|leaf| matches!(&leaf.leaf, RouteTemplateLeafArtifact::Template { actor: leaf_actor, .. } if leaf_actor == actor))
            .ok_or_else(|| BuilderError::MissingRouteProofLeaf {
                route_proof_id: route_proof_id.to_string(),
                leaf: actor.to_string(),
            })?;
        encode_route_proof_steps(&leaf.proof)
    }

    fn route_family_table_bytes_in_artifact(&self, artifact: &'a Artifact, family_id: &str) -> BuilderResult<Vec<u8>> {
        let family = artifact
            .argent
            .template_plan
            .route_families
            .iter()
            .find(|family| family.id == family_id)
            .ok_or_else(|| BuilderError::UnknownRouteFamily(family_id.to_string()))?;
        let route_table = artifact
            .argent
            .template_plan
            .route_tables
            .iter()
            .find(|table| table.id == family.table_id)
            .ok_or_else(|| BuilderError::UnknownRouteTable(family.table_id.clone()))?;
        let mut table = Vec::with_capacity(route_table.byte_len);
        for entry in &route_table.entries {
            match &entry.leaf {
                RouteTemplateLeafArtifact::Template { actor, .. } => {
                    table.extend_from_slice(&self.contract_in_artifact(artifact, actor)?.compiled.template_hash);
                }
                RouteTemplateLeafArtifact::RouteFamily { family_id, .. } => {
                    return Err(BuilderError::NestedRouteFamilyTableLeaf {
                        table_id: route_table.id.clone(),
                        family_id: family_id.clone(),
                    });
                }
            }
        }
        Ok(table)
    }
}

fn check_artifact_consistency(app: &str, artifact: &Artifact) -> BuilderResult<()> {
    artifact
        .check_consistency()
        .map_err(|source| BuilderError::ArtifactVerification { app: app.to_string(), source: Box::new(source) })?;
    Ok(())
}

fn find_interface<'a>(interfaces: &'a [ActorInterfaceArtifact], app: &str, actor: &str) -> Option<&'a ActorInterfaceArtifact> {
    interfaces.iter().find(|interface| interface.app == app && interface.actor == actor)
}

fn hidden_actor_subject(hidden: &HiddenParamArtifact) -> BuilderResult<&str> {
    match &hidden.subject {
        HiddenParamSubjectArtifact::Actor { actor } => Ok(actor.as_str()),
        HiddenParamSubjectArtifact::ObservedActor { actor, .. } => Ok(actor.as_str()),
        HiddenParamSubjectArtifact::SpawnActor { actor, .. } => Ok(actor.as_str()),
        HiddenParamSubjectArtifact::RouteFamily { .. }
        | HiddenParamSubjectArtifact::TemplateSelector { .. }
        | HiddenParamSubjectArtifact::ObservedOutputField { .. }
        | HiddenParamSubjectArtifact::StateExpansion { .. } => {
            Err(BuilderError::UnexpectedHiddenSubject { param: hidden.name.clone(), expected: "actor" })
        }
    }
}

fn hidden_family_subject(hidden: &HiddenParamArtifact) -> BuilderResult<&str> {
    match &hidden.subject {
        HiddenParamSubjectArtifact::RouteFamily { family_id } => Ok(family_id.as_str()),
        HiddenParamSubjectArtifact::Actor { .. }
        | HiddenParamSubjectArtifact::ObservedActor { .. }
        | HiddenParamSubjectArtifact::SpawnActor { .. }
        | HiddenParamSubjectArtifact::TemplateSelector { .. }
        | HiddenParamSubjectArtifact::ObservedOutputField { .. }
        | HiddenParamSubjectArtifact::StateExpansion { .. } => {
            Err(BuilderError::UnexpectedHiddenSubject { param: hidden.name.clone(), expected: "route family" })
        }
    }
}

fn hidden_template_actor(
    hidden: &HiddenParamArtifact,
    entry: &EntryArtifact,
    template_selectors: &BTreeMap<String, String>,
) -> BuilderResult<String> {
    match &hidden.subject {
        HiddenParamSubjectArtifact::Actor { actor } => Ok(actor.clone()),
        HiddenParamSubjectArtifact::ObservedActor { actor, .. } => Ok(actor.clone()),
        HiddenParamSubjectArtifact::SpawnActor { actor, .. } => Ok(actor.clone()),
        HiddenParamSubjectArtifact::TemplateSelector { selector: selector_name } => {
            let selector = entry
                .template_selectors
                .iter()
                .find(|candidate| candidate.name == *selector_name)
                .ok_or_else(|| BuilderError::MissingTemplateSelectorChoice { selector: selector_name.clone() })?;
            let selected_actor = match (template_selectors.get(selector_name), selector.fixed_actor.as_ref()) {
                (Some(selected_actor), Some(fixed_actor)) if selected_actor != fixed_actor => {
                    return Err(BuilderError::InvalidTemplateSelectorChoice {
                        selector: selector.name.clone(),
                        actor: selected_actor.clone(),
                    });
                }
                (Some(selected_actor), _) => selected_actor,
                (None, Some(fixed_actor)) => fixed_actor,
                (None, None) => {
                    return Err(BuilderError::MissingTemplateSelectorChoice { selector: selector_name.clone() });
                }
            };
            if selector.variants.iter().all(|variant| variant != selected_actor) {
                return Err(BuilderError::InvalidTemplateSelectorChoice {
                    selector: selector.name.clone(),
                    actor: selected_actor.clone(),
                });
            }
            Ok(selected_actor.clone())
        }
        HiddenParamSubjectArtifact::RouteFamily { .. }
        | HiddenParamSubjectArtifact::StateExpansion { .. }
        | HiddenParamSubjectArtifact::ObservedOutputField { .. } => {
            Err(BuilderError::UnexpectedHiddenSubject { param: hidden.name.clone(), expected: "actor or template selector" })
        }
    }
}

fn encode_route_proof_steps(steps: &[argent_artifact::RouteTemplateProofStepArtifact]) -> BuilderResult<Vec<u8>> {
    let mut proof = Vec::with_capacity(steps.len() * 32);
    for step in steps {
        proof.extend_from_slice(&decode_hex(&step.hash_hex)?);
    }
    Ok(proof)
}

fn state_artifact<'a>(artifact: &'a Artifact, state: &str) -> BuilderResult<&'a ArgentStateArtifact> {
    artifact
        .argent
        .states
        .iter()
        .find(|candidate| candidate.name == state)
        .ok_or_else(|| BuilderError::UnknownState { app: artifact.app.clone(), state: state.to_string() })
}

fn same_lowered_state_layout(left: &ArgentStateArtifact, right: &ArgentStateArtifact) -> bool {
    left.fields.len() == right.fields.len()
        && left.fields.iter().zip(&right.fields).all(|(left, right)| left.name == right.name && left.ty == right.ty)
}

fn state_expansion_memory_for_field<'a>(artifact: &'a Artifact, state: &str, field: &str) -> Option<&'a str> {
    artifact
        .argent
        .state_expansions
        .iter()
        .find(|expansion| expansion.state == state)
        .and_then(|expansion| expansion.digests.iter().find(|digest| digest.field == field))
        .map(|digest| digest.state.as_str())
}

/// Normalize an app declaration name to its canonical snake_case runtime bundle alias.
pub fn artifact_app_alias(app: &str) -> String {
    to_snake(app)
}

fn to_snake(input: &str) -> String {
    let mut out = String::new();
    let chars = input.chars().collect::<Vec<_>>();
    for (idx, ch) in chars.iter().enumerate() {
        let prev = idx.checked_sub(1).and_then(|prev| chars.get(prev)).copied();
        let next = chars.get(idx + 1).copied();
        if ch.is_ascii_uppercase() {
            let insert_sep = idx > 0
                && !out.ends_with('_')
                && prev.is_some_and(|prev| {
                    prev.is_ascii_lowercase() || prev.is_ascii_digit() || next.is_some_and(|next| next.is_ascii_lowercase())
                });
            if insert_sep {
                out.push('_');
            }
            out.push(ch.to_ascii_lowercase());
        } else if ch.is_ascii_alphanumeric() {
            out.push(*ch);
        } else if !out.ends_with('_') && !out.is_empty() {
            out.push('_');
        }
    }
    while out.ends_with('_') {
        out.pop();
    }
    out
}

fn blake3_32(data: &[u8]) -> Vec<u8> {
    blake3::hash(data).as_bytes().to_vec()
}

pub fn execute_input_with_covenants(tx: &Transaction, entries: Vec<UtxoEntry>, input_idx: usize) -> Result<(), TxScriptError> {
    if tx.inputs.len() != entries.len() {
        return Err(TxScriptError::InvalidState(format!(
            "transaction has {} inputs but {} UTXO entries were provided",
            tx.inputs.len(),
            entries.len()
        )));
    }
    if input_idx >= tx.inputs.len() {
        return Err(TxScriptError::InvalidInputIndex(i32::try_from(input_idx).unwrap_or(i32::MAX), tx.inputs.len()));
    }
    let reused_values = SigHashReusedValuesUnsync::new();
    let sig_cache = Cache::new(100);
    let populated = PopulatedTransaction::new(tx, entries);
    let cov_ctx = CovenantsContext::from_tx(&populated).map_err(TxScriptError::from)?;
    measure_input_script_units_with_covenants(&populated, input_idx, &sig_cache, &reused_values, &cov_ctx).map(|_| ())
}

/// Execute every covenant input, commit its measured compute budget, and check
/// the finalized transaction against the consensus non-contextual mass limits.
pub fn execute_transaction_with_covenants(tx: &mut Transaction, entries: Vec<UtxoEntry>) -> BuilderResult<()> {
    if tx.version != TX_VERSION_TOCCATA {
        return Err(BuilderError::UnsupportedTransactionVersion { expected: TX_VERSION_TOCCATA, found: tx.version });
    }
    if tx.inputs.len() != entries.len() {
        return Err(BuilderError::InputEntryCountMismatch { input_count: tx.inputs.len(), entry_count: entries.len() });
    }

    let used_script_units = {
        let reused_values = SigHashReusedValuesUnsync::new();
        let sig_cache = Cache::new(100);
        let populated = PopulatedTransaction::new(tx, entries);
        let cov_ctx = CovenantsContext::from_tx(&populated).map_err(TxScriptError::from)?;
        let mut used_script_units = Vec::with_capacity(tx.inputs.len());
        for input_index in 0..tx.inputs.len() {
            let script_units =
                measure_input_script_units_with_covenants(&populated, input_index, &sig_cache, &reused_values, &cov_ctx)
                    .map_err(|source| BuilderError::InputScript { input_index, source })?;
            used_script_units.push(script_units);
        }
        used_script_units
    };

    for (input_idx, script_units) in used_script_units.into_iter().enumerate() {
        let compute_budget = ComputeBudget::checked_covering_script_units(script_units)
            .ok_or(BuilderError::ComputeBudgetOverflow { input_index: input_idx, script_units: script_units.0 })?;
        tx.inputs[input_idx].compute_commit = compute_budget.into();
    }

    let mass_calculator = MassCalculator::new_with_consensus_params(&MAINNET_PARAMS);
    let masses = mass_calculator.calc_non_contextual_masses(tx);
    let limits = MAINNET_PARAMS.block_mass_limits;
    if masses.compute_mass > limits.compute {
        return Err(BuilderError::ComputeMassLimitExceeded { compute_mass: masses.compute_mass, limit: limits.compute });
    }
    if masses.transient_mass > limits.transient {
        return Err(BuilderError::TransientMassLimitExceeded { transient_mass: masses.transient_mass, limit: limits.transient });
    }
    Ok(())
}

fn measure_input_script_units_with_covenants(
    populated: &PopulatedTransaction<'_>,
    input_idx: usize,
    sig_cache: &Cache<SigCacheKey, bool>,
    reused_values: &SigHashReusedValuesUnsync,
    cov_ctx: &CovenantsContext,
) -> Result<ScriptUnits, TxScriptError> {
    let input = populated
        .tx
        .inputs
        .get(input_idx)
        .ok_or_else(|| TxScriptError::InvalidInputIndex(i32::try_from(input_idx).unwrap_or(i32::MAX), populated.tx.inputs.len()))?
        .clone();
    let utxo = populated
        .utxo(input_idx)
        .ok_or_else(|| TxScriptError::InvalidState(format!("missing UTXO entry for transaction input {input_idx}")))?;

    let mut vm = TxScriptEngine::from_transaction_input_with_script_units_limit(
        populated,
        &input,
        input_idx,
        utxo,
        EngineCtx::new(sig_cache).with_reused(reused_values).with_covenants_ctx(cov_ctx),
        covenant_engine_flags(),
        ScriptUnits(u64::MAX),
    );
    vm.execute()?;
    Ok(vm.used_script_units())
}

/// Engine flags for covenant-aware script execution.
///
/// Since rusty-kaspa v2.1.0 the engine always runs with covenants (post-Toccata
/// script-unit metering and limits); the former `covenants_enabled` switch is gone.
pub fn covenant_engine_flags() -> EngineFlags {
    EngineFlags::default()
}

#[cfg(test)]
mod tests {
    use argent_artifact::{
        CompiledContractArtifact, FieldArtifact, RuntimeStateArtifact, SIL_ABI_SCHEMA_VERSION, SilAbiArtifact, StateSpanArtifact,
        StructArtifact, TypeArtifact,
    };
    use kaspa_consensus_core::tx::{ScriptPublicKey, TransactionId};
    use kaspa_txscript::opcodes::codes::OpFalse;

    use super::*;

    /// Pins the values that the pre-v2.1.0 code selected via
    /// `MAINNET_PARAMS.block_mass_limits().after()` and
    /// `EngineFlags { covenants_enabled: true, ..Default::default() }`,
    /// so the rusty-kaspa v2.1.0 migration is behavior-preserving.
    #[test]
    fn post_toccata_limits_and_flags_match_pre_v2_1_selection() {
        let limits = MAINNET_PARAMS.block_mass_limits;
        assert_eq!(limits.compute, 500_000);
        assert_eq!(limits.storage, 500_000);
        assert_eq!(limits.transient, 1_000_000);

        let sigop_units: ScriptUnits = kaspa_consensus_core::mass::Gram(1000).into();
        assert_eq!(covenant_engine_flags().sigop_script_units, sigop_units);
    }

    #[test]
    fn state_macro_builds_artifact_value_map() {
        let covenant_id = Hash::from_bytes([0x44; 32]);
        let nested = state! {
            hunger: 7,
        };

        let value = state! {
            count: 2,
            ready: true,
            tag: [0xaa_u8; 2],
            controller: covenant_id,
            label: "counter",
            nested: nested.clone(),
        };

        assert_eq!(value.get("count"), Some(&ArtifactValue::Int(2)));
        assert_eq!(value.get("ready"), Some(&ArtifactValue::Bool(true)));
        assert_eq!(value.get("tag"), Some(&ArtifactValue::Bytes(vec![0xaa; 2])));
        assert_eq!(value.get("controller"), Some(&ArtifactValue::Bytes(vec![0x44; 32])));
        assert_eq!(value.get("label"), Some(&ArtifactValue::Text("counter".to_string())));
        assert_eq!(value.get("nested"), Some(&ArtifactValue::Object(nested)));
    }

    #[test]
    fn expansion_commitment_matches_kcc1_virtual_element_vector() {
        let abi = SilAbiArtifact {
            schema_version: SIL_ABI_SCHEMA_VERSION,
            compiler_version: "test".to_string(),
            structs: BTreeMap::from([(
                "VirtualElement".to_string(),
                StructArtifact {
                    fields: vec![
                        FieldArtifact { name: "counter".to_string(), ty: TypeArtifact::Int },
                        FieldArtifact { name: "enabled".to_string(), ty: TypeArtifact::Bool },
                    ],
                },
            )]),
            contracts: BTreeMap::from([(
                "Test".to_string(),
                SilContractArtifact {
                    source_path: "sil/Test.sil".to_string(),
                    runtime_state: RuntimeStateArtifact { source: "State".to_string(), fields: Vec::new() },
                    entries: BTreeMap::new(),
                    cov_decl_to_abi: BTreeMap::new(),
                    delegate_entry_abi: None,
                    compiled: CompiledContractArtifact {
                        bytecode: Vec::new(),
                        template_hash: [0; 32],
                        state_span: StateSpanArtifact { offset: 0, len: 0 },
                    },
                },
            )]),
        };
        let values =
            BTreeMap::from([("counter".to_string(), ArtifactValue::Int(-5)), ("enabled".to_string(), ArtifactValue::Bool(true))]);
        let payload = encode_struct_payload(&abi, abi.contract("Test").expect("contract exists"), "VirtualElement", &values)
            .expect("virtual element encodes");

        assert_eq!(payload, [0x05, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x80, 0x01]);
        assert_eq!(
            blake3_32(&payload),
            [
                0x15, 0xe0, 0x06, 0xc7, 0xc5, 0x06, 0xfb, 0x20, 0xb6, 0xde, 0x95, 0x73, 0xe3, 0x1b, 0xdc, 0x47, 0x59, 0x1e, 0x93,
                0x7c, 0x38, 0xf9, 0xfc, 0xf3, 0x1c, 0xdf, 0xab, 0xe5, 0x5d, 0x12, 0x2b, 0xda,
            ]
        );
    }

    #[test]
    fn args_macro_builds_artifact_value_list() {
        assert_eq!(
            args![3, true, [0xaa_u8; 2], actor("Alpha")],
            vec![
                ArgValue::Value(ArtifactValue::Int(3)),
                ArgValue::Value(ArtifactValue::Bool(true)),
                ArgValue::Value(ArtifactValue::Bytes(vec![0xaa; 2])),
                ArgValue::Actor("Alpha".to_string()),
            ]
        );
    }

    #[test]
    fn args_macro_converts_state_vectors_and_slices_and_preserves_bytes() {
        let first = state! { amount: 90 };
        let second = state! { amount: 10 };
        let states = vec![first.clone(), second.clone()];
        let bytes = vec![0u8, 1];
        let expected = vec![
            ArgValue::Value(ArtifactValue::Array(vec![ArtifactValue::Object(first), ArtifactValue::Object(second)])),
            ArgValue::Value(ArtifactValue::Bytes(bytes.clone())),
        ];
        assert_eq!(args![states.as_slice(), bytes.as_slice()], expected);
        assert_eq!(args![states, bytes], expected);
    }

    #[test]
    fn args_macro_converts_empty_state_vectors_and_slices() {
        let states: Vec<BTreeMap<String, ArtifactValue>> = Vec::new();
        let expected = vec![ArgValue::Value(ArtifactValue::Array(Vec::new()))];
        assert_eq!(args![states.as_slice()], expected);
        assert_eq!(args![states], expected);
    }

    #[test]
    fn transaction_execution_reports_the_failing_input_index() {
        let outpoint = TransactionOutpoint::new(TransactionId::from_bytes([0x33; 32]), 0);
        let input = TransactionInput::new_with_compute_budget(outpoint, Vec::new(), 0, 0);
        let mut transaction = Transaction::new(TX_VERSION_TOCCATA, vec![input], Vec::new(), 0, Default::default(), 0, Vec::new());
        let utxo = UtxoEntry::new(1_000, ScriptPublicKey::new(0, vec![OpFalse].into()), 0, false, None);

        let error = execute_transaction_with_covenants(&mut transaction, vec![utxo]).expect_err("false script fails");
        assert!(matches!(error, BuilderError::InputScript { input_index: 0, .. }));
    }

    #[test]
    fn populate_genesis_covenants_reports_multiple_groups() {
        let funding_outpoint = TransactionOutpoint::new(Hash::from_bytes([0x91; 32]), 0);
        let mut tx = TxBuilder::transaction(
            vec![TxBuilder::transaction_input(funding_outpoint, Vec::new())],
            vec![
                TransactionOutput::new(1_000, Default::default()),
                TransactionOutput::new(2_000, Default::default()),
                TransactionOutput::new(3_000, Default::default()),
                TransactionOutput::new(4_000, Default::default()),
            ],
        );

        let genesis = TxBuilder::populate_genesis_covenants(
            &mut tx,
            &[GenesisCovenantGroup::new(0, vec![0, 2]), GenesisCovenantGroup::new(0, vec![1, 3])],
        )
        .expect("genesis covenant population succeeds");

        assert_eq!(genesis.groups.len(), 2);
        assert_eq!(genesis.groups[0].outputs.len(), 2);
        assert_eq!(genesis.groups[1].outputs.len(), 2);
        assert_ne!(genesis.groups[0].covenant_id, genesis.groups[1].covenant_id);

        let output_0 = genesis.output(0).expect("output 0 handle exists");
        let output_2 = genesis.output(2).expect("output 2 handle exists");
        assert_eq!(output_0.covenant_id, genesis.groups[0].covenant_id);
        assert_eq!(output_2.covenant_id, genesis.groups[0].covenant_id);
        assert_eq!(output_0.outpoint, TransactionOutpoint::new(tx.id(), 0));
        assert_eq!(output_2.outpoint, TransactionOutpoint::new(tx.id(), 2));
        assert_eq!(output_0.utxo.amount, tx.outputs[0].value);
        assert_eq!(output_0.utxo.script_public_key, tx.outputs[0].script_public_key);
        assert_eq!(output_0.utxo.covenant_id, Some(output_0.covenant_id));
        let direct_output_0 = CovenantOutput::from_tx(&tx, 0).expect("covenant output derives directly from transaction");
        assert_eq!(direct_output_0.covenant_id, output_0.covenant_id);
        assert_eq!(direct_output_0.outpoint, output_0.outpoint);
        assert_eq!(direct_output_0.utxo, output_0.utxo);

        let output_1 = genesis.output(1).expect("output 1 handle exists");
        let output_3 = genesis.output(3).expect("output 3 handle exists");
        assert_eq!(output_1.covenant_id, genesis.groups[1].covenant_id);
        assert_eq!(output_3.covenant_id, genesis.groups[1].covenant_id);
        assert_eq!(tx.outputs[1].covenant.expect("output 1 covenant").covenant_id, output_1.covenant_id);
        assert!(matches!(genesis.output(99), Err(BuilderError::UnknownGenesisOutput(99))));
        assert!(matches!(CovenantOutput::from_tx(&tx, 99), Err(BuilderError::UnknownTransactionOutput(99))));

        let unbound_tx = TxBuilder::transaction(Vec::new(), vec![TransactionOutput::new(1_000, Default::default())]);
        assert!(matches!(CovenantOutput::from_tx(&unbound_tx, 0), Err(BuilderError::MissingOutputCovenant(0))));
    }

    #[test]
    fn route_family_proof_resolves_non_recursive_family_leaf_by_family_id() {
        use argent_artifact::{
            ARTIFACT_SCHEMA_VERSION, ArgentArtifact, GeneratorArtifact, InterfaceSetArtifact, RouteTemplateProofArtifact,
            RouteTemplateProofLeafArtifact, RouteTemplateProofStepArtifact, SIL_ABI_SCHEMA_VERSION, SilAbiArtifact,
            TemplatePlanArtifact,
        };

        let sibling_hash = [0x42_u8; 32];
        let sibling_hex = sibling_hash.iter().map(|byte| format!("{byte:02x}")).collect::<String>();
        let mut artifact = Artifact {
            schema_version: ARTIFACT_SCHEMA_VERSION,
            app: "ProofApp".to_string(),
            id: String::new(),
            root: String::new(),
            modules: Vec::new(),
            dependencies: Vec::new(),
            generator: GeneratorArtifact { name: "argent".to_string(), version: "0.1.0".to_string() },
            argent: ArgentArtifact {
                states: Vec::new(),
                state_expansions: Vec::new(),
                actor_enums: Vec::new(),
                interfaces: InterfaceSetArtifact::default(),
                templates: Vec::new(),
                template_plan: TemplatePlanArtifact {
                    route_proofs: vec![RouteTemplateProofArtifact {
                        id: "route_proof/outer/routes".to_string(),
                        state: "Outer".to_string(),
                        field: "routes".to_string(),
                        table_id: "route_table/outer/routes".to_string(),
                        root_hex: "00".repeat(32),
                        leaves: vec![RouteTemplateProofLeafArtifact {
                            index: 0,
                            leaf: RouteTemplateLeafArtifact::RouteFamily {
                                family_id: "family/inner".to_string(),
                                proof_id: "route_proof/inner/routes".to_string(),
                            },
                            hash_hex: "11".repeat(32),
                            proof: vec![RouteTemplateProofStepArtifact {
                                side: argent_artifact::RouteTemplateProofSideArtifact::Right,
                                hash_hex: sibling_hex,
                            }],
                        }],
                    }],
                    ..TemplatePlanArtifact::default()
                },
                actors: Vec::new(),
            },
            sil_abi: SilAbiArtifact {
                schema_version: SIL_ABI_SCHEMA_VERSION,
                compiler_version: "0.1.2".to_string(),
                structs: BTreeMap::new(),
                contracts: BTreeMap::new(),
            },
        };
        artifact.id = artifact.computed_id_hex().expect("artifact id");
        let builder = TxBuilder {
            bundle: ArtifactBundle {
                primary_alias: "proof_app".to_string(),
                apps: BTreeMap::from([("proof_app".to_string(), &artifact)]),
            },
        };

        let bytes = builder
            .route_template_proof_bytes_for_family(&artifact, "route_proof/outer/routes", "family/inner")
            .expect("route family leaf resolves by family_id without requiring recursive proof_id");
        assert_eq!(bytes, sibling_hash.to_vec());

        let missing = builder
            .route_template_proof_bytes_for_family(&artifact, "route_proof/outer/routes", "family/missing")
            .expect_err("unknown family leaf fails");
        assert!(matches!(missing, BuilderError::MissingRouteProofLeaf { .. }));
    }

    #[test]
    fn execute_input_with_covenants_returns_errors_instead_of_panicking() {
        let tx = TxBuilder::transaction(
            vec![TxBuilder::transaction_input(TransactionOutpoint::new(TransactionId::from_bytes([0x11; 32]), 0), vec![])],
            vec![],
        );
        assert_eq!(tx.version, TX_VERSION_TOCCATA);

        let mismatch =
            execute_input_with_covenants(&tx, vec![], 0).expect_err("short UTXO slice must return an error instead of panicking");
        assert!(matches!(mismatch, TxScriptError::InvalidState(_)));

        let utxo = UtxoEntry::new(1_000, ScriptPublicKey::default(), 0, false, None);
        let oob = execute_input_with_covenants(&tx, vec![utxo], 1)
            .expect_err("out-of-bounds input index must return an error instead of panicking");
        assert!(matches!(oob, TxScriptError::InvalidInputIndex(1, 1)));
    }

    #[test]
    fn bundle_app_lookup_accepts_canonical_and_exact_name_but_rejects_colliding_spelling() {
        use argent_artifact::{
            ARTIFACT_SCHEMA_VERSION, ArgentArtifact, GeneratorArtifact, InterfaceSetArtifact, SIL_ABI_SCHEMA_VERSION, SilAbiArtifact,
            TemplatePlanArtifact,
        };
        let make_artifact = |app: &str| {
            let mut artifact = Artifact {
                schema_version: ARTIFACT_SCHEMA_VERSION,
                app: app.to_string(),
                id: String::new(),
                root: String::new(),
                modules: Vec::new(),
                dependencies: Vec::new(),
                generator: GeneratorArtifact { name: "argent".to_string(), version: "0.1.0".to_string() },
                argent: ArgentArtifact {
                    states: Vec::new(),
                    state_expansions: Vec::new(),
                    actor_enums: Vec::new(),
                    interfaces: InterfaceSetArtifact::default(),
                    templates: Vec::new(),
                    template_plan: TemplatePlanArtifact::default(),
                    actors: Vec::new(),
                },
                sil_abi: SilAbiArtifact {
                    schema_version: SIL_ABI_SCHEMA_VERSION,
                    compiler_version: "0.1.2".to_string(),
                    structs: BTreeMap::new(),
                    contracts: BTreeMap::new(),
                },
            };
            artifact.id = artifact.computed_id_hex().expect("artifact id");
            artifact
        };

        let foo_bar = make_artifact("FooBar");
        let foo_under_bar = make_artifact("Foo_Bar");
        let bundle = ArtifactBundle::new(&foo_bar).expect("bundle accepts FooBar");
        assert_eq!(bundle.app("foo_bar").expect("canonical snake alias resolves").app, "FooBar");
        assert_eq!(bundle.app("FooBar").expect("exact declared app name resolves").app, "FooBar");
        assert!(matches!(bundle.app("Foo_Bar"), Err(BuilderError::UnknownAppAlias(name)) if name == "Foo_Bar"));
        assert!(matches!(bundle.with_artifact(&foo_under_bar), Err(BuilderError::DuplicateAppAlias(alias)) if alias == "foo_bar"));
    }

    #[test]
    fn lower_arg_values_validates_raw_int_against_fixed_actor_selector() {
        use argent_artifact::{
            ARTIFACT_SCHEMA_VERSION, ArgentArtifact, DispatchTag, EmitArtifact, EntryAbiRefArtifact, EntryArtifact, EntryKindArtifact,
            EntryRoutePlanArtifact, GeneratorArtifact, InterfaceSetArtifact, ParamArtifact, SIL_ABI_SCHEMA_VERSION, SilAbiArtifact,
            SilEntryArtifact, TemplatePlanArtifact, TemplateSelectorArtifact, TypeArtifact,
        };
        let mut artifact = Artifact {
            schema_version: ARTIFACT_SCHEMA_VERSION,
            app: "SelectorApp".to_string(),
            id: String::new(),
            root: String::new(),
            modules: Vec::new(),
            dependencies: Vec::new(),
            generator: GeneratorArtifact { name: "argent".to_string(), version: "0.1.0".to_string() },
            argent: ArgentArtifact {
                states: Vec::new(),
                state_expansions: Vec::new(),
                actor_enums: Vec::new(),
                interfaces: InterfaceSetArtifact::default(),
                templates: Vec::new(),
                template_plan: TemplatePlanArtifact::default(),
                actors: Vec::new(),
            },
            sil_abi: SilAbiArtifact {
                schema_version: SIL_ABI_SCHEMA_VERSION,
                compiler_version: "0.1.2".to_string(),
                structs: BTreeMap::new(),
                contracts: BTreeMap::new(),
            },
        };
        artifact.id = artifact.computed_id_hex().expect("artifact id");
        let builder = TxBuilder::new(&artifact).expect("builder accepts minimal artifact");

        let sil_entry = SilEntryArtifact {
            dispatch_tag: DispatchTag::from([0; 4]),
            params: vec![ParamArtifact { name: "choice".to_string(), ty: TypeArtifact::Int }],
        };
        let artifact_entry = EntryArtifact {
            name: "go".to_string(),
            kind: EntryKindArtifact::Leader,
            abi: EntryAbiRefArtifact { contract: "A".to_string(), entry: "go".to_string() },
            route_plan: EntryRoutePlanArtifact::default(),
            consumes: vec![],
            observes: vec![],
            spawns: vec![],
            witnesses: vec![],
            emits: EmitArtifact::None,
            routes: vec![],
            template_selectors: vec![TemplateSelectorArtifact {
                name: "choice".to_string(),
                actor_enum: "Next".to_string(),
                state: "S".to_string(),
                variants: vec!["A".to_string(), "B".to_string()],
                fixed_actor: Some("B".to_string()),
            }],
            hidden_params: vec![],
        };

        let wrong_fixed = builder
            .lower_arg_values("A", "go", &sil_entry, &artifact_entry, vec![ArgValue::Value(ArtifactValue::Int(0))])
            .expect_err("raw int selecting non-fixed variant must fail");
        assert!(
            matches!(wrong_fixed, BuilderError::InvalidTemplateSelectorChoice { selector, actor } if selector == "choice" && actor == "A")
        );

        let out_of_range = builder
            .lower_arg_values("A", "go", &sil_entry, &artifact_entry, vec![ArgValue::Value(ArtifactValue::Int(9))])
            .expect_err("out-of-range raw int must fail");
        assert!(matches!(out_of_range, BuilderError::InvalidTemplateSelectorChoice { .. }));

        let (_, selectors) = builder
            .lower_arg_values("A", "go", &sil_entry, &artifact_entry, vec![ArgValue::Value(ArtifactValue::Int(1))])
            .expect("matching raw int succeeds");
        assert_eq!(selectors.get("choice").map(String::as_str), Some("B"));
    }
}
