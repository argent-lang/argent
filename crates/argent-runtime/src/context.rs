use std::{collections::BTreeMap, error::Error, fmt};

use argent_artifact::dispatch::DispatchStatement;
use kaspa_consensus_core::{
    Hash,
    subnets::SubnetworkId,
    tx::{CovenantBinding, MutableTransaction, ScriptPublicKey, Transaction, TransactionOutpoint, UtxoEntry},
};

use crate::{ArgValue, ArtifactValue};

/// An actor in the primary app or in a named attached app.
///
/// String conversions accept either `Actor` or `app::Actor`. The builder
/// validates the path against its artifact bundle when it resolves the
/// transaction context.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ActorPath {
    pub app: Option<String>,
    pub actor: String,
}

impl ActorPath {
    /// Refer to an actor in the primary app.
    pub fn primary(actor: impl Into<String>) -> Self {
        Self { app: None, actor: actor.into() }
    }

    /// Refer to an actor with an explicit app qualifier.
    pub fn qualified(app: impl Into<String>, actor: impl Into<String>) -> Self {
        Self { app: Some(app.into()), actor: actor.into() }
    }
}

impl From<&str> for ActorPath {
    fn from(path: &str) -> Self {
        match path.split_once("::") {
            Some((app, actor)) => Self::qualified(app, actor),
            None => Self::primary(path),
        }
    }
}

impl From<String> for ActorPath {
    fn from(path: String) -> Self {
        Self::from(path.as_str())
    }
}

impl fmt::Display for ActorPath {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        if let Some(app) = &self.app { write!(formatter, "{app}::{}", self.actor) } else { formatter.write_str(&self.actor) }
    }
}

pub(crate) type CallbackError = Box<dyn Error + Send + Sync + 'static>;
type EntryArgsCallback<'a> = dyn Fn(&MutableTransaction<Transaction>, usize) -> Result<Vec<ArgValue>, CallbackError> + 'a;
type EntryStatementCallback<'a> = dyn Fn(&MutableTransaction<Transaction>, usize) -> Result<DispatchStatement, CallbackError> + 'a;

/// User arguments for an Argent entry call.
pub enum EntryArgs<'a> {
    /// Arguments that are known before the transaction is assembled.
    Static(Vec<ArgValue>),
    /// Arguments, such as signatures, derived from the unsigned transaction.
    WithTransaction(Box<EntryArgsCallback<'a>>),
}

impl fmt::Debug for EntryArgs<'_> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Static(args) => formatter.debug_tuple("Static").field(args).finish(),
            Self::WithTransaction(_) => formatter.write_str("WithTransaction(<callback>)"),
        }
    }
}

pub(crate) enum EntryStatement<'a> {
    Static(DispatchStatement),
    WithTransaction(Box<EntryStatementCallback<'a>>),
    Duplicate,
}

impl fmt::Debug for EntryStatement<'_> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Static(statement) => formatter.debug_tuple("Static").field(statement).finish(),
            Self::WithTransaction(_) => formatter.write_str("WithTransaction(<callback>)"),
            Self::Duplicate => formatter.write_str("Duplicate"),
        }
    }
}

/// An Argent entry name, its user-visible arguments, and an optional dispatch statement.
#[derive(Debug)]
pub struct EntryCall<'a> {
    pub(crate) name: String,
    pub(crate) args: EntryArgs<'a>,
    dispatch: Option<EntryStatement<'a>>,
}

impl<'a> EntryCall<'a> {
    /// Call an entry without user arguments.
    pub fn new(name: impl Into<String>) -> Self {
        Self { name: name.into(), args: EntryArgs::Static(Vec::new()), dispatch: None }
    }

    /// Supply arguments that do not depend on the transaction.
    pub fn args(mut self, args: Vec<ArgValue>) -> Self {
        self.args = EntryArgs::Static(args);
        self
    }

    /// Supply the proposed statement independently of the entry's authored arguments.
    pub fn statement(self, statement: DispatchStatement) -> Self {
        self.with_statement(EntryStatement::Static(statement))
    }

    /// Build the dispatch statement from the unsigned transaction and this input's index.
    pub fn statement_with(self, build: impl Fn(&MutableTransaction<Transaction>, usize) -> DispatchStatement + 'a) -> Self {
        self.with_statement(EntryStatement::WithTransaction(Box::new(move |tx, input_index| Ok(build(tx, input_index)))))
    }

    /// Fallibly build the dispatch statement from the unsigned transaction and this input's index.
    pub fn try_statement_with<E>(
        self,
        build: impl Fn(&MutableTransaction<Transaction>, usize) -> Result<DispatchStatement, E> + 'a,
    ) -> Self
    where
        E: Error + Send + Sync + 'static,
    {
        self.with_statement(EntryStatement::WithTransaction(Box::new(move |tx, input_index| {
            build(tx, input_index).map_err(|error| Box::new(error) as CallbackError)
        })))
    }

    fn with_statement(mut self, statement: EntryStatement<'a>) -> Self {
        self.dispatch = Some(if self.dispatch.is_some() { EntryStatement::Duplicate } else { statement });
        self
    }

    pub(crate) fn dispatch(&self) -> Option<&EntryStatement<'a>> {
        self.dispatch.as_ref()
    }

    /// Build arguments from the unsigned transaction and this input's index.
    pub fn args_with(mut self, build: impl Fn(&MutableTransaction<Transaction>, usize) -> Vec<ArgValue> + 'a) -> Self {
        self.args = EntryArgs::WithTransaction(Box::new(move |tx, input_index| Ok(build(tx, input_index))));
        self
    }

    /// Fallibly build arguments from the unsigned transaction and this input's index.
    pub fn try_args_with<E>(mut self, build: impl Fn(&MutableTransaction<Transaction>, usize) -> Result<Vec<ArgValue>, E> + 'a) -> Self
    where
        E: Error + Send + Sync + 'static,
    {
        self.args = EntryArgs::WithTransaction(Box::new(move |tx, input_index| {
            build(tx, input_index).map_err(|error| Box::new(error) as CallbackError)
        }));
        self
    }
}

impl<'a> From<&str> for EntryCall<'a> {
    fn from(name: &str) -> Self {
        Self::new(name)
    }
}

impl<'a> From<String> for EntryCall<'a> {
    fn from(name: String) -> Self {
        Self::new(name)
    }
}

type InputSigScriptCallback<'a> = dyn Fn(&MutableTransaction<Transaction>, usize) -> Result<Vec<u8>, CallbackError> + 'a;

/// Signature script supplied for an ordinary non-actor input.
pub enum InputSigScript<'a> {
    /// A complete signature script known before transaction assembly.
    Static(Vec<u8>),
    /// A signature script derived from the unsigned transaction.
    WithTransaction(Box<InputSigScriptCallback<'a>>),
}

impl<'a> InputSigScript<'a> {
    /// Build a signature script from the unsigned transaction and input index.
    pub fn with_transaction(build: impl Fn(&MutableTransaction<Transaction>, usize) -> Vec<u8> + 'a) -> Self {
        Self::WithTransaction(Box::new(move |tx, input_index| Ok(build(tx, input_index))))
    }

    /// Fallibly build a signature script from the unsigned transaction and input index.
    pub fn try_with_transaction<E>(build: impl Fn(&MutableTransaction<Transaction>, usize) -> Result<Vec<u8>, E> + 'a) -> Self
    where
        E: Error + Send + Sync + 'static,
    {
        Self::WithTransaction(Box::new(move |tx, input_index| {
            build(tx, input_index).map_err(|error| Box::new(error) as CallbackError)
        }))
    }
}

impl fmt::Debug for InputSigScript<'_> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Static(script) => formatter.debug_tuple("Static").field(script).finish(),
            Self::WithTransaction(_) => formatter.write_str("WithTransaction(<callback>)"),
        }
    }
}

impl<'a> From<Vec<u8>> for InputSigScript<'a> {
    fn from(script: Vec<u8>) -> Self {
        Self::Static(script)
    }
}

/// One typed actor entry call in a transaction context.
#[derive(Debug)]
pub struct ActorInput<'a> {
    pub actor: ActorPath,
    pub state: BTreeMap<String, ArtifactValue>,
    pub entry: EntryCall<'a>,
    pub outpoint: TransactionOutpoint,
    pub utxo: UtxoEntry,
    pub sequence: u64,
}

/// One ordinary non-actor input in a transaction context.
#[derive(Debug)]
pub struct OrdinaryInput<'a> {
    pub outpoint: TransactionOutpoint,
    pub utxo: UtxoEntry,
    pub signature_script: InputSigScript<'a>,
    pub sequence: u64,
}

/// An ordered input in a transaction context.
#[derive(Debug)]
pub enum ContextInput<'a> {
    Actor(ActorInput<'a>),
    UnboundActor(ActorInput<'a>),
    Ordinary(OrdinaryInput<'a>),
}

/// Context available while deferred actor output states are resolved.
#[derive(Debug, Default)]
#[non_exhaustive]
pub struct StateContext {
    genesis_covenant_ids: BTreeMap<u16, BTreeMap<String, Hash>>,
}

impl StateContext {
    /// Return the covenant ID assigned to one named genesis subgroup.
    pub fn genesis_covenant_id(&self, authorizing_input: u16, subgroup: &str) -> Option<Hash> {
        self.genesis_covenant_ids.get(&authorizing_input)?.get(subgroup).copied()
    }

    pub(crate) fn insert_genesis_covenant_id(&mut self, authorizing_input: u16, subgroup: String, covenant_id: Hash) {
        self.genesis_covenant_ids.entry(authorizing_input).or_default().insert(subgroup, covenant_id);
    }
}

type OutputStateCallback<'a> = dyn Fn(&StateContext) -> Result<BTreeMap<String, ArtifactValue>, CallbackError> + 'a;

/// Static actor state or state derived while the transaction is being built.
pub enum OutputState<'a> {
    /// State known when the transaction context is assembled.
    Static(BTreeMap<String, ArtifactValue>),
    /// State built later from the transaction state-resolution context.
    WithContext(Box<OutputStateCallback<'a>>),
}

impl OutputState<'_> {
    pub(crate) fn resolve(&self, context: &StateContext) -> Result<BTreeMap<String, ArtifactValue>, CallbackError> {
        match self {
            Self::Static(state) => Ok(state.clone()),
            Self::WithContext(build) => build(context),
        }
    }

    pub(crate) fn is_deferred(&self) -> bool {
        matches!(self, Self::WithContext(_))
    }
}

impl fmt::Debug for OutputState<'_> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Static(state) => formatter.debug_tuple("Static").field(state).finish(),
            Self::WithContext(_) => formatter.write_str("WithContext(<callback>)"),
        }
    }
}

impl<'a> From<BTreeMap<String, ArtifactValue>> for OutputState<'a> {
    fn from(state: BTreeMap<String, ArtifactValue>) -> Self {
        Self::Static(state)
    }
}

/// Build actor output state from transaction state-resolution context.
pub fn state_with<'a>(build: impl Fn(&StateContext) -> BTreeMap<String, ArtifactValue> + 'a) -> OutputState<'a> {
    OutputState::WithContext(Box::new(move |context| Ok(build(context))))
}

/// Fallibly build actor output state from transaction state-resolution context.
pub fn try_state_with<'a, E>(build: impl Fn(&StateContext) -> Result<BTreeMap<String, ArtifactValue>, E> + 'a) -> OutputState<'a>
where
    E: Error + Send + Sync + 'static,
{
    OutputState::WithContext(Box::new(move |context| build(context).map_err(|error| Box::new(error) as CallbackError)))
}

/// The actor or script that controls one transaction output.
#[derive(Debug)]
pub enum OutputOwner<'a> {
    /// An actor whose P2SH script is derived from its artifact and state.
    Actor { actor: ActorPath, state: OutputState<'a> },
    /// A concrete script supplied directly by the caller.
    Spk(ScriptPublicKey),
}

/// How one transaction output participates in a covenant.
#[derive(Clone, Debug)]
pub enum OutputCovenant {
    /// The output has no covenant binding.
    Unbound,
    /// The output carries an existing covenant binding.
    Existing(CovenantBinding),
    /// The builder assigns a new covenant ID shared by this named subgroup.
    Genesis { authorizing_input: u16, subgroup: String },
}

/// One ordered output in a transaction context.
#[derive(Debug)]
pub struct ContextOutput<'a> {
    pub owner: OutputOwner<'a>,
    pub covenant: OutputCovenant,
    pub value: u64,
}

/// Artifact-independent description of one complete transaction.
///
/// Inputs and outputs appear in transaction order. The context records only
/// concrete transaction metadata; a [`crate::TxBuilder`] later resolves actor
/// paths and fills compiler-generated scripts from its artifact bundle.
/// Callers provide only user-visible entry arguments and signature callbacks;
/// the builder derives compiler-generated witness material from the context
/// and artifact bundle.
///
/// Transaction-wide metadata defaults to lock time zero, the native lane with
/// zero gas, and an empty payload. Each input sequence is explicit.
#[derive(Debug, Default)]
pub struct TxContext<'a> {
    pub inputs: Vec<ContextInput<'a>>,
    pub outputs: Vec<ContextOutput<'a>>,
    pub lock_time: u64,
    pub subnetwork_id: SubnetworkId,
    pub gas: u64,
    pub payload: Vec<u8>,
}

impl<'a> TxContext<'a> {
    pub fn new() -> Self {
        Self::default()
    }

    /// Set the transaction lock time.
    pub fn lock_time(mut self, lock_time: u64) -> Self {
        self.lock_time = lock_time;
        self
    }

    /// Set the transaction lane and its gas value together.
    pub fn lane(mut self, id: SubnetworkId, gas: u64) -> Self {
        self.subnetwork_id = id;
        self.gas = gas;
        self
    }

    /// Set the transaction payload.
    pub fn payload(mut self, payload: impl Into<Vec<u8>>) -> Self {
        self.payload = payload.into();
        self
    }

    /// Append an actor covenant input.
    pub fn actor_input(
        mut self,
        actor: impl Into<ActorPath>,
        state: BTreeMap<String, ArtifactValue>,
        entry: impl Into<EntryCall<'a>>,
        outpoint: TransactionOutpoint,
        utxo: UtxoEntry,
        sequence: u64,
    ) -> Self {
        self.inputs.push(ContextInput::Actor(ActorInput {
            actor: actor.into(),
            state,
            entry: entry.into(),
            outpoint,
            utxo,
            sequence,
        }));
        self
    }

    /// Append a typed actor entry call for a P2SH input with no covenant ID.
    ///
    /// The entry must work without a current covenant. The builder still
    /// resolves its witnesses and runs its script.
    pub fn unbound_actor_input(
        mut self,
        actor: impl Into<ActorPath>,
        state: BTreeMap<String, ArtifactValue>,
        entry: impl Into<EntryCall<'a>>,
        outpoint: TransactionOutpoint,
        utxo: UtxoEntry,
        sequence: u64,
    ) -> Self {
        self.inputs.push(ContextInput::UnboundActor(ActorInput {
            actor: actor.into(),
            state,
            entry: entry.into(),
            outpoint,
            utxo,
            sequence,
        }));
        self
    }

    /// Append an ordinary non-actor input.
    pub fn input(
        mut self,
        outpoint: TransactionOutpoint,
        utxo: UtxoEntry,
        signature_script: impl Into<InputSigScript<'a>>,
        sequence: u64,
    ) -> Self {
        self.inputs.push(ContextInput::Ordinary(OrdinaryInput {
            outpoint,
            utxo,
            signature_script: signature_script.into(),
            sequence,
        }));
        self
    }

    /// Append an actor covenant output.
    ///
    /// For an actor authorizing input, typed continuations require an output from
    /// that input's app. A `dyn script` entry can authorize an actor from any
    /// app in the bundle.
    pub fn actor_output(
        mut self,
        actor: impl Into<ActorPath>,
        state: impl Into<OutputState<'a>>,
        covenant: CovenantBinding,
        value: u64,
    ) -> Self {
        self.outputs.push(ContextOutput {
            owner: OutputOwner::Actor { actor: actor.into(), state: state.into() },
            covenant: OutputCovenant::Existing(covenant),
            value,
        });
        self
    }

    /// Append a typed actor P2SH output without a covenant binding.
    ///
    /// The builder derives its locking script from the actor and state. This
    /// output is not a continuation or a genesis output.
    pub fn unbound_actor_output(mut self, actor: impl Into<ActorPath>, state: impl Into<OutputState<'a>>, value: u64) -> Self {
        self.outputs.push(ContextOutput {
            owner: OutputOwner::Actor { actor: actor.into(), state: state.into() },
            covenant: OutputCovenant::Unbound,
            value,
        });
        self
    }

    /// Append a statically defined actor output to a new covenant group.
    ///
    /// Repeating the same genesis path and authorizing input places multiple
    /// outputs in one ordered group. Use `launch::<name>` for an independent
    /// launch or `spawn::<clause>` for an entry's declared spawn.
    pub fn actor_genesis_output(
        mut self,
        authorizing_input: u16,
        subgroup: impl Into<String>,
        actor: impl Into<ActorPath>,
        state: BTreeMap<String, ArtifactValue>,
        value: u64,
    ) -> Self {
        self.outputs.push(ContextOutput {
            owner: OutputOwner::Actor { actor: actor.into(), state: OutputState::Static(state) },
            covenant: OutputCovenant::Genesis { authorizing_input, subgroup: subgroup.into() },
            value,
        });
        self
    }

    /// Append a concrete script output with an optional existing covenant binding.
    ///
    /// For a `dyn script` continuation, pass the destination's complete versioned
    /// script public key and the spending input's index and covenant ID in `covenant`.
    pub fn output(mut self, script_public_key: ScriptPublicKey, covenant: Option<CovenantBinding>, value: u64) -> Self {
        self.outputs.push(ContextOutput {
            owner: OutputOwner::Spk(script_public_key),
            covenant: covenant.map_or(OutputCovenant::Unbound, OutputCovenant::Existing),
            value,
        });
        self
    }

    /// Append a concrete-script output to a new covenant group.
    ///
    /// Spawn groups require actor metadata, so `spawn::<clause>` paths must use
    /// [`Self::actor_genesis_output`].
    pub fn genesis_output(
        mut self,
        authorizing_input: u16,
        subgroup: impl Into<String>,
        script_public_key: ScriptPublicKey,
        value: u64,
    ) -> Self {
        self.outputs.push(ContextOutput {
            owner: OutputOwner::Spk(script_public_key),
            covenant: OutputCovenant::Genesis { authorizing_input, subgroup: subgroup.into() },
            value,
        });
        self
    }
}

#[cfg(test)]
mod tests {
    use kaspa_consensus_core::{Hash, tx::TransactionId};

    use super::*;

    fn outpoint(byte: u8) -> TransactionOutpoint {
        TransactionOutpoint::new(TransactionId::from_bytes([byte; 32]), 0)
    }

    fn utxo(covenant_id: Option<Hash>) -> UtxoEntry {
        UtxoEntry::new(1_000, ScriptPublicKey::default(), 0, false, covenant_id)
    }

    #[test]
    fn actor_path_accepts_primary_and_qualified_actors() {
        assert_eq!(ActorPath::from("Counter"), ActorPath::primary("Counter"));
        assert_eq!(ActorPath::from("asset::Reserve"), ActorPath::qualified("asset", "Reserve"));
        assert_eq!(ActorPath::qualified("asset", "Reserve").to_string(), "asset::Reserve");
    }

    #[test]
    fn context_preserves_input_and_output_call_order() {
        let covenant_id = Hash::from_bytes([0x42; 32]);
        let binding = CovenantBinding::new(0, covenant_id);
        let context = TxContext::new()
            .actor_input(
                "Counter",
                BTreeMap::from([("count".to_string(), ArtifactValue::Int(2))]),
                EntryCall::new("bump").args(vec![ArgValue::Value(ArtifactValue::Int(3))]),
                outpoint(1),
                utxo(Some(covenant_id)),
                3,
            )
            .input(outpoint(2), utxo(None), vec![0xaa], 4)
            .actor_output("Counter", BTreeMap::from([("count".to_string(), ArtifactValue::Int(5))]), binding, 900)
            .actor_genesis_output(1, "launch::reserve", "Reserve", BTreeMap::new(), 50)
            .output(ScriptPublicKey::default(), None, 100)
            .genesis_output(1, "launch::script", ScriptPublicKey::default(), 25)
            .lock_time(5)
            .lane(SubnetworkId::from_namespace([1, 2, 3, 4]), 6)
            .payload([0xaa, 0xbb]);

        assert!(
            matches!(&context.inputs[0], ContextInput::Actor(input) if input.actor == ActorPath::primary("Counter") && input.sequence == 3)
        );
        assert!(
            matches!(&context.inputs[1], ContextInput::Ordinary(input) if input.sequence == 4 && matches!(input.signature_script, InputSigScript::Static(ref script) if script == &[0xaa]))
        );
        assert!(
            matches!(&context.outputs[0], ContextOutput { owner: OutputOwner::Actor { actor, .. }, covenant: OutputCovenant::Existing(found), .. } if actor == &ActorPath::primary("Counter") && *found == binding)
        );
        assert!(
            matches!(&context.outputs[1], ContextOutput { owner: OutputOwner::Actor { actor, .. }, covenant: OutputCovenant::Genesis { authorizing_input: 1, subgroup }, .. } if actor == &ActorPath::primary("Reserve") && subgroup == "launch::reserve")
        );
        assert!(matches!(
            &context.outputs[2],
            ContextOutput { owner: OutputOwner::Spk(_), covenant: OutputCovenant::Unbound, value: 100 }
        ));
        assert!(
            matches!(&context.outputs[3], ContextOutput { owner: OutputOwner::Spk(_), covenant: OutputCovenant::Genesis { authorizing_input: 1, subgroup }, value: 25 } if subgroup == "launch::script")
        );
        assert_eq!(context.lock_time, 5);
        assert_eq!(context.subnetwork_id, SubnetworkId::from_namespace([1, 2, 3, 4]));
        assert_eq!(context.gas, 6);
        assert_eq!(context.payload, [0xaa, 0xbb]);
    }

    #[test]
    fn entry_call_and_input_script_accept_transaction_callbacks() {
        let entry = EntryCall::new("spend").args_with(|_, input_index| vec![ArgValue::Value(ArtifactValue::Int(input_index as i64))]);
        let script = InputSigScript::with_transaction(|_, input_index| vec![input_index as u8]);

        assert!(matches!(entry.args, EntryArgs::WithTransaction(_)));
        assert!(matches!(script, InputSigScript::WithTransaction(_)));
    }
}
