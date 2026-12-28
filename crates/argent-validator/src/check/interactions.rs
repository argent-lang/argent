//! Relate the ordered interaction metadata of one artifact entry to its
//! declarations and source bindings. Each covenant side is a separate list.

use alloc::vec::Vec;

use crate::ast::Emits;

const SELF: &[u8] = b"self";
const DOT: &[u8] = b".";
const NAMESPACE: &[u8] = &[b':'; 2];

#[derive(Clone, Copy)]
pub enum Cardinality {
    One,
    Range { minimum: i64, maximum: i64 },
}

pub struct Handle<'a> {
    pub name: &'a [u8],
    pub cardinality: Cardinality,
}

pub enum Domain<'a, A> {
    Actor(A),
    Enumeration(&'a [A]),
}

/// The portable form of a resolved actor. `linked` records its provenance
/// from an imported app member, which needs an explicit target on a spawn.
pub struct FixedActor<'a> {
    pub app: &'a [u8],
    pub actor: &'a [u8],
    pub state: &'a [u8],
    pub linked: bool,
}

#[derive(Clone, Copy)]
pub enum Value<'a> {
    Field(&'a [u8]),
    Argument { name: &'a [u8], index: usize },
}

pub struct ActorValue<'a> {
    pub source: Value<'a>,
    pub state: &'a [u8],
}

/// Identity within the source entry's resolver scope.
#[derive(Clone, Copy)]
pub enum Binding {
    Local(usize),
    Field(usize),
}

pub enum ForeignActor<'a> {
    Static(FixedActor<'a>),
    Local { binding: Binding, open_state: Option<&'a [u8]>, value: Option<ActorValue<'a>> },
}

#[derive(Clone, Copy)]
pub enum Side {
    Input,
    Output,
}

pub struct Observe<'a, O> {
    pub name: &'a [u8],
    pub inputs: &'a [O],
    pub outputs: &'a [O],
}

pub struct Spawn<'a, O> {
    pub name: &'a [u8],
    pub covenant: &'a [u8],
    pub outputs: &'a [O],
}

/// One source entry. Constants, names and binding identities come from the
/// resolver. The reader exposes enum members in source order and keeps an
/// open binding's declaration separate from use sites.
pub trait Source {
    type Actor: Copy;
    type Consume;
    type Emit;
    type Observe;
    type Observed;
    type Spawn;
    type Spawned;

    fn consumes(&self) -> &[Self::Consume];
    fn consume<'a>(&'a self, node: &'a Self::Consume) -> Option<(Handle<'a>, &'a [u8])>;
    fn emits(&self) -> Emits<'_, Self::Emit>;
    fn emit<'a>(&'a self, node: &'a Self::Emit) -> Option<(Handle<'a>, usize)>;
    fn emit_domain(&self, output: usize, member: usize) -> Option<Domain<'_, Self::Actor>>;
    fn actor_name(&self, actor: Self::Actor) -> Option<&[u8]>;

    fn observes(&self) -> &[Self::Observe];
    fn observe<'a>(&self, node: &'a Self::Observe) -> Observe<'a, Self::Observed>;
    fn observed_covenant(&self, node: &Self::Observe, group: usize) -> Option<(Vec<u8>, Value<'_>)>;
    fn observed<'a>(
        &'a self,
        node: &'a Self::Observed,
        group: usize,
        side: Side,
        index: usize,
    ) -> Option<(Handle<'a>, ForeignActor<'a>)>;

    fn spawns(&self) -> &[Self::Spawn];
    fn spawn<'a>(&self, node: &'a Self::Spawn) -> Spawn<'a, Self::Spawned>;
    fn spawned<'a>(&'a self, node: &'a Self::Spawned, group: usize, index: usize) -> Option<(Handle<'a>, ForeignActor<'a>)>;
}

#[derive(Clone, Copy)]
pub enum Target<'a> {
    Static { app: &'a [u8], actor: &'a [u8] },
    Dynamic { state: &'a [u8] },
}

pub enum Covenant<'a> {
    StateField(&'a [u8]),
    Argument(usize),
}

pub struct SpawnMetadata<'a> {
    pub handle: Handle<'a>,
    pub actor: &'a [u8],
    pub state: &'a [u8],
    pub target: Option<Target<'a>>,
}

/// Raw metadata of the corresponding artifact entry.
pub trait Artifact {
    type Name: AsRef<[u8]>;
    type Consume;
    type Emit;
    type Observe;
    type Observed;
    type Spawn;
    type Spawned;

    fn consumes(&self) -> &[Self::Consume];
    fn consume<'a>(&self, node: &'a Self::Consume) -> (Handle<'a>, &'a [u8]);
    fn emits(&self) -> Emits<'_, Self::Emit>;
    fn emit<'a>(&self, node: &'a Self::Emit) -> (Handle<'a>, &'a [Self::Name]);

    fn observes(&self) -> &[Self::Observe];
    fn observe<'a>(&self, node: &'a Self::Observe) -> Observe<'a, Self::Observed>;
    fn observed_covenant<'a>(&self, node: &'a Self::Observe) -> (&'a [u8], Covenant<'a>);
    fn observed<'a>(&self, node: &'a Self::Observed) -> (Handle<'a>, Target<'a>);

    fn spawns(&self) -> &[Self::Spawn];
    fn spawn<'a>(&self, node: &'a Self::Spawn) -> Spawn<'a, Self::Spawned>;
    fn spawned<'a>(&self, node: &'a Self::Spawned) -> SpawnMetadata<'a>;
}

#[derive(Debug, PartialEq, Eq)]
pub enum Issue {
    Consumes,
    Emits,
    ObserveCount,
    Observe(usize),
    SpawnCount,
    Spawn(usize),
}

/// Check all interaction metadata after the caller matches the entry identities.
pub fn check<S: Source, A: Artifact>(source: &S, artifact: &A) -> Result<(), Issue> {
    if !check_consumes(source, artifact) {
        return Err(Issue::Consumes);
    }
    if !check_emits(source, artifact) {
        return Err(Issue::Emits);
    }
    let observes = source.observes();
    let reported = artifact.observes();
    if observes.len() != reported.len() {
        return Err(Issue::ObserveCount);
    }
    if let Some(i) = observe_mismatch(source, artifact, observes, reported) {
        return Err(Issue::Observe(i));
    }
    let spawns = source.spawns();
    let reported = artifact.spawns();
    if spawns.len() != reported.len() {
        return Err(Issue::SpawnCount);
    }
    if let Some(i) = spawn_mismatch(source, artifact, spawns, reported) {
        return Err(Issue::Spawn(i));
    }
    Ok(())
}

fn observe_mismatch<S: Source, A: Artifact>(source: &S, artifact: &A, nodes: &[S::Observe], reported: &[A::Observe]) -> Option<usize> {
    let mut i = 0;
    while i < nodes.len() && check_observe(source, &nodes[i], artifact, &reported[i], i) {
        i += 1;
    }
    if i < nodes.len() { Some(i) } else { None }
}

fn spawn_mismatch<S: Source, A: Artifact>(source: &S, artifact: &A, nodes: &[S::Spawn], reported: &[A::Spawn]) -> Option<usize> {
    let mut i = 0;
    while i < nodes.len() && check_spawn(source, &nodes[i], artifact, &reported[i], i) {
        i += 1;
    }
    if i < nodes.len() { Some(i) } else { None }
}

fn same_handle(source: Handle<'_>, artifact: Handle<'_>) -> bool {
    source.name == artifact.name
        && match (source.cardinality, artifact.cardinality) {
            (Cardinality::One, Cardinality::One) => true,
            (Cardinality::Range { minimum, maximum }, Cardinality::Range { minimum: first, maximum: last }) => {
                minimum == first && maximum == last
            }
            _ => false,
        }
}

fn check_consumes<S: Source, A: Artifact>(source: &S, artifact: &A) -> bool {
    let inputs = source.consumes();
    let reported = artifact.consumes();
    if inputs.len() != reported.len() {
        return false;
    }
    let mut i = 0;
    while i < inputs.len() && check_consume(source, &inputs[i], artifact, &reported[i]) {
        i += 1;
    }
    i == inputs.len()
}

fn check_consume<S: Source, A: Artifact>(source: &S, input: &S::Consume, artifact: &A, reported: &A::Consume) -> bool {
    let Some((handle, actor)) = source.consume(input) else { return false };
    let (reported_handle, reported_actor) = artifact.consume(reported);
    same_handle(handle, reported_handle) && actor == reported_actor
}

fn check_emits<S: Source, A: Artifact>(source: &S, artifact: &A) -> bool {
    match (source.emits(), artifact.emits()) {
        (Emits::None, Emits::None) => true,
        (Emits::Dynamic(name), Emits::Dynamic(reported)) => name == reported,
        (Emits::Outputs(outputs), Emits::Outputs(reported)) => check_emitted_outputs(source, outputs, artifact, reported),
        _ => false,
    }
}

fn check_emitted_outputs<S: Source, A: Artifact>(source: &S, outputs: &[S::Emit], artifact: &A, reported: &[A::Emit]) -> bool {
    if outputs.len() != reported.len() {
        return false;
    }
    let mut i = 0;
    while i < outputs.len() && check_emit(source, &outputs[i], artifact, &reported[i], i) {
        i += 1;
    }
    i == outputs.len()
}

fn check_emit<S: Source, A: Artifact>(source: &S, output: &S::Emit, artifact: &A, reported: &A::Emit, i: usize) -> bool {
    let Some((handle, count)) = source.emit(output) else { return false };
    let (reported_handle, names) = artifact.emit(reported);
    same_handle(handle, reported_handle) && emit_domain(source, i, count, names)
}

fn emit_domain<S: Source>(source: &S, output: usize, count: usize, names: &[impl AsRef<[u8]>]) -> bool {
    let mut offset = 0;
    let mut i = 0;
    while i < count {
        match next_domain(source, output, i, names, offset) {
            Some(next) => {
                offset = next;
                i += 1;
            }
            None => break,
        }
    }
    i == count && offset == names.len()
}

fn next_domain<S: Source>(source: &S, output: usize, member: usize, names: &[impl AsRef<[u8]>], offset: usize) -> Option<usize> {
    match source.emit_domain(output, member) {
        Some(Domain::Actor(actor)) if actor_at(source, actor, names, offset) => Some(offset + 1),
        Some(Domain::Enumeration(actors)) => enum_domain(source, actors, names, offset),
        _ => None,
    }
}

fn enum_domain<S: Source>(source: &S, actors: &[S::Actor], names: &[impl AsRef<[u8]>], offset: usize) -> Option<usize> {
    let mut j = 0;
    while j < actors.len() && actor_at(source, actors[j], names, offset + j) {
        j += 1;
    }
    if j == actors.len() { Some(offset + j) } else { None }
}

fn actor_at<S: Source>(source: &S, actor: S::Actor, names: &[impl AsRef<[u8]>], offset: usize) -> bool {
    let Some(name) = source.actor_name(actor) else { return false };
    offset < names.len() && name == names[offset].as_ref()
}

fn check_observe<S: Source, A: Artifact>(source: &S, node: &S::Observe, artifact: &A, reported: &A::Observe, group: usize) -> bool {
    let expected = source.observe(node);
    let actual = artifact.observe(reported);
    let Some((expression, value)) = source.observed_covenant(node, group) else { return false };
    let (reported_expr, covenant) = artifact.observed_covenant(reported);
    expected.name == actual.name
        && &*expression == reported_expr
        && covenant_matches(value, covenant)
        && check_observed_side(source, artifact, expected.inputs, expected.inputs, actual.inputs, group, Side::Input)
        && check_observed_side(source, artifact, expected.inputs, expected.outputs, actual.outputs, group, Side::Output)
}

fn covenant_matches(value: Value<'_>, covenant: Covenant<'_>) -> bool {
    match (value, covenant) {
        (Value::Field(name), Covenant::StateField(field)) => name == field,
        (Value::Argument { index, .. }, Covenant::Argument(position)) => index == position,
        _ => false,
    }
}

fn check_observed_side<S: Source, A: Artifact>(
    source: &S,
    artifact: &A,
    inputs: &[S::Observed],
    nodes: &[S::Observed],
    reported: &[A::Observed],
    group: usize,
    side: Side,
) -> bool {
    if nodes.len() != reported.len() {
        return false;
    }
    let mut i = 0;
    while i < nodes.len() && check_observed(source, artifact, inputs, group, side, i, (&nodes[i], &reported[i])) {
        i += 1;
    }
    i == nodes.len()
}

fn check_observed<S: Source, A: Artifact>(
    source: &S,
    artifact: &A,
    inputs: &[S::Observed],
    group: usize,
    side: Side,
    i: usize,
    nodes: (&S::Observed, &A::Observed),
) -> bool {
    let (node, reported) = nodes;
    let Some((handle, actor)) = source.observed(node, group, side, i) else { return false };
    let (reported_handle, target) = artifact.observed(reported);
    same_handle(handle, reported_handle) && observe_target(source, actor, inputs, group, side, target)
}

fn observe_target<S: Source>(
    source: &S,
    actor: ForeignActor<'_>,
    inputs: &[S::Observed],
    group: usize,
    side: Side,
    target: Target<'_>,
) -> bool {
    match actor {
        ForeignActor::Static(actor) => static_target(&actor, target),
        ForeignActor::Local { binding, open_state, value } => {
            let Target::Dynamic { state } = target else { return false };
            if let Some(explicit) = open_state {
                return explicit == state;
            }
            if matches!(side, Side::Output)
                && let Some(input_state) = open_input_state(source, group, inputs, binding)
            {
                return input_state == state;
            }
            matches!(value, Some(value) if value.state == state)
        }
    }
}

fn open_input_state<'a, S: Source>(source: &'a S, group: usize, inputs: &'a [S::Observed], binding: Binding) -> Option<&'a [u8]> {
    let mut i = 0;
    while i < inputs.len() {
        if let Some((_, ForeignActor::Local { binding: candidate, open_state: Some(state), .. })) =
            source.observed(&inputs[i], group, Side::Input, i)
            && same_binding(binding, candidate)
        {
            return Some(state);
        }
        i += 1;
    }
    None
}

fn same_binding(left: Binding, right: Binding) -> bool {
    match (left, right) {
        (Binding::Local(left), Binding::Local(right)) | (Binding::Field(left), Binding::Field(right)) => left == right,
        _ => false,
    }
}

fn check_spawn<S: Source, A: Artifact>(source: &S, node: &S::Spawn, artifact: &A, reported: &A::Spawn, group: usize) -> bool {
    let expected = source.spawn(node);
    let actual = artifact.spawn(reported);
    if expected.name != actual.name || expected.covenant != actual.covenant || expected.outputs.len() != actual.outputs.len() {
        return false;
    }
    let mut i = 0;
    while i < expected.outputs.len() && check_spawned(source, &expected.outputs[i], artifact, &actual.outputs[i], group, i) {
        i += 1;
    }
    i == expected.outputs.len()
}

fn check_spawned<S: Source, A: Artifact>(
    source: &S,
    node: &S::Spawned,
    artifact: &A,
    reported: &A::Spawned,
    group: usize,
    index: usize,
) -> bool {
    let Some((handle, actor)) = source.spawned(node, group, index) else { return false };
    let reported = artifact.spawned(reported);
    spawn_target(actor, &reported) && same_handle(handle, reported.handle)
}

fn spawn_target(actor: ForeignActor<'_>, reported: &SpawnMetadata<'_>) -> bool {
    match actor {
        ForeignActor::Static(actor) => spawn_static(&actor, reported.actor, reported.state, reported.target),
        ForeignActor::Local { open_state: None, value: Some(value), .. } => {
            value.state == reported.state && reported.target.is_none() && spawn_value(value.source, reported.actor)
        }
        ForeignActor::Local { .. } => false,
    }
}

fn spawn_static(actor: &FixedActor<'_>, name: &[u8], state: &[u8], target: Option<Target<'_>>) -> bool {
    if actor.state != state {
        return false;
    }
    if actor.linked {
        let Some(target) = target else { return false };
        static_target(actor, target) && qualified(actor.app, NAMESPACE, actor.actor, name)
    } else {
        target.is_none() && actor.actor == name
    }
}

fn spawn_value(value: Value<'_>, actor: &[u8]) -> bool {
    match value {
        Value::Field(field) => qualified(SELF, DOT, field, actor),
        Value::Argument { name, .. } => name == actor,
    }
}

fn static_target(source: &FixedActor<'_>, target: Target<'_>) -> bool {
    matches!(target, Target::Static { app, actor } if source.app == app && source.actor == actor)
}

fn qualified(prefix: &[u8], delimiter: &[u8], name: &[u8], reported: &[u8]) -> bool {
    let mut bytes = prefix.to_vec();
    bytes.extend_from_slice(delimiter);
    bytes.extend_from_slice(name);
    &*bytes == reported
}
