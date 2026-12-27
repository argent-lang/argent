use argent_validator::ast::Emits;
use argent_validator::check::interactions::{Artifact, Cardinality, Covenant, Handle, Observe, Spawn, SpawnMetadata, Target};

use crate::artifact::{
    ActorTargetArtifact, CardinalityArtifact, ConsumeArtifact, CovenantIdSourceArtifact, EmitArtifact, EmitOutputArtifact,
    EntryArtifact, ObserveArtifact, ObservedActorArtifact, SpawnArtifact, SpawnOutputArtifact,
};

pub(super) struct Emitted<'a>(pub(super) &'a EntryArtifact);

fn handle(name: &str, cardinality: CardinalityArtifact) -> Handle<'_> {
    let cardinality = match cardinality {
        CardinalityArtifact::One => Cardinality::One,
        CardinalityArtifact::Range { minimum, maximum } => Cardinality::Range { minimum, maximum },
    };
    Handle { name: name.as_bytes(), cardinality }
}

fn target(actor: &ActorTargetArtifact) -> Target<'_> {
    match actor {
        ActorTargetArtifact::StaticActor { app, actor } => Target::Static { app: app.as_bytes(), actor: actor.as_bytes() },
        ActorTargetArtifact::DynamicActor { state } => Target::Dynamic { state: state.as_bytes() },
    }
}

impl Artifact for Emitted<'_> {
    type Name = String;
    type Consume = ConsumeArtifact;
    type Emit = EmitOutputArtifact;
    type Observe = ObserveArtifact;
    type Observed = ObservedActorArtifact;
    type Spawn = SpawnArtifact;
    type Spawned = SpawnOutputArtifact;

    fn consumes(&self) -> &[ConsumeArtifact] {
        &self.0.consumes
    }

    fn consume<'a>(&self, node: &'a ConsumeArtifact) -> (Handle<'a>, &'a [u8]) {
        (handle(&node.name, node.cardinality), node.actor.as_bytes())
    }

    fn emits(&self) -> Emits<'_, EmitOutputArtifact> {
        match &self.0.emits {
            EmitArtifact::None => Emits::None,
            EmitArtifact::DynamicScript { name } => Emits::Dynamic(name.as_bytes()),
            EmitArtifact::Outputs { outputs } => Emits::Outputs(outputs),
        }
    }

    fn emit<'a>(&self, node: &'a EmitOutputArtifact) -> (Handle<'a>, &'a [String]) {
        (handle(&node.name, node.cardinality), &node.actors)
    }

    fn observes(&self) -> &[ObserveArtifact] {
        &self.0.observes
    }

    fn observe<'a>(&self, node: &'a ObserveArtifact) -> Observe<'a, ObservedActorArtifact> {
        Observe { name: node.name.as_bytes(), inputs: &node.inputs, outputs: &node.outputs }
    }

    fn observed_covenant<'a>(&self, node: &'a ObserveArtifact) -> (&'a [u8], Covenant<'a>) {
        let source = match &node.covenant_id_source {
            CovenantIdSourceArtifact::StateField { field } => Covenant::StateField(field.as_bytes()),
            CovenantIdSourceArtifact::EntryArgument { index } => Covenant::Argument(*index),
        };
        (node.covenant_expr.as_bytes(), source)
    }

    fn observed<'a>(&self, node: &'a ObservedActorArtifact) -> (Handle<'a>, Target<'a>) {
        (handle(&node.name, node.cardinality), target(&node.target))
    }

    fn spawns(&self) -> &[SpawnArtifact] {
        &self.0.spawns
    }

    fn spawn<'a>(&self, node: &'a SpawnArtifact) -> Spawn<'a, SpawnOutputArtifact> {
        Spawn { name: node.name.as_bytes(), covenant: node.covenant.as_bytes(), outputs: &node.outputs }
    }

    fn spawned<'a>(&self, node: &'a SpawnOutputArtifact) -> SpawnMetadata<'a> {
        SpawnMetadata {
            handle: handle(&node.name, node.cardinality),
            actor: node.actor.as_bytes(),
            state: node.state.as_bytes(),
            target: node.target.as_ref().map(target),
        }
    }
}
