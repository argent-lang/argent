//! Which proof may authenticate a constructed successor? IDs are positions
//! in one selected app, or binding identities within one resolved entry.
//! Equal state types alone never establish equal script identities.

#[derive(Clone, Copy)]
pub enum Binding {
    Local(usize),
    Field(usize),
}

pub enum Destination {
    Actor(usize),
    Selector(usize),
    Observed { group: usize, binding: Option<Binding> },
    Spawned,
}

pub struct Input {
    /// Authenticated by the entry prologue, as opposed to identity inferred
    /// only from membership in a singleton covenant.
    pub authenticated: bool,
    pub minimum: i64,
    /// None for a singleton. A consumed range follows its leader in slot 0.
    pub range_start: Option<usize>,
    pub observed_group: Option<usize>,
    pub proof_position: Option<usize>,
}

pub enum Evidence {
    Current,
    Witness(usize),
    Reuse { actor: usize, input_actor: usize, input: Input },
    Selector(usize),
    ObservedWitness,
    ObservedInput { binding: Binding, input: Input },
    SpawnWitness,
}

fn same(x: Binding, y: Binding) -> bool {
    match (x, y) {
        (Binding::Local(i), Binding::Local(j)) | (Binding::Field(i), Binding::Field(j)) => i == j,
        _ => false,
    }
}

fn available(input: &Input) -> bool {
    if !input.authenticated || input.minimum <= 0 {
        return false;
    }
    match (input.range_start, input.proof_position) {
        (None, None) => true,
        (Some(start), Some(position)) => match input.observed_group {
            Some(_) => position == start,
            None => position > 0 && position - 1 == start,
        },
        _ => false,
    }
}

fn actor(owner: usize, id: usize, proof: &Evidence) -> bool {
    if owner == id {
        return matches!(proof, Evidence::Current);
    }
    match proof {
        Evidence::Witness(other) => id == *other,
        Evidence::Reuse { actor, input_actor, input } => id == *actor && id == *input_actor && available(input),
        _ => false,
    }
}

fn observed(group: usize, binding: Option<Binding>, proof: &Evidence) -> bool {
    match proof {
        Evidence::ObservedWitness => true,
        Evidence::ObservedInput { binding: other, input } => {
            let Some(name) = binding else { return false };
            let Some(index) = input.observed_group else { return false };
            group == index && same(name, *other) && available(input)
        }
        _ => false,
    }
}

pub fn check(owner: usize, destination: &Destination, proof: &Evidence) -> bool {
    match destination {
        Destination::Actor(id) => actor(owner, *id, proof),
        Destination::Selector(id) => matches!(proof, Evidence::Selector(other) if id == other),
        Destination::Observed { group, binding } => observed(*group, *binding, proof),
        Destination::Spawned => matches!(proof, Evidence::SpawnWitness),
    }
}

#[cfg(test)]
mod tests;
