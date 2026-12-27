//! Positions and cardinalities of ordinary entries (Rules 3 and 6).
//! The caller resolves declared ranges. Only exact groups have a fixed size.

pub enum Inputs {
    /// No consumes clause, and nobody delegates to the actor.
    Batchable { has_delegate: bool, permits_zero: bool },
    /// Someone delegates to this actor, but this entry consumes no peers.
    Alone,
    /// A consumes clause, including a range that may be empty.
    Coordinated { size: Option<i64> },
}

/// Facts from top-level equalities on the active covenant. None means unknown.
/// A slot is the position in the covenant group, not a transaction input index.
#[derive(Default)]
pub struct Guards {
    pub slot: Option<i64>,
    pub count: Option<i64>,
}

pub fn enforces(source: &Inputs, guards: &Guards) -> bool {
    let first = matches!(guards.slot, Some(0));
    match source {
        Inputs::Batchable { has_delegate, permits_zero } => !(*has_delegate && *permits_zero) || first,
        Inputs::Alone => matches!(guards.count, Some(1)),
        Inputs::Coordinated { size: None } => first,
        Inputs::Coordinated { size: Some(n) } => first && matches!(guards.count, Some(k) if k == *n),
    }
}
