//! The cardinality part of Rule 4. Every ordinary entry must constrain
//! the number of continuations authorized by this input.

/// Current-covenant outputs only. Spawned outputs belong to genesis groups.
pub enum Emits {
    Exact(i64),
}

/// A top-level Sil requirement on OpAuthOutputCount. The operand matters,
/// since another input can independently authorize its own outputs.
pub enum Guard {
    Equal { active: bool, literal: i64 },
}

pub fn enforces(source: &Emits, guard: &Guard) -> bool {
    match (source, guard) {
        (Emits::Exact(n), Guard::Equal { active, literal }) => *active && *literal == *n,
    }
}
