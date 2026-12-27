//! The cardinality part of Rule 4. Every ordinary entry must constrain
//! the number of continuations authorized by this input.

/// Current-covenant outputs only. Spawned outputs belong to genesis groups.
pub enum Emits {
    Exact(i64),
    Range { fixed: i64, minimum: i64, maximum: i64 },
}

/// A top-level Sil requirement on OpAuthOutputCount. The operand matters,
/// since another input can independently authorize its own outputs.
pub enum Guard {
    Equal {
        active: bool,
        literal: i64,
    },
    /// Both inequalities use the same fresh local, initialized to the
    /// authorized count minus the number of singleton output handles.
    Bounded {
        active: bool,
        subtract: i64,
        lower: i64,
        upper: i64,
    },
}

pub fn enforces(source: &Emits, guard: &Guard) -> bool {
    match (source, guard) {
        (Emits::Exact(n), Guard::Equal { active, literal }) => *active && *literal == *n,
        (Emits::Range { fixed, minimum, maximum }, Guard::Bounded { active, subtract, lower, upper }) => {
            *active && *minimum >= 0 && *subtract == *fixed && *lower == *minimum && *upper == *maximum
        }
        _ => false,
    }
}

/// The OpAuthOutputIdx binding for one handle, projected in source order.
pub struct Slot {
    pub active: bool,
    pub ordinal: usize,
}

/// Every singleton handle must select its own position in the active
/// input's authorization list. The declaration does not supply ordinals.
pub fn ordered(expected: usize, slots: &[Slot]) -> bool {
    if slots.len() != expected {
        return false;
    }
    let mut i = 0;
    while i < slots.len() {
        let slot = &slots[i];
        if !slot.active || slot.ordinal != i {
            return false;
        }
        i += 1;
    }
    true
}
