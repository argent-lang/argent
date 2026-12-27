//! Ordinary consumers select peers after the leader in the active covenant.

use crate::outputs::{Emits, Guard, Slot, enforces, ordered_at};

/// The adapter ties each lookup to a single stable covenant binding. The
/// binding must have been read from the active input, not another input.
pub fn ordered(expected: usize, active_covenant: bool, slots: &[Slot]) -> bool {
    active_covenant && ordered_at(expected, slots, true)
}

/// With one range among H consumed handles, there are H-1 fixed peers and
/// one leader. Subtract H from the group's input count, then apply the same
/// inclusive interval check used for authorized outputs.
pub fn ranged(active_covenant: bool, handles: i64, minimum: i64, maximum: i64, guard: &Guard) -> bool {
    active_covenant && handles > 0 && enforces(&Emits::Range { fixed: handles, minimum, maximum }, guard)
}
