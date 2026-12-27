//! Ordinary consumers select peers after the leader in the active covenant.

use crate::outputs::{Slot, ordered_at};

/// The adapter ties each lookup to a single stable covenant binding. The
/// binding must have been read from the active input, not another input.
pub fn ordered(expected: usize, active_covenant: bool, slots: &[Slot]) -> bool {
    active_covenant && ordered_at(expected, slots, true)
}
