//! Ordinary consumers select peers after the leader in the active covenant.

use crate::outputs::{Emits, Guard, Slot, enforces, ordered_at};

/// [crate::check::peers] ties each lookup to the same stable covenant ID
/// binding and checks that the binding comes from the active input.
pub fn ordered(expected: usize, active_covenant: bool, slots: &[Slot]) -> bool {
    active_covenant && ordered_at(expected, slots, true)
}

/// With one range among H consumed handles, there are H-1 fixed peers and
/// one leader. Subtract H from the group's input count, then apply the same
/// inclusive interval check used for authorized outputs.
pub fn ranged(active_covenant: bool, handles: i64, minimum: i64, maximum: i64, guard: &Guard) -> bool {
    active_covenant && handles > 0 && enforces(&Emits::Range { fixed: handles, minimum, maximum }, guard)
}

/// Numeric operands from the peer authentication loop. The syntax check verifies
/// the end local, loop variable, covenant operand and actor authentication.
pub struct Traversal {
    pub start: i64,
    pub limit: i64,
    pub offset: i64,
}

/// Skip the leader and each singleton declared before the range. Comparing
/// offset - 1 after the positivity check avoids overflowing on malformed input.
pub fn traverses(before: i64, maximum: i64, code: &Traversal) -> bool {
    code.start == 0 && code.limit == maximum && code.offset > 0 && code.offset - 1 == before
}
