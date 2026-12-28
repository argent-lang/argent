//! Singleton handles around one ranged clause.

use crate::outputs::{Slot, ordered_at};

/// Before the range the ordinal is a literal. After the range Sil computes
/// count - distance. Read those distances from the end so the final handle
/// must have distance 1, the penultimate 2, etc. A peer group reserves slot
/// zero for its leader, which affects only the forward scan.
pub fn ordered(before: usize, after: usize, front: &[Slot], back: &[Slot], reserve_leader: bool) -> bool {
    ordered_at(before, front, reserve_leader) && ordered_at(after, back, true)
}
