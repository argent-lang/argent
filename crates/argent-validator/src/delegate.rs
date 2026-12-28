//! Rule 2. A delegate cannot be its own leader or authorize a continuation.
//! [crate::check::delegate] reads guards in execution order and separately
//! checks how the entry authenticates its leader.

/// All indexed operations below use the local covenant ID. Positions and
/// counts come directly from integer literals in the generated Sil.
pub enum Guard {
    BindActiveCovenant,
    MinInputs(i64),
    ActiveDiffersFromSlot(i64),
    /// The generated input index for the declared leader handle.
    BindLeaderSlot(i64),
    /// A state read or script check takes that index as input.
    UseLeader,
    AuthorizedCount(i64),
    /// Cannot bypass the next guard or change the covenant binding.
    Unrelated,
    /// Includes unrecognized writes to the local and possible early exits.
    Unsupported,
}

enum Seen {
    Start,
    Covenant,
    Count,
    Position,
    LeaderBound,
    LeaderUsed,
}

/// Recognize the unconditional delegate prelude. Checking the slot against zero
/// (not comparing the active input index itself with zero) is essential in a
/// transaction that batches covenants.
pub fn validate(body: &[Guard]) -> bool {
    let mut i = 0;
    let mut seen = Seen::Start;
    while i < body.len() {
        match (&seen, &body[i]) {
            (_, Guard::Unrelated) => {}
            (Seen::Start, Guard::BindActiveCovenant) => seen = Seen::Covenant,
            (Seen::Covenant, Guard::MinInputs(2)) => seen = Seen::Count,
            (Seen::Count, Guard::ActiveDiffersFromSlot(0)) => seen = Seen::Position,
            (Seen::Position, Guard::BindLeaderSlot(0)) => seen = Seen::LeaderBound,
            (Seen::LeaderBound, Guard::UseLeader) => seen = Seen::LeaderUsed,
            (Seen::LeaderUsed, Guard::AuthorizedCount(0)) => return true,
            _ => return false,
        }
        i += 1;
    }
    false
}
