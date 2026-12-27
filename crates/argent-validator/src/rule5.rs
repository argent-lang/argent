//! Rule 5 - a coordinated leader must authorize every continuation of its covenant.
//! The compiler adapter supplies the entry kind and the relevant Sil statements.

/// Only an ordinary entry with a consumes clause must enforce this rule.
pub enum Entry {
    Ordinary { consumes: bool },
    Delegate,
}

/// The only operands whose meaning we need to track.
pub enum Count {
    Covenant,   // OpCovOutputCount(gen__cov_id)
    Authorized, // OpAuthOutputCount(this.activeInputIndex)
    Unknown,
}

/// Facts about a top-level Sil statement, in execution order.
pub enum Statement {
    BindCovenant {
        active_input: bool,
    },
    RequireEq(Count, Count),
    /// Execution continues with the covenant binding intact.
    Unrelated,
    /// An early exit or a write could invalidate a later guard.
    Unsupported,
}

/// A coordinated entry must close its covenant's continuation group.
/// A declared consumes range with minimum zero still counts.
pub fn validate(source: Entry, body: &[Statement]) -> bool {
    if !matches!(source, Entry::Ordinary { consumes: true }) {
        return true;
    }
    let mut bound = false;
    let mut i = 0;
    while i < body.len() {
        match &body[i] {
            Statement::BindCovenant { active_input } => bound = *active_input,
            Statement::RequireEq(Count::Covenant, Count::Authorized) if bound => return true,
            Statement::Unsupported => return false,
            _ => {}
        }
        i += 1;
    }
    false
}
