//! Translation checks on projections of authored Argent and generated Sil.
#![no_std]

extern crate alloc;

pub mod bus;
pub mod delegate;
pub mod expression;
pub mod frames;
pub mod groups;
pub mod mixed;
pub mod outputs;
pub mod peers;
pub mod routes;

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

pub enum Statement {
    BindCovenant { active_input: bool },
    RequireEq(Count, Count),
    Unrelated,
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
