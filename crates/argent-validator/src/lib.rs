//! Translation checks on borrowed Argent, SilverScript, and artifact data.
//! See [ast] for the reader contract and [check::program] for the checks.
#![no_std]

extern crate alloc;

pub mod ast;
pub mod bus;
// Keep failure paths explicit in the readers. The pinned extractor cannot translate Option's Try::branch.
#[allow(clippy::question_mark)]
pub mod check;
pub mod delegate;
pub mod expression;
pub mod frames;
pub mod generated_names;
pub mod groups;
pub mod mixed;
pub mod outputs;
pub mod peers;
pub mod routes;
pub mod rule5;
