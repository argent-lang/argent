//! Shared spellings for generated SilverScript identifiers.
//!
//! In extracted checks, use `const { NAME.as_bytes() }` so Charon
//! translates the spelling as a byte literal. Keep a fixed-size array
//! where an existing check coerces it to a slice at each use.

pub const RESERVED_GENERATED_PREFIX: &str = "gen__";
pub const RESERVED_INTERNAL_AS_CAST_PREFIX: &str = "__as_cast_";
pub const COV_ID: &str = "gen__cov_id";
pub const CHECKED_RANGE_INDEX: &str = "gen__checked_range_index";
pub const RANGE_INDEX: &str = "gen__range_index";
pub const RANGE_COUNT: &str = "gen__range_count";
pub const DIGEST_PREFIX: &str = "gen__digest_";
pub const GENERATED_INIT_PREFIX: &str = "gen__init_";
pub const INIT_PREFIX: &str = "init_";

pub const DISPATCH_BUS: &str = "gen__dispatch_bus";
pub const DISPATCH_READER_PREFIX: &str = "gen__dispatch_read_";
pub const DISPATCH_ARG_PREFIX: &str = "gen__dispatch_arg_";
pub const DISPATCH_PEER: &str = "gen__dispatch_peer";
pub const DISPATCH_SERVER_ID: &str = "gen__dispatch_server_id";
pub const DISPATCH_INPUT: &str = "gen__dispatch_input";
pub const DISPATCH_FRAME: &str = "gen__dispatch_frame";
pub const DISPATCH_ANSWER: &str = "gen__dispatch_answer";

// Preserve the array type of a byte literal at sites that borrow it as a
// slice. Both the size and the conversion are checked at compile time.
macro_rules! fixed_bytes {
    ($name:ident) => {
        const { $name.as_bytes().as_array::<{ $name.len() }>().unwrap() }
    };
}
pub(crate) use fixed_bytes;
