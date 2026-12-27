//! Validate an app's first dispatch argument against the generated Sil prefix.

/// The two byte lists are the header from the method layout (or [0] for an
/// empty bus) and the literal extracted from the first require statement.
/// `active` selects the running input. `first` binds the other operand to the
/// leading byte-array parameter. Kaspa push headers occupy at most five bytes.
pub fn frame(header: &[u8], width: u32, literal: &[u8], active: bool, first: bool, start: i64, end: i64) -> bool {
    active && first && start == 0 && header.len() <= 5 && end == header.len() as i64 + width as i64 && header == literal
}
