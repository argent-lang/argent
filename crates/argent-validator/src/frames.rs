//! Distinguish in-app actors by the fixed bytes around each compiled state.

/// A compiled redeem script. Bytes in `state_start..state_end` may vary.
pub struct Frame<'a> {
    pub bytecode: &'a [u8],
    pub state_start: usize,
    pub state_end: usize,
}

/// An accepted pair cannot match the same complete script. Compare only the
/// common prefix and common suffix regions, aligned by absolute byte index.
/// Crossing fixed regions can lead to conservative rejection.
pub fn separated(a: &Frame<'_>, b: &Frame<'_>) -> bool {
    let len = a.bytecode.len();
    if len != b.bytecode.len() {
        return true;
    }
    let prefix = a.state_start.min(b.state_start);
    let suffix = a.state_end.max(b.state_end);
    // The artifact reader checks the state span. Keep this standalone scan
    // in bounds even if both supplied start offsets exceed the length.
    if prefix > len {
        return false;
    }
    different(a.bytecode, b.bytecode, 0, prefix) || different(a.bytecode, b.bytecode, suffix, len)
}

fn different(a: &[u8], b: &[u8], mut i: usize, end: usize) -> bool {
    while i < end {
        if a[i] != b[i] {
            return true;
        }
        i += 1;
    }
    false
}
