//! Check the ordered prefix used to select actor templates.

/// The runtime actor at one position, paired with its route receipt's byte offset.
/// Actor IDs are local ordinals from one common map of in-app actor names.
pub struct Slot {
    pub actor: usize,
    pub offset: usize,
}

/// Every enum ordinal must select the declared actor, with a complete
/// 32-byte template in bounds. A route family may contain more actors.
pub fn selector_fits(variants: &[usize], table: &[Slot], byte_len: usize) -> bool {
    if variants.len() < 2 || variants.len() > table.len() || variants.len() > byte_len / 32 {
        return false;
    }
    let mut i = 0;
    while i < variants.len() {
        let slot = &table[i];
        if slot.actor != variants[i] || slot.offset != i * 32 {
            return false;
        }
        i += 1;
    }
    true
}
