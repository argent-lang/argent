use argent_validator::routes::{Slot, selector_fits};

#[test]
fn selector_checks_only_the_declared_prefix_but_every_slot_must_fit() {
    let mut table = [Slot { actor: 4, offset: 0 }, Slot { actor: 2, offset: 32 }, Slot { actor: 7, offset: 64 }];
    assert!(selector_fits(&[4, 2], &table, 96));
    assert!(!selector_fits(&[2, 4], &table, 96));
    assert!(!selector_fits(&[4, 2], &table[..1], 96));
    assert!(!selector_fits(&[4, 2, 7], &table, 95));
    table[1].offset = 31;
    assert!(!selector_fits(&[4, 2], &table, 96));
}
