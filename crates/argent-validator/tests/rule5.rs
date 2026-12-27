use argent_validator::rule5::{Count, Entry, Statement::*, validate};

#[test]
fn only_ordinary_entries_with_consumes_need_the_guard() {
    assert!(validate(Entry::Delegate, &[]));
    assert!(validate(Entry::Ordinary { consumes: false }, &[]));
    assert!(!validate(Entry::Ordinary { consumes: true }, &[]));
}

#[test]
fn the_binding_must_reach_an_unconditional_check() {
    let coord = || Entry::Ordinary { consumes: true };
    let bind = || BindCovenant { active_input: true };
    let guard = || RequireEq(Count::Covenant, Count::Authorized);
    assert!(validate(coord(), &[bind(), Unrelated, guard(), Unsupported]));
    assert!(!validate(coord(), &[guard(), bind()]));
    assert!(!validate(coord(), &[bind(), Unsupported, guard()]));
    assert!(!validate(coord(), &[bind(), BindCovenant { active_input: false }, guard()]));
    assert!(!validate(coord(), &[bind(), RequireEq(Count::Authorized, Count::Authorized)]));
}
