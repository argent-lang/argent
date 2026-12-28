use super::{Binding, Destination, Evidence, Input, check};

fn reused(minimum: i64, position: usize, actor: usize) -> Evidence {
    let input = Input { authenticated: true, minimum, range_start: Some(2), observed_group: None, proof_position: Some(position) };
    Evidence::Reuse { actor: 1, input_actor: actor, input }
}

#[test]
fn same_layout_never_substitutes_for_the_intended_actor() {
    let other = Destination::Actor(1);
    assert!(check(0, &Destination::Actor(0), &Evidence::Current));
    assert!(!check(0, &other, &Evidence::Current));
    assert!(check(0, &other, &Evidence::Witness(1)));
    assert!(!check(0, &other, &Evidence::Witness(2)));
    assert!(check(0, &other, &reused(1, 3, 1)));
    assert!(!check(0, &other, &reused(1, 3, 2)));
    assert!(!check(0, &other, &reused(0, 3, 1)));
    assert!(!check(0, &other, &reused(1, 2, 1)));
}

#[test]
fn dynamic_reuse_needs_the_same_observation_and_source_binding() {
    let destination = Destination::Observed { group: 4, binding: Some(Binding::Local(1)) };
    let proof = |group, binding, position, authenticated| Evidence::ObservedInput {
        binding,
        input: Input { authenticated, minimum: 1, range_start: Some(2), observed_group: Some(group), proof_position: Some(position) },
    };
    let local = Binding::Local(1);
    assert!(check(0, &destination, &proof(4, local, 2, true)));
    assert!(!check(0, &destination, &proof(4, local, 3, true)));
    assert!(!check(0, &destination, &proof(5, local, 2, true)));
    assert!(!check(0, &destination, &proof(4, Binding::Field(1), 2, true)));
    assert!(!check(0, &destination, &proof(4, local, 2, false)));
}
