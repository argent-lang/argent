use argent_validator::frames::{Frame, first_conflict};

#[test]
fn catches_an_ambiguity_at_every_pair_of_actor_indices() {
    // Distinct prefixes, variable one-byte states and a shared suffix.
    let scripts = [[0, 10, 9], [1, 11, 9], [2, 12, 9], [3, 13, 9], [4, 14, 9]];
    let check = |scripts: &[[u8; 3]]| {
        let actors = scripts.iter().map(|bytecode| Frame { bytecode, state_start: 1, state_end: 2 }).collect::<Vec<_>>();
        first_conflict(&actors)
    };
    for len in 0..=scripts.len() {
        assert_eq!(check(&scripts[..len]), None);
    }
    for i in 0..scripts.len() {
        for j in i + 1..scripts.len() {
            let mut changed = scripts;
            changed[j][0] = changed[i][0];
            assert_eq!(check(&changed), Some((i, j)));
        }
    }
}
