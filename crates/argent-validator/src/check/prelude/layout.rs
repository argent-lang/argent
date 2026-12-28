use alloc::vec::Vec;

use super::templates::{HASH_WIDTH, family_index, has_key, table_width};
use super::{Family, Syntax, initialized_field};

/// The trusted spelling of a route field and its constructor parameter.
pub struct RouteName {
    pub name: Vec<u8>,
    pub initializer: Vec<u8>,
}

pub struct RouteActor {
    pub actor: Vec<u8>,
    pub template: RouteName,
}

pub enum RouteLeaf {
    Actor(RouteActor),
    Family(Vec<u8>),
}

/// Physical order is direct leaves, foreign family digests, and the owning
/// family's direct members and table. Storage fields follow this prefix.
pub(super) fn route_fields<A: Syntax>(
    a: &A,
    contract: &A::Contract,
    owner: &[u8],
    cut: &[RouteLeaf],
    families: &[Family],
) -> Option<usize> {
    let Some(home) = owner_family(families, owner) else { return None };
    #[allow(clippy::manual_map, reason = "Keep the Option branches explicit for extraction")]
    let own_family = match home {
        Some(i) => Some(&families[i]),
        None => None,
    };
    let Some(at) = direct(a, contract, cut, own_family) else { return None };
    let Some(at) = digests(a, contract, at, cut, families, home) else { return None };
    match own_family {
        Some(family) => carried(a, contract, at, family),
        None => Some(at),
    }
}

fn owner_family(families: &[Family], owner: &[u8]) -> Option<Option<usize>> {
    let mut found = None;
    let mut i = 0;
    while i < families.len() {
        if member(&families[i].members, owner) {
            if found.is_some() {
                return None;
            }
            found = Some(i);
        }
        i += 1;
    }
    Some(found)
}

pub(super) fn member(members: &[RouteActor], actor: &[u8]) -> bool {
    let mut i = 0;
    while i < members.len() {
        if &*members[i].actor == actor {
            return true;
        }
        i += 1;
    }
    false
}

fn direct<A: Syntax>(a: &A, contract: &A::Contract, cut: &[RouteLeaf], own_family: Option<&Family>) -> Option<usize> {
    let mut at = 0;
    let mut i = 0;
    while i < cut.len() {
        if let RouteLeaf::Actor(actor) = &cut[i]
            && outside(own_family, &actor.actor)
        {
            if !field(a, contract, at, &actor.template, HASH_WIDTH) {
                return None;
            }
            at += 1;
        }
        i += 1;
    }
    Some(at)
}

fn outside(own_family: Option<&Family>, actor: &[u8]) -> bool {
    match own_family {
        Some(family) => !member(&family.members, actor),
        None => true,
    }
}

fn digests<A: Syntax>(
    a: &A,
    contract: &A::Contract,
    mut at: usize,
    cut: &[RouteLeaf],
    families: &[Family],
    home: Option<usize>,
) -> Option<usize> {
    let mut i = 0;
    while i < cut.len() {
        if let RouteLeaf::Family(id) = &cut[i] {
            let Some(index) = family_index(families, id) else { return None };
            if !matches!(home, Some(current) if index == current) {
                if !field(a, contract, at, &families[index].commitment, HASH_WIDTH) {
                    return None;
                }
                at += 1;
            }
        }
        i += 1;
    }
    Some(at)
}

fn carried<A: Syntax>(a: &A, contract: &A::Contract, mut at: usize, family: &Family) -> Option<usize> {
    let mut i = 0;
    while i < family.members.len() {
        let member = &family.members[i];
        if !has_key(&family.slots, &member.actor) {
            if !field(a, contract, at, &member.template, HASH_WIDTH) {
                return None;
            }
            at += 1;
        }
        i += 1;
    }
    let Some(width) = table_width(family) else { return None };
    if field(a, contract, at, &family.table, width) { Some(at + 1) } else { None }
}

fn field<A: Syntax>(a: &A, contract: &A::Contract, at: usize, expected: &RouteName, width: usize) -> bool {
    let Some(name) = a.field(contract, at) else { return false };
    name == &*expected.name && initialized_field(a, contract, at, &expected.initializer, width)
}
