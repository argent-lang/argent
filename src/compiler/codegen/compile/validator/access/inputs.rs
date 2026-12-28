use std::collections::BTreeMap;

use crate::compiler::resolve::{Binding, LocalId, ResolvedModules};
use crate::compiler::syntax::node::{ChildEdge, EntryId, NodeAddress, ReferenceRole, RootSlot};
use crate::compiler::syntax::source::Origin;
use crate::error::Result;
use argent_validator::check::access::Site;

use super::missing;

#[derive(Clone, Copy)]
pub(super) enum Declaration<'a> {
    Active,
    Consumed { local: LocalId, handle: &'a str },
    Observed { local: LocalId, group: &'a str, member: &'a str },
}

impl Declaration<'_> {
    pub(super) fn local(self) -> Option<LocalId> {
        match self {
            Self::Active => None,
            Self::Consumed { local, .. } | Self::Observed { local, .. } => Some(local),
        }
    }
}

#[derive(Default)]
pub(super) struct Bindings<'a> {
    consumed: BTreeMap<LocalId, usize>,
    observed: BTreeMap<LocalId, BTreeMap<&'a str, usize>>,
}

impl<'a> Bindings<'a> {
    pub(super) fn add(&mut self, declaration: Declaration<'a>, index: usize) -> Result<()> {
        let previous = match declaration {
            Declaration::Active => None,
            Declaration::Consumed { local, .. } => self.consumed.insert(local, index),
            Declaration::Observed { local, member, .. } => self.observed.entry(local).or_default().insert(member, index),
        };
        if previous.is_some() {
            return Err(missing("unique input declaration"));
        }
        Ok(())
    }

    pub(super) fn sites(&self, resolution: &ResolvedModules<'_>, entry: EntryId) -> Vec<(Site, usize)> {
        let mut sites = Vec::new();
        for (id, binding) in &resolution.bindings(entry.actor).sites {
            let node = resolution.nodes().node(*id);
            if node.address.owner != entry.actor
                || node.address.root != RootSlot::Entry(entry.index)
                || node.address.children.first() != Some(&ChildEdge::Body)
                || !matches!(node.reference_role, Some(ReferenceRole::Value | ReferenceRole::ActorTarget))
            {
                continue;
            }
            let Some(site) = authored_site(node.origin) else { continue };
            match binding {
                Binding::RuntimeRoot => sites.push((site, 0)),
                Binding::Local(local) => {
                    if let Some(index) = self.consumed.get(local) {
                        sites.push((site, *index));
                    }
                    if let Some(members) = self.observed.get(local)
                        && let Some((member, site)) = observed_member(resolution, &node.address)
                        && let Some(index) = members.get(member)
                    {
                        sites.push((site, *index));
                    }
                }
                _ => {}
            }
        }
        sites
    }
}

// The indexed field labels identify `inputs.<member>` above the bound root,
// including when the authored expression uses spaces around the dots.
fn observed_member<'a>(resolution: &'a ResolvedModules<'_>, root: &NodeAddress) -> Option<(&'a str, Site)> {
    let mut address = root.clone();
    let ("inputs", _) = parent_field(resolution, &mut address)? else { return None };
    parent_field(resolution, &mut address)
}

fn parent_field<'a>(resolution: &'a ResolvedModules<'_>, address: &mut NodeAddress) -> Option<(&'a str, Site)> {
    if address.children.pop() != Some(ChildEdge::ExpressionSource) {
        return None;
    }
    let nodes = resolution.nodes();
    let expression = authored_site(nodes.node(nodes.find(address)?).origin)?;
    address.children.push(ChildEdge::FieldLabel);
    let label = nodes.find(address);
    address.children.pop();
    let (start, end) = authored_site(nodes.node(label?).origin)?;
    let name = resolution.source_text(address.owner.module).get(start..end)?;
    Some((name, expression))
}

fn authored_site(origin: Origin) -> Option<Site> {
    match origin {
        Origin::Authored { start, end, .. } => Some((start, end)),
        Origin::Generated { .. } => None,
    }
}
