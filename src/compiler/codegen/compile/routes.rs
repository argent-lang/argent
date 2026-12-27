//! Connect the resolved actor enum to the completed runtime route table.

use std::collections::BTreeMap;

use argent_validator::routes::{Slot, selector_fits};

use crate::artifact::{Artifact, RuntimeFieldRoleArtifact};
use crate::compiler::model::AppCompilationContext;
use crate::error::{ArgentError, Result};

/// Family membership is a set. A selector also requires the table to start
/// with the enum variants in declaration order, including for a fixed choice.
pub(in crate::compiler::codegen) fn check(model: &AppCompilationContext<'_>, artifact: &Artifact) -> Result<()> {
    let app = &artifact.argent;
    let plan = &app.template_plan;
    let ids = app.actors.keys().enumerate().map(|(i, name)| (name, i)).collect::<BTreeMap<_, _>>();
    for (actor, entry) in model.entries_in_app_order() {
        let selectors = entry.template_selectors();
        if selectors.is_empty() {
            continue;
        }
        let owner = &actor.name;
        let name = &entry.source().name;
        let error = |reason: &str| ArgentError::new(format!("route selector validation failed for `{owner}::{name}`: {reason}"));
        let emitted = app.actors.get(owner).and_then(|actor| actor.entry(name)).ok_or_else(|| error("missing entry"))?;
        if emitted.template_selectors.len() != selectors.len() {
            return Err(error("selector count differs from source"));
        }

        // Artifact consistency has already matched the role to its ordered
        // receipt. Read actor names from the runtime role and offsets from the receipt.
        let mut families = plan.route_families.values().filter(|family| family.actors.contains(owner));
        let (Some(family), None) = (families.next(), families.next()) else {
            return Err(error("selector owner must belong to one route family"));
        };
        let table = plan.route_tables.get(&family.table_id).ok_or_else(|| error("missing family table"))?;
        let role = plan.runtime_states.get(owner).and_then(|state| state.field_roles.iter().find(|f| f.name == table.field));
        let Some(RuntimeFieldRoleArtifact::TemplateTable { contracts }) = role.map(|field| &field.role) else {
            return Err(error("selector owner does not carry the family table"));
        };
        let id = |actor: &String| ids.get(actor).copied().ok_or_else(|| error("unknown actor"));
        let slots = contracts
            .iter()
            .zip(&table.entries)
            .map(|(name, slot)| Ok(Slot { actor: id(name)?, offset: slot.offset }))
            .collect::<Result<Vec<_>>>()?;

        for selector in selectors.values() {
            let source = model.actor_enums.get(&selector.actor_enum).ok_or_else(|| error("missing source enum"))?;
            let declaration = app.actor_enums.get(&selector.actor_enum).ok_or_else(|| error("missing artifact enum"))?;
            let emitted =
                emitted.template_selectors.iter().find(|s| s.name == selector.name).ok_or_else(|| error("missing selector"))?;
            if source.state != family.state
                || source.state != declaration.state
                || source.state != emitted.state
                || source.variants != declaration.variants
                || source.variants != emitted.variants
                || selector.actor_enum != emitted.actor_enum
                || selector.fixed_actor != emitted.fixed_actor
            {
                return Err(error("selector metadata differs from the source declaration"));
            }
            let variants = source.variants.iter().map(id).collect::<Result<Vec<_>>>()?;
            if !selector_fits(&variants, &slots, table.byte_len) {
                return Err(error("route table must start with the actor enum variants in declaration order"));
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use std::path::PathBuf;

    use super::*;
    use crate::compiler::loader::SourceSet;
    use crate::compiler::model::default_route_planner;

    #[test]
    fn selector_rejects_a_valid_route_table_built_for_the_opposite_order() {
        let source = include_str!("../../../../examples/route_state_bodies.ag").replace("\r\n", "\n");
        let mut normal = crate::compile_inline("board.ag", &source).unwrap();
        let reversed = source.replacen("Pawn;\n    Knight;", "Knight;\n    Pawn;", 1);
        let swapped = crate::compile_inline("board.ag", reversed).unwrap();
        let sources = SourceSet::discover_inline(PathBuf::from("board.ag"), source).unwrap();
        sources
            .with_resolved(|program| {
                let model = AppCompilationContext::from_resolved(&program, None, &Default::default(), &default_route_planner)?;
                check(&model, &normal)?;
                assert!(check(&model, &swapped).unwrap_err().to_string().contains("metadata"));
                // Keep all receipts and proofs from a valid build. Only the source
                // and selector metadata now disagree with the actual table prefix.
                normal.argent.template_plan = swapped.argent.template_plan.clone();
                assert!(check(&model, &normal).unwrap_err().to_string().contains("declaration order"));
                Ok(())
            })
            .unwrap();
    }
}
