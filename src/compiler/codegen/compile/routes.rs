//! Read the resolved model and retained Sil for the route selector check.

use argent_validator::check::routes::{self, ActorEnum, RouteBindings, RouteModel, RouteUse, Selector, SourceSelector};
use argent_validator::check::successor::{ResolvedRoutes, Target};
use silverscript_lang::ast::ContractAst;

use super::{CompiledActors, validator::reader::Reader};
use crate::artifact::Artifact;
use crate::compiler::model::{AppCompilationContext, EntryModel, TemplateSelector};
use crate::compiler::resolve::LocalId;
use crate::compiler::syntax::{AuthoredEntryRoute, AuthoredEntryStatement, EntryDecl};
use crate::error::{ArgentError, Result};

mod access;

struct CompiledRoutes<'m> {
    model: &'m AppCompilationContext<'m>,
    compiled: &'m CompiledActors<'m>,
    entries: Vec<CompiledEntry<'m>>,
}

struct CompiledEntry<'m> {
    owner: &'m [u8],
    entry: &'m EntryModel<'m>,
    selectors: Vec<&'m TemplateSelector>,
}

impl RouteBindings<AuthoredEntryRoute<'_>> for EntryModel<'_> {
    type Binding = LocalId;

    fn route_use(&self, route: &AuthoredEntryRoute<'_>) -> Option<RouteUse<'_, LocalId>> {
        let resolved = self.resolved(route)?;
        let binding = match resolved.target {
            Some(Target::Local(id)) => Some(id),
            _ => None,
        };
        Some(RouteUse { output: resolved.output, binding })
    }
}

impl<'m> RouteModel<AuthoredEntryRoute<'m>> for CompiledRoutes<'m> {
    type Entry = EntryModel<'m>;
    type Declaration = EntryDecl;
    type Contract = ContractAst<'m>;
    type Auth = AuthoredEntryStatement<'m>;
    type ReadError = ArgentError;
    type Name = String;

    fn entry_count(&self) -> usize {
        self.entries.len()
    }

    fn entry_at(&self, i: usize) -> (&[u8], &Self::Entry) {
        let entry = &self.entries[i];
        (entry.owner, entry.entry)
    }

    fn declaration<'e>(&self, entry: &'e Self::Entry) -> &'e EntryDecl {
        entry.source()
    }

    fn selector_count(&self, entry: usize) -> usize {
        self.entries[entry].selectors.len()
    }

    fn selector(&self, entry: usize, i: usize) -> SourceSelector<'_, String, LocalId> {
        let s = self.entries[entry].selectors[i];
        SourceSelector {
            selector: Selector {
                name: s.name.as_bytes(),
                actor_enum: s.actor_enum.as_bytes(),
                state: s.state.as_bytes(),
                variants: &s.variants,
                fixed_actor: s.fixed_actor.as_deref().map(str::as_bytes),
            },
            binding: s.binding,
        }
    }

    fn actor_enum(&self, name: &[u8]) -> Option<ActorEnum<'_, String>> {
        let enumeration = self.model.actor_enums.get(str::from_utf8(name).ok()?)?;
        Some(ActorEnum { state: enumeration.state.as_bytes(), variants: &enumeration.variants })
    }

    fn contract(&self, entry: &Self::Entry) -> Result<&ContractAst<'m>> {
        self.compiled.contract(entry.id.actor)
    }

    fn authored_body(&self, entry: &Self::Entry) -> Result<&[AuthoredEntryStatement<'m>]> {
        self.model.resolution.entry_body(entry.id)
    }
}

pub(in crate::compiler::codegen) fn check(
    model: &AppCompilationContext<'_>,
    compiled: &CompiledActors<'_>,
    artifact: &Artifact,
) -> Result<()> {
    let model = CompiledRoutes {
        model,
        compiled,
        entries: model
            .entries_in_app_order()
            .map(|(actor, entry)| CompiledEntry {
                owner: actor.name.as_bytes(),
                entry,
                selectors: entry.template_selectors().values().collect(),
            })
            .collect(),
    };
    let reader = Reader::default();
    routes::check(&reader, &reader, &model, &access::ArtifactRoutes::new(&artifact.argent)).map_err(|error| match error {
        routes::Error::Read(error) => error,
        routes::Error::Invalid { owner, entry, reason } => {
            let owner = String::from_utf8_lossy(owner);
            let entry = String::from_utf8_lossy(entry);
            ArgentError::new(format!("route selector validation failed for `{owner}::{entry}`: {reason}"))
        }
    })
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
                let compiled = CompiledActors::from_model(&model)?;
                check(&model, &compiled, &normal)?;
                assert!(check(&model, &compiled, &swapped).unwrap_err().to_string().contains("metadata"));
                // Keep all receipts and proofs from a valid build. Only the source
                // and selector metadata now disagree with the actual table prefix.
                normal.argent.template_plan = swapped.argent.template_plan.clone();
                assert!(check(&model, &compiled, &normal).unwrap_err().to_string().contains("declaration order"));
                Ok(())
            })
            .unwrap();
    }

    #[test]
    fn selector_can_be_used_on_either_branch() {
        let step = "become next <- target(next_board);";
        let source = include_str!("../../../../examples/route_state_bodies.ag")
            .replace(step, &format!("if (ply > 0) {{ {step} }} else {{ {step} }}"));
        crate::compile_inline("board.ag", source).unwrap();
    }

    #[test]
    fn selector_requires_the_guarded_slice_to_reach_the_declared_output() {
        use silverscript_lang::ast::parse_contract_ast;

        let source = include_str!("../../../../examples/route_state_bodies.ag");
        let artifact = crate::compile_inline("board.ag", source).unwrap();
        let sources = SourceSet::discover_inline(PathBuf::from("board.ag"), source.to_string()).unwrap();
        sources
            .with_resolved(|program| {
                let model = AppCompilationContext::from_resolved(&program, None, &Default::default(), &default_route_planner)?;
                let mux = model.types.names["Mux"];
                let sil = CompiledActors::from_model(&model)?.format_actor(mux)?;
                let validate = |text: &str| {
                    let mut compiled = CompiledActors::from_model(&model)?;
                    compiled.contracts.get_mut(&mux).unwrap().contract = parse_contract_ast(text).unwrap();
                    check(&model, &compiled, &artifact)
                };
                validate(&sil)?;
                let start = sil.find("validateOutputStateWithTemplate(").unwrap();
                let end = start + sil[start..].find(");").unwrap() + 2;
                let mut guarded = sil.clone();
                guarded.replace_range(start..end, &format!("if (false) {{ {} }}", &sil[start..end]));
                assert!(validate(&guarded).is_err());
                for (from, to) in [
                    ("gen__target_selector = target", "gen__target_selector = 1"),
                    ("require(gen__target_selector >= 0);", ""),
                    ("gen__target_selector < 2", "gen__target_selector < 3"),
                    ("gen__target_selector < 2", "gen__target_selector <= 2"),
                    ("gen__mux_routes.slice", "gen__other_routes.slice"),
                    ("gen__target_selector * 32,", "gen__target_selector * 16,"),
                    ("gen__target_selector * 32 + 32", "gen__target_selector * 32 + 31"),
                    ("gen__next_output_idx,", "gen__other_output_idx,"),
                    ("gen__target_suffix,", "gen__other_suffix,"),
                    ("gen__target_template\n", "gen__mux_template\n"),
                ] {
                    let changed = sil.replacen(from, to, 1);
                    assert_ne!(sil, changed);
                    assert!(validate(&changed).is_err(), "accepted {from} changed to {to}");
                }
                Ok(())
            })
            .unwrap();
    }
}
