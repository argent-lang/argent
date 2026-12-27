//! Read authored dispatch bindings and the artifact codec's method layout.

use argent_validator::check::bus::{Dispatch, Method};
#[cfg(test)]
use {super::reader::Reader, crate::compiler::model::EntryModel, argent_validator::check::bus, silverscript_lang::ast::FunctionAst};

use crate::compiler::model::AppCompilationContext;
use crate::compiler::resolve::Binding;
use crate::compiler::syntax::AuthoredEntryStatement;
use crate::compiler::syntax::node::{ChildEdge, RootSlot, SourceNodeCursor};

impl<'i> Dispatch for AppCompilationContext<'i> {
    type Auth = AuthoredEntryStatement<'i>;

    fn authored(&self, entry: &Self::EntryModel) -> Option<&[Self::Auth]> {
        self.resolution.entry_body(entry.id).ok()
    }

    fn method_at(&self, entry: &Self::EntryModel, position: usize) -> Option<Method> {
        let site = SourceNodeCursor::new(entry.id.actor, RootSlot::Entry(entry.id.index))
            .child(ChildEdge::Body)
            .child(ChildEdge::Statement(position))
            .child(ChildEdge::CallTarget);
        let resolution = self.resolution;
        let target = resolution.nodes().find(&site.address)?;
        let Binding::InterfaceMethod { interface, index } = resolution.bindings(entry.id.actor).sites.get(&target)? else {
            return None;
        };
        // Re-derive the frame and selector from the bound declaration's codec schema.
        let layout = self.types.dispatch_methods.get(&(*interface, *index))?.schema.layout().ok()?;
        Some(Method { method_id: layout.method_id, push_header: layout.push_header, statement_len: layout.statement_len })
    }

    fn method_ids(&self) -> Vec<Option<[u8; 32]>> {
        let mut ids: Vec<_> =
            self.types.dispatch_methods.values().map(|method| method.schema.layout().ok().map(|layout| layout.method_id)).collect();
        ids.sort_unstable();
        ids
    }
}

#[cfg(test)]
fn check(model: &AppCompilationContext<'_>, entry: &EntryModel<'_>, target: &FunctionAst<'_>) -> bool {
    let Some(authored) = model.authored(entry) else { return false };
    bus::check(&Reader::default(), model, entry, authored, target)
}

#[cfg(test)]
fn exercise(source: &str, edits: &[(&str, &str)]) {
    use super::super::CompiledActors;
    use crate::compiler::loader::SourceSet;
    use crate::compiler::model::default_route_planner;
    use silverscript_lang::ast::{ContractAst, parse_contract_ast};
    use std::path::PathBuf;

    let sources = SourceSet::discover_inline(PathBuf::from("app.ag"), source.to_owned()).unwrap();
    sources
        .with_resolved(|program| {
            let model = AppCompilationContext::from_resolved(&program, None, &Default::default(), &default_route_planner)?;
            let compiled = CompiledActors::from_model(&model)?;
            let mut tested_service = false;
            for (id, _) in model.app_actors.iter_with_ids() {
                let accepts = |contract: &ContractAst<'_>| {
                    model.entries_in_app_order().filter(|(_, e)| e.id.actor == id).all(|(_, e)| {
                        let target = contract.functions.iter().find(|f| f.name == e.source().name).unwrap();
                        check(&model, e, target)
                    })
                };
                let sil = compiled.format_actor(id)?;
                assert!(accepts(compiled.contract(id)?), "retained {sil}");
                assert!(accepts(&parse_contract_ast(&sil).unwrap()), "reparsed {sil}");
                if compiled.contract(id)?.name == "Service" {
                    tested_service = true;
                    for &(from, to) in edits {
                        let changed = sil.replacen(from, to, 1);
                        assert_ne!(changed, sil, "missing {from}");
                        assert!(!accepts(&parse_contract_ast(&changed).unwrap()), "accepted {from} -> {to}");
                    }
                }
            }
            assert!(tested_service);
            Ok(())
        })
        .unwrap();
}

#[test]
fn bus_translation() {
    let source = r#"
        interface Fee { fn quote(int amount) -> int; }
        actor Service implements Fee {
            entry settle(int check) emits none {
                serve Fee::quote as |amount| => amount + check;
            }
            entry admin(int check) emits none { require(check == 1); }
        }
        actor Sibling { entry stop() emits none {} }
        app Test { actor Service; actor Sibling; }
    "#;
    exercise(
        source,
        &[
            ("byte[] gen__dispatch_bus_0, int check", "int check, byte[] gen__dispatch_bus_0"),
            ("byte[] gen__dispatch_bus_0", "byte[48] gen__dispatch_bus_0"),
            ("byte[] gen__dispatch_bus_0", "byte[] gen__dispatch_bus_0, byte[] gen__dispatch_bus_0"),
            ("this.activeInputIndex, 0, 49", "0, 0, 49"),
            ("this.activeInputIndex, 0, 49", "this.activeInputIndex, 1, 49"),
            ("this.activeInputIndex, 0, 49", "this.activeInputIndex, 0, 50"),
            ("OpTxInputScriptSigSubstr(", "otherReader("),
            ("byte[1](0x30)", "byte[2](0x4c30)"),
            ("+ gen__dispatch_bus_0)", "+ other)"),
            ("gen__dispatch_bus_0.slice(0, 32)", "other.slice(0, 32)"),
            ("gen__dispatch_bus_0.slice(0, 32)", "gen__dispatch_bus_0.slice(1, 32)"),
            ("gen__dispatch_bus_0.slice(0, 32)", "gen__dispatch_bus_0.slice(0, 31)"),
            ("gen__dispatch_bus_0.slice(0, 32)", "gen__dispatch_bus_0.slice(0, 33)"),
            // Flip the final bit of Fee::quote to catch a truncated ID check.
            ("c861a5bf)", "c861a5be)"),
            ("byte[1](0x00)", "byte[1](0x01)"),
            ("this.activeInputIndex, 0, 1", "this.activeInputIndex, 0, 0"),
            ("byte[] gen__dispatch_bus, int check", "int check, byte[] gen__dispatch_bus"),
        ],
    );
}

#[test]
fn bus_translation_push_header_boundaries() {
    for width in [75, 76, 255, 256, 65_535, 65_536] {
        let bytes = width - 33;
        let source = format!(
            r#"
            interface Probe {{ fn probe(byte[{bytes}] data) -> bool; }}
            state StateData {{ int nonce; }}
            actor Service owns StateData implements Probe {{
                entry call() emits none {{ serve Probe::probe as |data| => false; }}
            }}
            app Test {{ actor Service; }}
        "#
        );
        exercise(&source, &[]);
    }
}

#[test]
fn bus_translation_rejects_layout_cache_mutation() {
    use super::super::CompiledActors;
    use crate::compiler::codegen::sil::ContractLowerer;
    use crate::compiler::loader::SourceSet;
    use crate::compiler::model::default_route_planner;
    use silverscript_lang::ast::parse_contract_ast;
    use std::path::PathBuf;

    let source = r#"
        interface Fee { fn quote(int amount) -> int; fn total(int amount) -> int; }
        actor Service implements Fee {
            entry settle() emits none { serve Fee::quote as |amount| => amount; }
            entry sum() emits none { serve Fee::total as |amount| => amount; }
        }
        app Test { actor Service; }
    "#;
    let sources = SourceSet::discover_inline(PathBuf::from("app.ag"), source.to_owned()).unwrap();
    sources
        .with_resolved(|program| {
            let mut model = AppCompilationContext::from_resolved(&program, None, &Default::default(), &default_route_planner)?;
            let (actor, _) = model.app_actors.iter_with_ids().next().unwrap();
            let sil = CompiledActors::from_model(&model)?.format_actor(actor)?;
            let original = parse_contract_ast(&sil).unwrap();

            // Give both methods the same cached ID and a longer frame. The
            // emitter now uses the same ordinal for both, with the wrong guard literals.
            for method in model.types.dispatch_methods.values_mut() {
                method.layout.method_id = [0; 32];
                method.layout.push_header = vec![49];
                method.layout.statement_len = 49;
            }
            let changed = ContractLowerer::new(actor, &model)?.lower_actor(&Default::default())?;
            for (_, entry) in model.entries_in_app_order() {
                let name = &entry.source().name;
                let before = original.functions.iter().find(|f| &f.name == name).unwrap();
                let after = changed.functions.iter().find(|f| &f.name == name).unwrap();
                assert!(check(&model, entry, before), "cache mutation rejected original {name}");
                assert!(!check(&model, entry, after), "accepted {name} emitted with the corrupted cache");
            }
            Ok(())
        })
        .unwrap();
}
