use super::{
    AppCompilationContext, CompiledActors, ContractAst, EntryModel, FunctionAst, PathBuf, Reader, SourceSet, default_route_planner,
    parse_contract_ast,
};
use crate::compiler::codegen::sil::ContractLowerer;
use argent_validator::check::bus::{self, Dispatch};

fn check(model: &AppCompilationContext<'_>, entry: &EntryModel<'_>, target: &FunctionAst<'_>) -> bool {
    let Some(authored) = model.authored(entry) else { return false };
    bus::check(&Reader::default(), model, entry, authored, target)
}

fn exercise(source: &str, edits: &[(&str, &str)]) {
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
            // A nested write can replace the framed payload before the lambda reads it.
            ("int amount =", "if (check == 0) { gen__dispatch_bus_0 = gen__dispatch_bus_0.slice(0, 32); } int amount ="),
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
