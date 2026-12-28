use super::{
    AppCompilationContext, CompiledActors, FunctionAst, PathBuf, Reader, SourceSet, default_route_planner, parse_contract_ast,
};
use crate::compiler::model::EntryModel;
use argent_validator::check::{Model, bus::Dispatch, leader};

const BIND: &str = "byte[32] gen__dispatch_server_id = OpInputCovenantId(this.activeInputIndex);";
const GUARD: &str = "require(OpCovInputIdx(gen__dispatch_server_id, 0) == this.activeInputIndex);";

fn end(model: &AppCompilationContext<'_>, entry: &EntryModel<'_>, function: &FunctionAst<'_>) -> Option<usize> {
    let reader = Reader::default();
    let owner = entry.id.actor;
    let layout =
        leader::Layout { leads_delegate: model.delegate(owner, 0).is_some(), physical_fields: model.physical_fields(owner).unwrap() };
    let policy =
        leader::policy(&reader, entry.source(), entry, model.entries(owner).unwrap(), layout, model.authored(entry).unwrap())?;
    leader::check(&reader, &function.body, 1, policy)
}

#[test]
fn dispatch_leader_checks_exact_guard_operands_and_position() {
    let source = r#"
        interface Fee { fn quote(int amount) -> int; }
        state Storage { int fee; }
        actor Service owns Storage implements Fee {
            entry offer() emits none { serve Fee::quote as |amount| => amount + fee; }
            entry retire() emits none {}
        }
        app Test { actor Service; }
    "#;
    let sources = SourceSet::discover_inline(PathBuf::from("service.ag"), source.to_owned()).unwrap();
    sources
        .with_resolved(|program| {
            let model = AppCompilationContext::from_resolved(&program, None, &Default::default(), &default_route_planner)?;
            let compiled = CompiledActors::from_model(&model)?;
            let (_, offer) = model.entries_in_app_order().find(|(_, entry)| entry.source().name == "offer").unwrap();
            let (_, retire) = model.entries_in_app_order().find(|(_, entry)| entry.source().name == "retire").unwrap();
            let sil = compiled.format_actor(offer.id.actor)?;
            let parsed = parse_contract_ast(&sil).unwrap();
            let function = |name: &str| parsed.functions.iter().find(|f| f.name == name).unwrap().clone();
            let original = function("offer");
            assert_eq!(end(&model, offer, &original), Some(3));
            for (from, to) in [
                (BIND, ""),
                (GUARD, ""),
                ("byte[32] gen__dispatch_server_id", "byte[] gen__dispatch_server_id"),
                ("byte[32] gen__dispatch_server_id", "byte[32] wrong_id"),
                ("OpInputCovenantId(this.activeInputIndex)", "OpInputCovenantId(0)"),
                ("OpInputCovenantId(this.activeInputIndex)", "OpInputCovenantId(this.activeInputIndex, 0)"),
                ("OpCovInputIdx(gen__dispatch_server_id, 0)", "OpCovInputIdx(wrong_id, 0)"),
                ("OpCovInputIdx(gen__dispatch_server_id, 0)", "OpCovInputIdx(gen__dispatch_server_id, 1)"),
                ("OpCovInputIdx(gen__dispatch_server_id, 0)", "OpCovInputIdx(gen__dispatch_server_id, 0, 0)"),
                ("OpCovInputIdx(gen__dispatch_server_id, 0)", "OtherInputIdx(gen__dispatch_server_id, 0)"),
                ("== this.activeInputIndex", "!= this.activeInputIndex"),
                ("== this.activeInputIndex", "== 0"),
                (GUARD, "if (true) { require(OpCovInputIdx(gen__dispatch_server_id, 0) == this.activeInputIndex); }"),
            ] {
                let changed = sil.replacen(from, to, 1);
                assert_ne!(sil, changed, "missing {from}");
                let contract = parse_contract_ast(&changed).unwrap();
                let target = contract.functions.iter().find(|f| f.name == "offer").unwrap();
                assert_eq!(end(&model, offer, target), None, "accepted {from} -> {to}");
            }
            for (left, right) in [(0, 1), (1, 2), (2, 3)] {
                let mut changed = original.clone();
                changed.body.swap(left, right);
                assert_eq!(end(&model, offer, &changed), None, "accepted swap {left}, {right}");
            }
            let mut changed = original.clone();
            changed.body.extend_from_slice(&original.body[1..3]);
            assert_eq!(end(&model, offer, &changed), None, "accepted duplicate guard after serve");

            let mut idle = function("retire");
            assert_eq!(end(&model, retire, &idle), Some(1));
            let mut nested = idle.clone();
            nested
                .body
                .push(silverscript_lang::ast::Statement::Block { body: original.body[1..3].to_vec(), span: Default::default() });
            assert_eq!(end(&model, retire, &nested), None, "accepted nested guard for non-serving entry");
            idle.body.splice(1..1, original.body[1..3].iter().cloned());
            assert_eq!(end(&model, retire, &idle), None, "accepted guard for non-serving entry");
            Ok(())
        })
        .unwrap();
}

#[test]
fn dispatch_leader_distinguishes_output_and_group_regimes() {
    let source = r#"
        interface Fee { fn quote(int amount) -> int; }
        const int ZERO = 0;
        state Storage { int nonce; }
        actor Empty implements Fee {
            entry offer() emits none { serve Fee::quote as |amount| => amount; }
        }
        actor Current implements Fee {
            entry offer() emits next: Current {
                serve Fee::quote as |amount| => amount;
                unrestricted(next.value);
                become next <- self;
            }
        }
        actor Spawn implements Fee {
            entry offer() spawns children by children_id { outputs { child: Child } } emits none {
                serve Fee::quote as |amount| => amount;
                unrestricted(children.outputs.child.value);
                require children.outputs become { child <- Child(Storage { nonce: 1 }) };
            }
        }
        actor Observe implements Fee {
            entry offer(cov_id remote_id) observes remote by remote_id { outputs { child: Child } } emits none {
                serve Fee::quote as |amount| => amount;
                require remote.outputs become { child <- Child(Storage { nonce: 1 }) };
            }
        }
        actor Child owns Storage { entry stop() emits none {} }
        actor Leader owns Storage implements Fee {
            entry lone() emits none { serve Fee::quote as |amount| => amount; }
            entry fixed() consumes { peer: Member } emits none { serve Fee::quote as |amount| => amount; }
            entry ranged() consumes { peers: Member[ZERO..=2] } emits none { serve Fee::quote as |amount| => amount; }
        }
        actor Member owns Storage implements Fee {
            delegate assist() consumes { leader: Leader } {}
            entry offer() emits none { serve Fee::quote as |amount| => amount; }
            entry optional(int count) emits next: Member[ZERO..=2] {
                serve Fee::quote as |amount| => amount;
                Storage[] states;
                for (i, 0, count, 2) {
                    states = states.append(Storage { nonce: i });
                    unrestricted(next[i].value);
                }
                become next <- Member[](states);
            }
            entry mixed(int count) emits { next: Member, rest: Member[ZERO..=2] } {
                serve Fee::quote as |amount| => amount;
                Storage[] states;
                unrestricted(next.value);
                for (i, 0, count, 2) {
                    states = states.append(Storage { nonce: i });
                    unrestricted(rest[i].value);
                }
                become { next <- self, rest <- Member[](states) };
            }
        }
        app Test { actor Empty; actor Current; actor Spawn; actor Observe; actor Child; actor Leader; actor Member; }
    "#;
    let sources = SourceSet::discover_inline(PathBuf::from("regimes.ag"), source.to_owned()).unwrap();
    sources
        .with_resolved(|program| {
            let model = AppCompilationContext::from_resolved(&program, None, &Default::default(), &default_route_planner)?;
            let compiled = CompiledActors::from_model(&model)?;
            let (_, current) = model.entries_in_app_order().find(|(actor, _)| actor.name == "Current").unwrap();
            let guard = &compiled.contract(current.id.actor)?.functions.iter().find(|f| f.name == "offer").unwrap().body[1..3];
            for (owner, name, position) in [
                ("Empty", "offer", 1),
                ("Current", "offer", 3),
                ("Spawn", "offer", 3),
                ("Observe", "offer", 3),
                ("Leader", "lone", 1),
                ("Leader", "fixed", 1),
                ("Leader", "ranged", 1),
                ("Member", "assist", 1),
                ("Member", "offer", 1),
                ("Member", "optional", 1),
                ("Member", "mixed", 3),
            ] {
                let (_, entry) =
                    model.entries_in_app_order().find(|(actor, entry)| actor.name == owner && entry.source().name == name).unwrap();
                if matches!(owner, "Empty" | "Current") {
                    assert_eq!(model.physical_fields(entry.id.actor)?, 0, "{owner} must exercise the empty layout");
                }
                if matches!(owner, "Spawn" | "Observe") {
                    // These entries can acquire generated fields. Exercise the
                    // source output clause by giving the classifier an empty layout.
                    let policy = leader::policy(
                        &Reader::default(),
                        entry.source(),
                        entry,
                        model.entries(entry.id.actor)?,
                        leader::Layout { leads_delegate: false, physical_fields: 0 },
                        model.authored(entry).unwrap(),
                    );
                    assert!(matches!(policy, Some(leader::Prelude::GuardedSelector)), "{owner}::{name}");
                }
                let contract = compiled.contract(entry.id.actor)?;
                let mut target = contract.functions.iter().find(|f| f.name == name).unwrap().clone();
                assert_eq!(end(&model, entry, &target), Some(position), "{owner}::{name}");
                if position == 1 {
                    target.body.splice(1..1, guard.iter().cloned());
                } else {
                    target.body.drain(1..3);
                }
                assert_eq!(end(&model, entry, &target), None, "accepted modified {owner}::{name}");
            }
            Ok(())
        })
        .unwrap();
}
