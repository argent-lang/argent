use super::super::prefix::{AppFacts, entry_end};
use super::{AppCompilationContext, CompiledActors, FunctionAst, SourceSet, default_route_planner, parse_contract_ast};

fn assert_positions(source: &str, actor: &str, entries: &[(&str, &str)]) {
    let sources = SourceSet::discover_inline("prefix.ag".into(), source.to_owned()).unwrap();
    sources
        .with_resolved(|program| {
            let model = AppCompilationContext::from_resolved(&program, None, &Default::default(), &default_route_planner)?;
            let compiled = CompiledActors::from_model(&model)?;
            let id = model.types.names[actor];
            let retained = compiled.contract(id)?;
            let text = compiled.format_actor(id)?;
            let parsed = parse_contract_ast(&text).unwrap();
            let app = AppFacts::new(&model)?;
            let facts = app.actor(&model, id, &parsed)?;
            let unrelated = parse_contract_ast("contract Probe() { entry run() { require(true); } }").unwrap();
            let gap = &unrelated.functions[0].body[0];
            for &(name, marker) in entries {
                let entry = model.actor_models[&id].entries().find(|entry| entry.source().name == name).unwrap();
                let find = |contract: &silverscript_lang::ast::ContractAst<'_>| {
                    contract.functions.iter().position(|func| func.entrypoint && func.name == name).unwrap()
                };
                let target = &parsed.functions[find(&parsed)];
                let original = &retained.functions[find(retained)];
                let check = |target: &FunctionAst<'_>| entry_end(&model, entry, target, &parsed, &facts);
                let expected = target.body.iter().position(|stmt| stmt.span().as_str().trim() == marker).unwrap();
                assert!(expected > 0, "{actor}::{name} should exercise a nonempty prefix");
                assert_eq!(check(target)?, expected, "{actor}::{name}");
                assert_eq!(entry_end(&model, entry, original, retained, &facts)?, expected, "{actor}::{name}");

                for index in 0..expected {
                    let mut missing = target.clone();
                    missing.body.remove(index);
                    assert!(check(&missing).is_err(), "{actor}::{name} accepted deletion at {index}");
                    let mut interrupted = target.clone();
                    interrupted.body.insert(index, gap.clone());
                    assert!(check(&interrupted).is_err(), "{actor}::{name} accepted insertion at {index}");
                    if index + 1 < expected {
                        let mut reordered = target.clone();
                        reordered.body.swap(index, index + 1);
                        assert!(check(&reordered).is_err(), "{actor}::{name} accepted adjacent swap at {index}");
                    }
                }

                let mut prefix_only = target.clone();
                prefix_only.body.truncate(expected);
                assert_eq!(check(&prefix_only)?, expected, "{actor}::{name}");
            }
            Ok(())
        })
        .unwrap();
}

#[test]
fn entry_prefix_is_contiguous_through_dispatch_inputs_observations_expansion_outputs_and_spawn() {
    let source = r#"
        interface Check { fn verify(int value) -> bool; }
        state Backing { virtual payload; int age; }
        state Payload { int amount; }
        state Expanded expands Backing { payload: Payload; }
        state ItemState { int amount; }

        actor A owns Expanded implements Check {
            entry run(cov_id remote_id)
            consumes { older: A, }
            observes remote by remote_id { inputs { peer: Item, } }
            spawns batch by batch_id { outputs { child: Item, } }
            emits next: A {
                require(age > 123);
                serve Check::verify as |value| => value >= age;
                require(remote.inputs.peer.amount >= 0);
                unrestricted(batch.outputs.child.value);
                require batch.outputs become { child <- Item(ItemState { amount: payload.amount }), };
                unrestricted(next.value);
                become next <- self;
            }
            entry guarded() emits none {
                require(age > 456);
                serve Check::verify as |value| => value >= age;
            }
        }
        actor Item owns ItemState { entry inspect() emits none { require(amount >= 0); } }
        app Test { actor A; actor Item; }
    "#;
    assert_positions(source, "A", &[("run", "require(age > 123);"), ("guarded", "require(age > 456);")]);
}

#[test]
fn entry_prefix_consumes_opened_route_templates_without_dispatch() {
    let source = include_str!("../../../../../../examples/route_state_bodies.ag");
    assert_positions(source, "Archive", &[("reopen_as_pawn", "BoardState next_board = BoardState {ply: final_ply + 1};")]);
}
