use std::path::PathBuf;

use super::{Cardinality, CardinalityBound, EmitSpec, TypeRef};
use crate::compiler::loader::SourceSet;

fn parse_module(path: PathBuf, source: String) -> crate::error::Result<super::Module> {
    let sources = SourceSet::discover_inline(path, source)?;
    let program = sources.parse_modules()?;
    Ok(program.modules.into_iter().next().expect("inline source has a root module").legacy)
}

#[test]
fn parses_type_first_function_entry_and_delegate_parameters() {
    let module = parse_module(
        PathBuf::from("params.ag"),
        r#"
            state State {
                int value;
            }

            fn helper(byte[32] owner, int amount,) -> int {
                return amount;
            }

            actor Actor owns State {
                entry update(int amount, actor_type<State> target,) emits none {}
                delegate verify(sig owner_sig,) consumes {
                    leader: Actor,
                } {}
            }
            "#
        .to_string(),
    )
    .expect("type-first parameters parse");

    assert_eq!(module.functions[0].params[0].name, "owner");
    assert_eq!(module.functions[0].params[0].ty, TypeRef::array("byte", 32));
    assert_eq!(module.functions[0].params[1].name, "amount");
    assert_eq!(module.functions[0].params[1].ty, TypeRef::new("int"));
    assert_eq!(module.functions[0].return_ty, Some(TypeRef::new("int")));

    let actor = &module.actors[0];
    assert_eq!(actor.entries[0].params[0].name, "amount");
    assert_eq!(actor.entries[0].params[0].ty, TypeRef::new("int"));
    assert_eq!(actor.entries[0].params[1].name, "target");
    assert_eq!(actor.entries[0].params[1].ty, TypeRef::actor_type("State"));
    assert_eq!(actor.entries[1].params[0].name, "owner_sig");
    assert_eq!(actor.entries[1].params[0].ty, TypeRef::new("sig"));
}

#[test]
fn parses_helper_functions_without_return_types() {
    let module = parse_module(
        PathBuf::from("helpers.ag"),
        r#"
            fn authorize(int value) {
                require(value > 0);
            }

            fn identity(int value) -> int {
                return value;
            }
            "#
        .to_string(),
    )
    .expect("void and value-returning helpers parse");

    assert_eq!(module.functions[0].return_ty, None);
    assert_eq!(module.functions[1].return_ty, Some(TypeRef::new("int")));
}

#[test]
fn parses_actor_functions_separately_from_global_functions_and_entries() {
    let module = parse_module(
        PathBuf::from("actor-functions.ag"),
        r#"
            state CounterState {
                int count;
            }

            fn global_double(int value) -> int {
                return value * 2;
            }

            actor Counter owns CounterState {
                fn current() -> int {
                    return count;
                }

                entry inspect() emits none {
                    require(current() >= 0);
                }

                fn authorize(int value) {
                    require(value >= count);
                }
            }
            "#
        .to_string(),
    )
    .expect("actor functions parse alongside entries");

    assert_eq!(module.functions.len(), 1);
    assert_eq!(module.functions[0].name, "global_double");

    let actor = &module.actors[0];
    assert_eq!(actor.functions.len(), 2);
    assert_eq!(actor.functions[0].name, "current");
    assert_eq!(actor.functions[0].return_ty, Some(TypeRef::new("int")));
    assert_eq!(actor.functions[1].name, "authorize");
    assert_eq!(actor.functions[1].return_ty, None);
    assert_eq!(actor.entries.len(), 1);
    assert_eq!(actor.entries[0].name, "inspect");
}

#[test]
fn rejects_name_first_parameters() {
    let err = parse_module(PathBuf::from("params.ag"), "fn helper(amount: int) -> int { return amount; }".to_string())
        .expect_err("name-first parameters must not parse");

    assert!(err.to_string().contains("expected `:`, found identifier `int`"), "unexpected error: {err}");
}

#[test]
fn reports_path_line_and_column_for_parse_errors() {
    let err = parse_module(PathBuf::from("event.ag"), "state Event {\n    int remaining;\n}\n\n/\n".to_string())
        .expect_err("stray slash must not parse");

    assert_eq!(err.to_string(), "event.ag:5:1: expected top-level declaration, found `/`");
    assert_eq!(err.location.expect("source location").byte_offset, 36);
}

#[test]
fn reports_path_line_and_column_for_lexer_errors() {
    let err =
        parse_module(PathBuf::from("event.ag"), "state Event {}\n@\n".to_string()).expect_err("unsupported character must not lex");

    assert_eq!(err.to_string(), "event.ag:2:1: unexpected character `@`");
}

#[test]
fn parses_comma_separated_role_and_route_bindings() {
    let module = parse_module(
        PathBuf::from("bindings.ag"),
        r#"
            state State {
                int value;
            }

            actor Actor owns State {
                entry update()
                observes remote by remote_id {
                    inputs {
                        input: actor_type<State> as observed_actor,
                    }
                    outputs {
                        output: observed_actor
                    }
                }
                spawns child by child_id {
                    outputs {
                        first: Actor,
                        second: observed_actor
                    }
                }
                consumes {
                    peer: Actor,
                    other: Actor
                }
                emits {
                    first: Actor,
                    second: Actor
                } {
                    become {
                        first <- self,
                        second <- self
                    };
                }
            }
            "#
        .to_string(),
    )
    .expect("comma-separated bindings parse");

    let entry = &module.actors[0].entries[0];
    assert_eq!(entry.observes[0].inputs.len(), 1);
    assert_eq!(entry.observes[0].outputs.len(), 1);
    assert_eq!(entry.spawns[0].outputs.len(), 2);
    assert_eq!(entry.consumes.len(), 2);
    assert!(matches!(&entry.emits, EmitSpec::Outputs(outputs) if outputs.len() == 2));
    assert_eq!(entry.routes.len(), 2);
}

#[test]
fn parses_cardinality_for_every_clause_item() {
    let module = parse_module(
        PathBuf::from("ranges.ag"),
        r#"
            const int MIN = 0;
            const int MAX = 3;

            state State {}

            actor Actor owns State {
                entry update()
                observes remote by remote_id {
                    inputs {
                        prior: actor_type<State> as observed_actor[MIN..=MAX],
                    }
                    outputs {
                        next: observed_actor[1..=3],
                    }
                }
                spawns batch by batch_id {
                    outputs {
                        children: ChildApp::Child[0..=MAX],
                        selected: ActorKind[index],
                    }
                }
                consumes {
                    accounts: Actor[0..=2],
                }
                emits next: Actor[1..=MAX] {}
            }
            "#
        .to_string(),
    )
    .expect("clause ranges parse");

    let entry = &module.actors[0].entries[0];
    assert_eq!(
        entry.observes[0].inputs[0].cardinality,
        Cardinality::Range {
            minimum: CardinalityBound::Const("MIN".to_string()),
            maximum: CardinalityBound::Const("MAX".to_string()),
        }
    );
    assert_eq!(
        entry.observes[0].outputs[0].cardinality,
        Cardinality::Range { minimum: CardinalityBound::Literal(1), maximum: CardinalityBound::Literal(3) }
    );
    assert_eq!(
        entry.spawns[0].outputs[0].cardinality,
        Cardinality::Range { minimum: CardinalityBound::Literal(0), maximum: CardinalityBound::Const("MAX".to_string()) }
    );
    assert_eq!(entry.spawns[0].outputs[0].actor, "ChildApp::Child");
    assert_eq!(entry.spawns[0].outputs[1].actor, "ActorKind[index]");
    assert_eq!(entry.spawns[0].outputs[1].cardinality, Cardinality::One);
    assert_eq!(
        entry.consumes[0].cardinality,
        Cardinality::Range { minimum: CardinalityBound::Literal(0), maximum: CardinalityBound::Literal(2) }
    );
    let EmitSpec::Outputs(outputs) = &entry.emits else {
        panic!("range output remains a named emit output");
    };
    assert_eq!(
        outputs[0].cardinality,
        Cardinality::Range { minimum: CardinalityBound::Literal(1), maximum: CardinalityBound::Const("MAX".to_string()) }
    );
}

#[test]
fn rejects_malformed_cardinality_after_actor_target_expressions() {
    let err = parse_module(
        PathBuf::from("ranges.ag"),
        r#"
            state State {}

            actor Actor owns State {
                entry update()
                spawns batch by batch_id {
                    outputs {
                        children: ChildApp::Child[1..3],
                    }
                }
                emits none {}
            }
            "#
        .to_string(),
    )
    .expect_err("range bounds require an inclusive upper-bound marker");

    assert!(err.to_string().contains("expected `=`"), "unexpected error: {err}");
}

#[test]
fn parses_named_single_output_shorthand() {
    let module = parse_module(
        PathBuf::from("single-output.ag"),
        r#"
            state State {}

            actor Actor owns State {
                entry update() emits result: Actor {
                    become result <- self;
                }
            }
            "#
        .to_string(),
    )
    .expect("named single-output shorthand parses");

    let entry = &module.actors[0].entries[0];
    let EmitSpec::Outputs(outputs) = &entry.emits else {
        panic!("single-output shorthand normalizes to named outputs");
    };
    assert_eq!(outputs.len(), 1);
    assert_eq!(outputs[0].name, "result");
    assert_eq!(outputs[0].actors, ["Actor"]);
    assert_eq!(outputs[0].auth_index, 0);
    assert_eq!(entry.routes[0].output, "result");
}

#[test]
fn allows_one_as_named_single_output_handle() {
    let module = parse_module(
        PathBuf::from("single-output.ag"),
        r#"
            state State {}

            actor Actor owns State {
                entry update() emits one: Actor {
                    become one <- self;
                }
            }
            "#
        .to_string(),
    )
    .expect("`one` is an ordinary named output handle");

    let EmitSpec::Outputs(outputs) = &module.actors[0].entries[0].emits else {
        panic!("single-output shorthand normalizes to named outputs");
    };
    assert_eq!(outputs[0].name, "one");
    assert_eq!(module.actors[0].entries[0].routes[0].output, "one");
}

#[test]
fn rejects_removed_emits_one_syntax() {
    let err = parse_module(
        PathBuf::from("single-output.ag"),
        r#"
            state State {}

            actor Actor owns State {
                entry update() emits one Actor {
                    become Actor(next);
                }
            }
            "#
        .to_string(),
    )
    .expect_err("removed emits-one syntax must not parse");

    assert!(err.to_string().contains("`emits one Type` has been removed"), "unexpected error: {err}");
}

#[test]
fn rejects_semicolons_in_role_binding_lists() {
    for source in [
        r#"
                state State {}
                actor Actor owns State {
                    entry update() consumes { peer: Actor; } emits none {}
                }
            "#,
        r#"
                state State {}
                actor Actor owns State {
                    entry update() emits { next: Actor; } {}
                }
            "#,
        r#"
                state State {}
                actor Actor owns State {
                    entry update()
                    spawns child by child_id { outputs { next: Actor; } }
                    emits none {}
                }
            "#,
        r#"
                state State {}
                actor Actor owns State {
                    entry update()
                    observes remote by remote_id { inputs { peer: Actor; } }
                    emits none {}
                }
            "#,
    ] {
        let err = parse_module(PathBuf::from("bindings.ag"), source.to_string())
            .expect_err("semicolon-separated role bindings must not parse");
        assert!(err.to_string().contains("expected `,` or `}`"), "unexpected error: {err}");
    }
}

#[test]
fn parses_unbraced_singleton_and_ranged_consumes_shorthand() {
    let source = r#"
        const int MAX = 2;

        state S {
            int val;
        }

        actor Leader owns S {
            entry pair() consumes peer: Member emits next: Leader {
                require(next.value == self.value);
                S out = { val: val + peer.val };
                become next <- Leader(out);
            }

            entry batch() consumes peers: Member[0..=MAX] emits next: Leader {
                require(next.value == self.value);
                become next <- self;
            }
        }

        actor Member owns S {
            delegate approve() consumes leader: Leader {
                require(leader.val >= 0);
            }
        }

        app ShorthandConsumes {
            actor Leader;
            actor Member;
        }
    "#;
    let module = parse_module(PathBuf::from("consumes-shorthand.ag"), source.to_string()).expect("unbraced consumes parses");
    let leader = &module.actors[0];
    assert_eq!(leader.entries[0].consumes.len(), 1);
    assert_eq!(leader.entries[0].consumes[0].name, "peer");
    assert_eq!(leader.entries[0].consumes[0].actor, "Member");
    assert_eq!(leader.entries[0].consumes[0].cardinality, Cardinality::One);

    assert_eq!(leader.entries[1].consumes.len(), 1);
    assert_eq!(leader.entries[1].consumes[0].name, "peers");
    assert_eq!(leader.entries[1].consumes[0].actor, "Member");
    assert_eq!(
        leader.entries[1].consumes[0].cardinality,
        Cardinality::Range { minimum: CardinalityBound::Literal(0), maximum: CardinalityBound::Const("MAX".to_string()) }
    );

    let member = &module.actors[1];
    assert_eq!(member.entries[0].consumes.len(), 1);
    assert_eq!(member.entries[0].consumes[0].name, "leader");
    assert_eq!(member.entries[0].consumes[0].actor, "Leader");
    assert_eq!(member.entries[0].consumes[0].cardinality, Cardinality::One);

    let braced = source
        .replace("consumes peer: Member", "consumes { peer: Member, }")
        .replace("consumes peers: Member[0..=MAX]", "consumes { peers: Member[0..=MAX], }")
        .replace("consumes leader: Leader", "consumes { leader: Leader, }");
    let unbraced_artifact = crate::compile_inline("unbraced.ag", source).expect("unbraced compiles");
    let braced_artifact = crate::compile_inline("braced.ag", braced).expect("braced compiles");
    assert_eq!(unbraced_artifact.id, braced_artifact.id, "unbraced consumes must lower identically to braced consumes");
}
