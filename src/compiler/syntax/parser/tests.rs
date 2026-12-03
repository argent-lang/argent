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

#[test]
fn parenthesized_return_expr_and_compound_timelock_require_parse_cleanly() {
    let return_source = r#"
        fn ratio(int a, int b, int c) -> int {
            return (a * b) / c;
        }
        state S { int x; }
        actor A owns S {
            entry go() emits none {
                int r = ratio(2, 6, 3);
                require(r == 4);
            }
        }
        app RetExpr { actor A; }
    "#;
    crate::compile_inline("return-paren-expr.ag", return_source).expect("return (a * b) / c must compile");

    let tuple_return_source = r#"
        fn pair(int a, int b) -> int {
            return (a + 1, b + 2);
        }
    "#;
    let tuple_sources =
        SourceSet::discover_inline(PathBuf::from("tuple-return.ag"), tuple_return_source.to_string()).expect("tuple return discovers");
    let tuple_program = tuple_sources.parse_modules().expect("parenthesized tuple return still parses");
    let tuple_body = tuple_program.modules[0].function_bodies.values().next().expect("function body indexed");
    assert!(matches!(&tuple_body[0], silverscript_lang::ast::Statement::Return { exprs, .. } if exprs.len() == 2));

    let timelock_source = r#"
        state Clock { temporal time; }
        state S { temporal deadline; bool flag; }
        actor A owns S {
            entry check(Clock tx) emits none {
                require(tx.time >= deadline);
                require((tx.time) >= deadline);
                require(tx.time >= deadline && flag);
                require(this.ageDaa >= 10);
                require(tx.daa >= 100);
            }
        }
        app Timelock { actor A; }
    "#;
    let sources = SourceSet::discover_inline(PathBuf::from("timelock-compound.ag"), timelock_source.to_string())
        .expect("timelock source discovers");
    let program = sources.parse_modules().expect("compound timelock require must parse cleanly");
    let parsed = program.modules.first().expect("root module exists");
    let actor = parsed.legacy.actors.first().expect("actor exists");
    assert_eq!(actor.entries.len(), 1);
    let body = parsed.entry_bodies.values().next().expect("entry body indexed");
    assert_eq!(body.len(), 5);
    assert!(matches!(
        &body[0],
        crate::compiler::syntax::AuthoredEntryStatement::Sil(stmt) if matches!(stmt.as_ref(), silverscript_lang::ast::Statement::RequireTxTime { .. })
    ));
    assert!(matches!(
        &body[1],
        crate::compiler::syntax::AuthoredEntryStatement::Sil(stmt) if matches!(stmt.as_ref(), silverscript_lang::ast::Statement::Require { .. })
    ));
    assert!(matches!(
        &body[2],
        crate::compiler::syntax::AuthoredEntryStatement::Sil(stmt) if matches!(stmt.as_ref(), silverscript_lang::ast::Statement::Require { .. })
    ));
    assert!(matches!(
        &body[3],
        crate::compiler::syntax::AuthoredEntryStatement::Sil(stmt) if matches!(stmt.as_ref(), silverscript_lang::ast::Statement::RequireAgeDaa { .. })
    ));
    assert!(matches!(
        &body[4],
        crate::compiler::syntax::AuthoredEntryStatement::Sil(stmt) if matches!(stmt.as_ref(), silverscript_lang::ast::Statement::RequireTxDaa { .. })
    ));

    let compound_and = r#"
        state S { temporal deadline; bool flag; }
        actor A owns S {
            entry check() emits none {
                require(tx.time >= deadline && flag);
            }
        }
        app TimelockAnd { actor A; }
    "#;
    let err_and = crate::compile_inline("timelock-and.ag", compound_and)
        .expect_err("compound && timelock require must produce an actionable diagnostic");
    assert!(err_and.to_string().contains("split `&&` checks into separate `require(...)` statements"), "unexpected error: {err_and}");

    for (label, predicate) in [
        ("or", "tx.time >= deadline || flag"),
        ("nested-or-in-and", "(tx.time >= deadline || flag) && flag"),
        ("negated-in-and", "!(tx.time >= deadline) && flag"),
    ] {
        let compound_non_splittable = format!(
            r#"
                state S {{ temporal deadline; bool flag; }}
                actor A owns S {{
                    entry check() emits none {{
                        require({predicate});
                    }}
                }}
                app TimelockNonSplittable {{ actor A; }}
            "#
        );
        let err = crate::compile_inline("timelock-compound-err.ag", compound_non_splittable)
            .expect_err(&format!("{label}: non-splittable timelock must produce a standalone diagnostic"));
        assert!(
            err.to_string().contains("only supported as a standalone `require(tx.time >= ...)` statement"),
            "{label}: unexpected error: {err}"
        );
        assert!(!err.to_string().contains("split `&&`"), "{label}: diagnostic must not suggest splitting: {err}");
    }
}

#[test]
fn rejects_reserved_internal_as_cast_identifiers() {
    let source = r#"
        state S { int x; }
        actor A owns S {
            entry go() emits none {
                int n = __as_cast_int(true);
                require(n == 1);
            }
        }
        app AsCastReserved { actor A; }
    "#;
    let err = parse_module(PathBuf::from("as-cast-reserved.ag"), source.to_string())
        .expect_err("user code must not invoke reserved __as_cast_* prefix");
    assert!(err.to_string().contains("reserved generated namespace `__as_cast_`"), "unexpected error: {err}");
}

#[test]
fn rejects_spaced_multi_char_operators_bare_qualified_statements_and_keeps_empty_hex() {
    for bad_expr in [
        "require(x = = 1);",
        "require(x ! = 1);",
        "require(x < = 1);",
        "require(x > = 1);",
        "require(true & & false);",
        "require(true | | false);",
        "foo::bar;",
    ] {
        let source = format!("state S {{ int x; }} actor A owns S {{ entry go() emits none {{ {bad_expr} }} }} app T {{ actor A; }}");
        parse_module(PathBuf::from("bad-op.ag"), source).expect_err(&format!("parser must reject `{bad_expr}`"));
    }

    let spaced_path =
        "state S { int x; } actor A owns S { entry go() emits none { int y = foo : : bar(); require(y == 0); } } app T { actor A; }";
    parse_module(PathBuf::from("spaced-path.ag"), spaced_path.to_string())
        .expect_err("parser must reject spaced `: :` path separator");

    let spaced_range = "state S { int x; } actor A owns S { entry go() emits { items: A[1 . .= 2], } { require(items[0].value >= 0); } } app T { actor A; }";
    parse_module(PathBuf::from("spaced-range.ag"), spaced_range.to_string())
        .expect_err("parser must reject spaced `. .=` range operator");

    let empty_hex = r#"
        state S { int x; }
        actor A owns S {
            entry go() emits none {
                byte[] empty = byte[](0x);
                require(empty.length == 0);
            }
        }
        app EmptyHex { actor A; }
    "#;
    crate::compile_inline("empty-hex.ag", empty_hex)
        .expect("Silverscript-compatible byte[](0x) empty byte array must remain accepted");
}
