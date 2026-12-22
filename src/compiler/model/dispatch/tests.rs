use std::fs;

use crate::{ArgentError, build_file, compile_inline};

fn assert_source_error(error: ArgentError, message: &str) {
    assert!(error.message.contains(message), "expected {message:?}, got {error}");
    assert!(error.location.is_some(), "{error}");
}

#[test]
fn aliased_methods_keep_distinct_source_types_with_one_wire_schema() {
    use crate::artifact::dispatch::{DispatchBus, DispatchType};

    let directory = tempfile::tempdir().unwrap();
    for (module, field) in [("left.ag", "fee"), ("right.ag", "charge")] {
        fs::write(
            directory.path().join(module),
            format!(
                "state Reply {{ int {field}; }} interface Gate {{ fn quote(int x) -> Reply; }} fn normalize(int x) -> int {{ return x + 1; }}"
            ),
        )
        .unwrap();
    }
    let root = directory.path().join("root.ag");
    let out = directory.path().join("out");
    let source = r#"
        import "left.ag" as left;
        import "right.ag" as right;
        state Gate { cov_id peer; }
        actor Provider owns Gate implements left::Gate, right::Gate {
            entry answer() emits none {
                serve left::Gate::quote as |x| => left::Reply { fee: x };
            }
            entry answer_right() emits none {
                serve right::Gate::quote as |x| => right::Reply { charge: x };
            }
        }
        actor Caller owns Gate {
            entry read(bool run) emits none {
                left::Reply a = left::Gate::quote(self.peer, left::normalize(0));
                right::Reply b = right::Gate::quote(self.peer, 1);
                a = left::Gate::quote(self.peer, 2);
                if (run) { require(a.fee == b.charge); }
            }
        }
    "#;
    fs::write(&root, source).unwrap();
    let artifact = build_file(&root, &out).expect("qualified calls compile against their own return types");
    assert!(artifact.argent.states.contains_key("Gate"));
    let [method] = artifact.argent.dispatch_methods.as_slice() else { panic!("expected one method table entry for both aliases") };
    assert_eq!(method.interface, "Gate");
    let layout = method.layout().unwrap();
    let provider = artifact.actor("Provider").unwrap();
    for (entry, field) in [("answer", "fee"), ("answer_right", "charge")] {
        let Some(DispatchBus::Serve { method }) = &provider.entries[entry].dispatch_bus else {
            panic!("{entry} should have a serving schema");
        };
        let DispatchType::Struct { fields } = &method.result else { panic!("{entry} should return a record") };
        let [result_field] = fields.as_slice() else { panic!("{entry} should return one field") };
        assert_eq!(result_field.name, field);
        assert_eq!(method.layout().unwrap(), layout);

        let mut with_representative = artifact.clone();
        with_representative.argent.dispatch_methods[0] = method.clone();
        with_representative.id = with_representative.computed_id_hex().unwrap();
        with_representative.check_consistency().unwrap();
    }

    for (from, to, message) in [
        ("left::Reply a = left::Gate::quote", "right::Reply a = left::Gate::quote", "expects `right::Reply`, got `left::Reply`"),
        ("a = left::Gate::quote(self.peer, 2)", "a = right::Gate::quote(self.peer, 2)", "expects `left::Reply`, got `right::Reply`"),
        ("as |x| => left::Reply { fee: x }", "as || => left::Reply { fee: 0 }", "serve `left::Gate::quote` expects 1 binders"),
    ] {
        fs::write(&root, source.replace(from, to)).unwrap();
        assert_source_error(build_file(&root, &out).unwrap_err(), message);
    }
}

#[test]
fn dispatch_checks_the_declared_type_on_reassignment() {
    let source = r#"
        interface Quote { fn digest() -> byte[32]; }
        state S { cov_id target; }
        actor Caller owns S {
            entry read() emits none {
                cov_id value = target;
                value = Quote::digest(target);
                require(value == target);
            }
        }
    "#;
    let error = compile_inline("dispatch-assignment.ag", source).unwrap_err();
    assert_source_error(error, "dispatch result binding expects `cov_id`, got `byte[32]`");
}

#[test]
fn dispatch_checks_covenant_id_and_value_of_input_references() {
    for (clause, input) in [
        ("consumes { peer: Peer }", "peer"),
        ("consumes { peers: Peer[1..=2] }", "peers[0]"),
        ("observes remote by self.target { inputs { peer: Peer } }", "remote.inputs.peer"),
        ("observes remote by self.target { inputs { peers: Peer[1..=2] } }", "remote.inputs.peers[0]"),
    ] {
        let source = format!(
            "interface Quote {{ fn check(int amount) -> bool; }}
            state S {{ cov_id target; }}
            actor Peer owns S {{ entry keep() emits none {{}} }}
            actor Caller owns S {{
                entry read() {clause} emits none {{
                    require(Quote::check({input}.cov_id, {input}.value));
                }}
            }}"
        );
        let compile = |source| compile_inline("dispatch-input-members.ag", source);
        compile(source.clone()).unwrap_or_else(|error| panic!("{input} did not compile: {error}"));

        let invalid_id = source.replace(&format!("{input}.cov_id,"), &format!("{input}.value,"));
        assert_source_error(compile(invalid_id).unwrap_err(), "dispatch covenant ID argument expects `cov_id`, got `int`");

        let invalid_amount = source.replace(&format!(", {input}.value"), &format!(", {input}.cov_id"));
        assert_source_error(compile(invalid_amount).unwrap_err(), "dispatch argument 2 expects `int`, got `cov_id`");
    }
}

#[test]
fn spawn_covenant_binding_has_covenant_id_type() {
    let source = r#"
        interface Quote { fn check(int amount) -> bool; }
        state S { int amount; }
        actor Child owns S { entry keep() emits none {} }
        actor Caller owns S {
            entry create() spawns children by child_id { outputs { child: Child } } emits none {
                require(Quote::check(child_id, amount));
                unrestricted(children.outputs.child.value);
                require children.outputs become { child <- Child(S { amount: amount }) };
            }
        }
    "#;
    compile_inline("dispatch-spawn-id.ag", source).expect("a spawn binding has covenant ID type");
    let error =
        compile_inline("dispatch-spawn-id.ag", source.replace("check(child_id, amount)", "check(child_id, child_id)")).unwrap_err();
    assert_source_error(error, "dispatch argument 2 expects `int`, got `cov_id`");
}

#[test]
fn dispatch_arguments_and_serve_results_require_named_struct_literals() {
    let source = r#"
        state Detail { int amount; }
        state Reply { Detail detail; }
        interface Quote { fn get(Reply request) -> Reply; }
        state S { cov_id target; }
        actor Provider owns S implements Quote {
            entry answer() emits none {
                serve Quote::get as |request| => Reply { detail: Detail { amount: request.detail.amount } };
            }
        }
        actor Caller owns S {
            entry read() emits none {
                Reply saved = { detail: Detail { amount: 1 } };
                Reply result = Quote::get(target, Reply { detail: Detail { amount: 2 } });
                require(result.detail.amount >= saved.detail.amount);
            }
        }
    "#;
    let compile = |source| compile_inline("dispatch-struct-literals.ag", source);
    compile(source.to_string()).expect("named dispatch literals and unrelated anonymous initializers compile");
    for (from, to, context) in [
        ("target, Reply {", "target, {", "dispatch argument 2"),
        ("detail: Detail { amount: 2 }", "detail: { amount: 2 }", "dispatch argument 2"),
        ("=> Reply {", "=> {", "serve result"),
        ("detail: Detail { amount: request", "detail: { amount: request", "serve result"),
    ] {
        let error = compile(source.replace(from, to)).unwrap_err();
        assert_source_error(error, &format!("{context} requires an explicitly named struct literal"));
    }
}

#[test]
fn dispatch_result_must_be_bound_before_struct_destructuring() {
    let error = compile_inline(
        "dispatch-destructure.ag",
        r#"
            state Reply { int fee; }
            interface Quote { fn get() -> Reply; }
            state S { cov_id peer; }
            actor Caller owns S {
                entry read() emits none {
                    Reply { fee: int amount } = Quote::get(peer);
                    require(amount > 0);
                }
            }
        "#,
    )
    .unwrap_err();
    assert!(error.message.contains("bind the dispatch result to a local before destructuring"), "{error}");
    assert!(error.location.is_some());
}

#[test]
fn legacy_dot_dispatch_in_constants_has_a_source_diagnostic() {
    for expression in ["Gate.open", "Gate.open(1)"] {
        let error = compile_inline(
            "dispatch-constant.ag",
            format!("interface Gate {{ fn open() -> bool; }} const bool result = {expression};"),
        )
        .unwrap_err();
        assert!(error.message.contains("inside an entry body") || error.message.contains("inside entry bodies"), "{error}");
        assert!(error.location.is_some());
    }
}

#[test]
fn dispatch_calls_are_rejected_in_entry_clauses() {
    let error = compile_inline(
        "dispatch-observe-clause.ag",
        r#"
            interface Gate { fn open() -> bool; }
            state S { cov_id peer; }
            actor Caller owns S {
                entry read() observes remote by Gate::open(peer) { inputs { other: Caller } } emits none {}
            }
        "#,
    )
    .unwrap_err();
    assert!(error.message.contains("dispatch call `Gate::open` is only allowed inside an entry body"), "{error}");
    assert!(error.location.is_some());
}
