use crate::compile_inline;

fn source(globals: &str, helpers: &str, body: &str) -> String {
    format!(
        r#"
        state Game {{ int n; }}
        actor A owns Game {{ entry check() emits none {{ require(n >= 0); }} }}
        actor B owns Game {{ entry check() emits none {{ require(n > 0); }} }}
        actor enum Move {{ A; B; }}
        const Move SELECTED = Move::B;
        fn enum_value() -> Move {{ return Move::B; }}
        {globals}
        actor Mux owns Game {{
            {helpers}
            entry check(Move selected, actor_type<Game> external) emits none {{ {body} }}
        }}
        app Test {{ actor A; actor B; actor Mux; }}
    "#
    )
}

fn rejects(source: String, expected: &str) {
    let error = compile_inline("actor-value-policy.ag", source).expect_err("actor enum values are not external handles");
    assert!(error.to_string().contains(expected), "{error}");
    assert!(!error.to_string().contains("generated Silverscript"), "Argent must reject before Sil lowering: {error}");
}

#[test]
fn enum_initializers_require_explicit_enum_types_in_each_body_context() {
    for expression in ["Move::B", "Move[0]", "selected", "SELECTED", "enum_value()"] {
        let statement = format!("actor_type<Game> target = {expression}; require(target == external);");
        for context in ["entry", "global", "actor"] {
            let (globals, helpers, body) = match context {
                "global" => (format!("fn invalid(Move selected, actor_type<Game> external) {{ {statement} }}"), String::new(), ""),
                "actor" => (String::new(), format!("fn invalid(Move selected, actor_type<Game> external) {{ {statement} }}"), ""),
                _ => (String::new(), String::new(), statement.as_str()),
            };
            rejects(source(&globals, &helpers, body), "actor_type<State> is an external actor handle, not an actor-enum selector");
        }
    }
    rejects(source("", "", "actor_type<Game> target = Move::B;"), "declare `Move target = Move::B;` instead");
}

#[test]
fn constants_returns_assignments_and_call_arguments_cannot_launder_enums() {
    for expression in ["Move::B", "Move[0]", "SELECTED", "enum_value()"] {
        rejects(
            source(&format!("const actor_type<Game> INVALID = {expression};"), "", ""),
            "actor_type<State> is an external actor handle",
        );
    }
    for expression in ["Move::B", "Move[0]", "selected", "SELECTED", "enum_value()"] {
        for (globals, helpers, body) in [
            (format!("fn invalid(Move selected) -> actor_type<Game> {{ return {expression}; }}"), String::new(), String::new()),
            (String::new(), format!("fn invalid(Move selected) -> actor_type<Game> {{ return {expression}; }}"), String::new()),
            (String::new(), String::new(), format!("external = {expression};")),
            (
                "fn sink(actor_type<Game> handle) { require(handle == handle); }".to_string(),
                String::new(),
                format!("sink({expression});"),
            ),
            (
                String::new(),
                "fn sink(actor_type<Game> handle) { require(handle == handle); }".to_string(),
                format!("sink({expression});"),
            ),
        ] {
            rejects(source(&globals, &helpers, &body), "actor_type<State> is an external actor handle");
        }
    }
    rejects(
        source("fn invalid() -> actor_type<Game> { Move copied = Move::B; return copied; }", "", ""),
        "actor_type<State> is an external actor handle",
    );
    rejects(
        source("", "fn enum_member() -> Move { return Move::B; }", "actor_type<Game> target = enum_member();"),
        "actor_type<State> is an external actor handle",
    );
    rejects(source("", "", "(actor_type<Game> target) = enum_value();"), "actor_type<State> is an external actor handle");
}

#[test]
fn bare_actor_declarations_are_not_handle_values() {
    for (globals, helpers, body) in [
        ("", "", "actor_type<Game> target = B;"),
        ("fn invalid() { actor_type<Game> target = B; }", "", ""),
        ("", "fn invalid() { actor_type<Game> target = B; }", ""),
        ("const actor_type<Game> INVALID = B;", "", ""),
        ("fn invalid() -> actor_type<Game> { return B; }", "", ""),
    ] {
        rejects(source(globals, helpers, body), "in-app actor `B` can only be referenced as a value through an actor enum group");
    }
}

#[test]
fn explicit_enum_declarations_and_returns_still_compile() {
    compile_inline(
        "explicit-enum-values.ag",
        source(
            "fn copy(Move original) -> Move { Move copied = original; return copied; }",
            "fn local_copy(Move original) -> Move { Move copied = original; return copy(copied); }",
            "Move original = Move::B; Move copied = original; require(copied == selected); require(local_copy(selected) == selected); unrestricted(next.value); Game next_state = { n: n + 1 }; become next <- copied(next_state);",
        ).replace("entry check(Move selected, actor_type<Game> external) emits none", "entry check(Move selected, actor_type<Game> external) emits next: Move"),
    )
    .expect("explicit enum values remain in their declared enum domain");
}

#[test]
fn qualified_enum_diagnostics_use_a_source_namespace_path() {
    let temp = tempfile::tempdir().unwrap();
    std::fs::write(
        temp.path().join("library.ag"),
        "state Game { int n; } actor A owns Game { entry check() emits none { require(n >= 0); } } actor B owns Game { entry check() emits none { require(n > 0); } } actor enum Move { A; B; } app RemoteApp { actor A; actor B; }",
    )
    .unwrap();
    for expression in ["lib::Move::B", "lib::Move[0]"] {
        std::fs::write(
            temp.path().join("root.ag"),
            format!(
                r#"
                import "./library.ag" as lib;
                actor Mux owns lib::Game {{ entry check() emits none {{ actor_type<lib::Game> target = {expression}; }} }}
                app Test {{ actor lib::A; actor lib::B; actor Mux; }}
            "#
            ),
        )
        .unwrap();
        let error = crate::build_file(temp.path().join("root.ag"), temp.path().join("out"))
            .expect_err("qualified enum choices are still not exported handles");
        assert!(error.to_string().contains(&format!("declare `lib::Move target = {expression};` instead")), "{error}");
        assert!(!error.to_string().contains("gen__"), "suggestions must remain authored source names: {error}");
    }
    std::fs::write(
        temp.path().join("root.ag"),
        r#"
        import "./library.ag" as lib;
        actor Mux owns lib::Game { entry check() emits none { actor_type<lib::Game> target = lib::RemoteApp::Move[0]; } }
        app Test { actor lib::A; actor lib::B; actor Mux; }
    "#,
    )
    .unwrap();
    let error = crate::build_file(temp.path().join("root.ag"), temp.path().join("out"))
        .expect_err("app-qualified names currently export actors, not enum groups");
    assert!(error.to_string().contains("unresolved qualified reference `lib::RemoteApp::Move`"), "{error}");
    std::fs::write(
        temp.path().join("root.ag"),
        r#"
        import "./library.ag" as lib;
        actor Mux owns lib::Game { entry check() emits none { actor_type<lib::Game> target = lib::B; } }
        app Test { actor lib::A; actor lib::B; actor Mux; }
    "#,
    )
    .unwrap();
    let error =
        crate::build_file(temp.path().join("root.ag"), temp.path().join("out")).expect_err("qualified bare actors are not handles");
    assert!(error.to_string().contains("in-app actor `B` can only be referenced as a value through an actor enum group"), "{error}");
}

#[test]
fn actor_handles_cannot_be_laundered_through_raw_bytes_or_casts() {
    let program = |globals: &str, body: &str| {
        format!(
            r#"
            state StateA {{ int a; }}
            state StateB {{ int b; byte[32] extra; }}
            state BoxA {{ actor_type<StateA> handle; }}
            state BoxRaw {{ byte[32] raw; }}
            state HolderState {{ actor_type<StateA> handle_a; actor_type<StateB> handle_b; byte[32] raw_field; }}
            fn take_bytes(byte[32] raw) {{ require(raw == raw); }}
            fn take_handle_b(actor_type<StateB> handle) {{ require(handle == handle); }}
            fn make_bytes() -> byte[32] {{ return byte[32](0x0000000000000000000000000000000000000000000000000000000000000000); }}
            {globals}
            actor Holder owns HolderState {{
                entry check(bool flag, byte[32] raw_param, BoxA box_a, BoxRaw box_raw) emits none {{ {body} }}
            }}
            app Test {{ actor Holder; }}
            "#
        )
    };
    for (label, globals, body, expected_diag) in [
        ("handle-to-byte32-local", "", "byte[32] raw = handle_a; require(raw == raw);", "cannot initialize `raw`"),
        (
            "byte32-to-handle-local",
            "",
            "actor_type<StateB> forged = raw_param; require(forged == handle_b);",
            "declares actor handle `forged`",
        ),
        (
            "handle-to-byte32-assign",
            "",
            "byte[32] raw = raw_param; raw = handle_a; require(raw == raw);",
            "cannot use `actor_type<StateA>` as `byte[32]`",
        ),
        (
            "byte32-to-handle-assign",
            "",
            "actor_type<StateB> forged = handle_b; forged = raw_param; require(forged == handle_b);",
            "cannot use `byte[32]` as `actor_type<StateB>`",
        ),
        ("handle-to-byte32-arg", "", "take_bytes(handle_a);", "cannot use `actor_type<StateA>` as `byte[32]`"),
        ("byte32-to-handle-arg", "", "take_handle_b(raw_param);", "cannot use `byte[32]` as `actor_type<StateB>`"),
        (
            "handle-to-byte32-return",
            "fn leak(actor_type<StateA> h) -> byte[32] { return h; }",
            "",
            "cannot use `actor_type<StateA>` as `byte[32]`",
        ),
        (
            "byte32-to-handle-return",
            "fn forge(byte[32] r) -> actor_type<StateB> { return r; }",
            "",
            "cannot use `byte[32]` as `actor_type<StateB>`",
        ),
        (
            "handle-as-cast-to-byte32",
            "",
            "byte[32] raw = handle_a as byte[32]; require(raw == raw);",
            "cannot use `actor_type<StateA>` as `byte[32]`",
        ),
        (
            "handle-unwrap-cannot-rewrap",
            "",
            "byte[32] raw = byte[32](handle_a); actor_type<StateB> forged = raw; require(forged == handle_b);",
            "declares actor handle `forged`",
        ),
        (
            "handle-ctor-to-wrong-width",
            "",
            "byte[16] raw = byte[16](handle_a); require(raw == raw);",
            "cannot use `actor_type<StateA>` as `byte[16]`",
        ),
        ("handle-ctor-to-int", "", "int n = int(handle_a); require(n >= 0);", "cannot use `actor_type<StateA>` as `int`"),
        (
            "byte32-ctor-to-handle",
            "",
            "actor_type<StateB> forged = byte[32](raw_param); require(forged == handle_b);",
            "declares actor handle `forged`",
        ),
        (
            "handle-ctor-directly-to-other-handle",
            "",
            "actor_type<StateB> forged = byte[32](handle_a); require(forged == handle_b);",
            "declares actor handle `forged`",
        ),
        (
            "blake2b-to-handle",
            "",
            "actor_type<StateB> forged = blake2b(raw_param); require(forged == handle_b);",
            "declares actor handle `forged`",
        ),
        (
            "unmodeled-sil-builtin-to-handle",
            "",
            "actor_type<StateB> forged = OpChainblockSeqCommit(0); require(forged == handle_b);",
            "does not prove `actor_type<StateB>`",
        ),
        (
            "unmodeled-sil-builtin-call-assign",
            "",
            "(actor_type<StateB> forged) = OpChainblockSeqCommit(0); require(forged == handle_b);",
            "does not prove `actor_type<StateB>`",
        ),
        (
            "cov-id-to-handle",
            "",
            "actor_type<StateB> forged = self.cov_id; require(forged == handle_b);",
            "declares actor handle `forged`",
        ),
        (
            "state-self-raw-field-to-handle",
            "",
            "actor_type<StateB> forged = state(self).raw_field; require(forged == handle_b);",
            "declares actor handle `forged`",
        ),
        ("state-self-handle-to-raw", "", "byte[32] raw = state(self).handle_a; require(raw == raw);", "cannot initialize `raw`"),
        (
            "state-self-wrong-handle",
            "",
            "actor_type<StateB> forged = state(self).handle_a; require(forged == handle_b);",
            "declares actor handle `forged`",
        ),
        (
            "state-self-destructure-raw-to-handle",
            "",
            "{ raw_field: actor_type<StateB> forged } = state(self); require(forged == handle_b);",
            "declares actor handle `forged`",
        ),
        (
            "state-self-destructure-handle-to-raw",
            "",
            "{ handle_a: byte[32] raw } = state(self); require(raw == raw);",
            "cannot initialize `raw`",
        ),
        (
            "unresolved-destructure-no-annot-to-handle",
            "",
            "{ raw: actor_type<StateB> forged } = readInputState(0); require(forged == handle_b);",
            "does not prove `actor_type<StateB>`",
        ),
        (
            "unresolved-destructure-with-annot-to-handle",
            "",
            "BoxA { handle: actor_type<StateA> forged } = readInputState(0); require(forged == handle_a);",
            "does not prove `actor_type<StateA>`",
        ),
        (
            "physical-state-destructure-wrong-handle",
            "",
            "State { handle_a: actor_type<StateB> forged } = readInputState(this.activeInputIndex); require(forged == handle_b);",
            "declares actor handle `forged`",
        ),
        (
            "physical-state-destructure-raw-to-handle",
            "",
            "State { raw_field: actor_type<StateB> forged } = readInputState(this.activeInputIndex); require(forged == handle_b);",
            "declares actor handle `forged`",
        ),
        (
            "byte32-array-literal-of-handle",
            "",
            "byte[32][1] arr = byte[32][1] { handle_a }; require(arr[0] == raw_param);",
            "cannot use `actor_type<StateA>` as `byte[32]`",
        ),
        (
            "inline-mixed-handle-array-concat-operator",
            "",
            "require((byte[32][1] { handle_a } + byte[32][1] { handle_b }).length == 2);",
            "cannot concatenate `actor_type<StateA>[1]` and `actor_type<StateB>[1]`",
        ),
        (
            "inline-handle-and-raw-array-concat-operator",
            "",
            "require((byte[32][1] { handle_a } + byte[32][1] { raw_param }).length == 2);",
            "cannot concatenate `actor_type<StateA>[1]` and `byte[32][1]`",
        ),
        (
            "handle-and-heterogeneous-inline-array-concat-operator",
            "",
            "actor_type<StateA>[1] a = byte[32][1] { handle_a }; require((a + byte[32][2] { handle_a, handle_b }).length == 3);",
            "cannot concatenate `actor_type<StateA>[1]` and `byte[32][2]`",
        ),
        (
            "handle-array-literal-of-raw",
            "",
            "actor_type<StateB>[1] arr = byte[32][1] { raw_param }; require(arr[0] == handle_b);",
            "cannot use `byte[32]` as `actor_type<StateB>`",
        ),
        (
            "mixed-handle-array-concat-operator",
            "",
            "actor_type<StateA>[1] a = byte[32][1] { handle_a }; actor_type<StateB>[1] b = byte[32][1] { handle_b }; require((a + b).length == 2);",
            "cannot concatenate `actor_type<StateA>[1]` and `actor_type<StateB>[1]`",
        ),
        (
            "handle-and-raw-array-concat-operator",
            "",
            "actor_type<StateA>[1] a = byte[32][1] { handle_a }; byte[32][1] r = byte[32][1] { raw_param }; require((a + r).length == 2);",
            "cannot concatenate `actor_type<StateA>[1]` and `byte[32][1]`",
        ),
        (
            "scalar-handle-byte-concat-operator",
            "",
            "byte[] joined = handle_a + raw_param; require(joined.length == 64);",
            "cannot concatenate `actor_type<StateA>` and `byte[32]`",
        ),
        (
            "struct-literal-handle-in-raw",
            "",
            "BoxRaw b = { raw: handle_a }; require(b.raw == raw_param);",
            "cannot use `actor_type<StateA>` as `byte[32]`",
        ),
        (
            "struct-literal-raw-in-handle",
            "",
            "BoxA b = { handle: raw_param }; require(b.handle == handle_a);",
            "cannot use `byte[32]` as `actor_type<StateA>`",
        ),
        (
            "destructure-handle-into-raw",
            "",
            "BoxA { handle: byte[32] raw } = box_a; require(raw == raw_param);",
            "cannot initialize `raw`",
        ),
        (
            "destructure-raw-into-handle",
            "",
            "BoxRaw { raw: actor_type<StateB> forged } = box_raw; require(forged == handle_b);",
            "declares actor handle `forged`",
        ),
        (
            "call-assign-raw-into-handle",
            "",
            "(actor_type<StateB> forged) = make_bytes(); require(forged == handle_b);",
            "declares actor handle `forged`",
        ),
        (
            "scalar-handle-split-tuple",
            "",
            "(byte[] left, byte[] right) = handle_a.split(16); require(left == right);",
            "cannot use `split` on scalar `actor_type<StateA>`",
        ),
        (
            "scalar-handle-split-proj",
            "",
            "byte[] left = handle_a.split(16).0; require(left == left);",
            "cannot use `split` on scalar `actor_type<StateA>`",
        ),
        (
            "scalar-handle-slice",
            "",
            "byte[] sub = handle_a.slice(0, 16); require(sub == sub);",
            "cannot use `slice` on scalar `actor_type<StateA>`",
        ),
        ("scalar-handle-index", "", "byte b = handle_a[0]; require(b == b);", "cannot use `index` on scalar `actor_type<StateA>`"),
        (
            "scalar-handle-length",
            "",
            "int len = handle_a.length; require(len == 32);",
            "cannot use `length` on scalar `actor_type<StateA>`",
        ),
    ] {
        let error = compile_inline("handle-launder.ag", program(globals, body))
            .expect_err(&format!("{label} must be rejected by ActorValuePolicy"));
        let message = error.to_string();
        assert!(message.contains(expected_diag), "{label}: expected `{expected_diag}` in `{message}`");
        assert!(!message.contains("generated Silverscript"), "{label}: {message}");
    }
}

#[test]
fn actor_enums_enforce_nominal_identity_and_reject_raw_integers() {
    let program = |globals: &str, body: &str| {
        format!(
            r#"
            state S {{ int x; }}
            actor A1 owns S {{ entry done() emits none {{ require(x >= 1); }} }}
            actor A2 owns S {{ entry done() emits none {{ require(x >= 2); }} }}
            actor B1 owns S {{ entry done() emits none {{ require(x >= 3); }} }}
            actor B2 owns S {{ entry done() emits none {{ require(x >= 4); }} }}
            actor enum EnumA {{ A1; A2; }}
            actor enum EnumB {{ B1; B2; }}
            fn take_a(EnumA a) {{ require(a == a); }}
            fn take_int(int n) {{ require(n >= 0); }}
            fn get_b() -> EnumB {{ return EnumB::B2; }}
            {globals}
            actor Hub owns S {{
                entry check(bool flag, int raw, EnumA param_a, EnumB param_b) emits next: EnumA {{
                    {body}
                    require(next.value == self.value);
                    S out = {{ x: x + 1 }};
                    become next <- param_a(out);
                }}
            }}
            app Test {{ actor Hub; actor A1; actor A2; actor B1; actor B2; }}
            "#
        )
    };
    for (label, globals, body, expected_diag) in [
        ("cross-enum-param-reassign", "", "param_a = EnumB::B2;", "cannot use `EnumB` as `EnumA`"),
        ("cross-enum-local-reassign", "", "EnumA target = EnumA::A1; target = EnumB::B2;", "cannot use `EnumB` as `EnumA`"),
        ("cross-enum-uninit-reassign", "", "EnumA target; target = EnumB::B2;", "cannot use `EnumB` as `EnumA`"),
        ("cross-enum-init", "", "EnumA target = EnumB::B2;", "declares actor enum value `target`"),
        ("cross-enum-indexed-init", "", "EnumA target = EnumB[0];", "declares actor enum value `target`"),
        ("cross-enum-const", "const EnumA BAD = EnumB::B2;", "", "declares actor enum value `BAD`"),
        ("cross-enum-arg", "", "take_a(EnumB::B2);", "cannot use `EnumB` as `EnumA`"),
        ("cross-enum-return", "fn bad() -> EnumA { return EnumB::B2; }", "", "cannot use `EnumB` as `EnumA`"),
        ("cross-enum-call-assign", "", "(EnumA target) = get_b();", "declares actor enum value `target`"),
        ("unmodeled-sil-builtin-to-enum", "", "param_a = OpTxInputDaaScore(0);", "cannot prove nominal actor type `EnumA`"),
        (
            "unmodeled-sil-builtin-call-assign-enum",
            "",
            "(EnumA target) = OpTxInputDaaScore(0); require(target == param_a);",
            "does not prove `EnumA`",
        ),
        (
            "cross-enum-array-element",
            "",
            "EnumA[2] items = EnumA[2] { EnumA::A1, EnumB::B2 }; require(items[0] == param_a);",
            "cannot use `EnumB` as `EnumA`",
        ),
        (
            "mixed-enum-array-concat",
            "",
            "EnumA[1] a = EnumA[1] { EnumA::A1 }; EnumB[1] b = EnumB[1] { EnumB::B1 }; require((a + b).length == 2);",
            "cannot concatenate `EnumA[1]` and `EnumB[1]`",
        ),
        ("int-literal-init", "", "EnumA target = 1;", "declares actor enum value `target`"),
        ("int-literal-reassign", "", "param_a = 1;", "cannot use `int` as `EnumA`"),
        ("int-var-reassign", "", "param_a = raw;", "cannot use `int` as `EnumA`"),
        ("int-arith-reassign", "", "param_a = EnumA::A1 + 1;", "cannot use `int` as `EnumA`"),
        ("self-value-reassign", "", "param_a = self.value;", "cannot use `int` as `EnumA`"),
        ("int-arg", "", "take_a(1);", "cannot use `int` as `EnumA`"),
        ("int-return", "fn bad() -> EnumA { return 1; }", "", "cannot use `int` as `EnumA`"),
        ("enum-to-int-local", "", "int n = EnumA::A1; require(n >= 0);", "cannot initialize `n`"),
        ("enum-to-int-arg", "", "take_int(param_a);", "cannot use `EnumA` as `int`"),
        ("enum-to-int-return", "fn bad(EnumA a) -> int { return a; }", "", "cannot use `EnumA` as `int`"),
        ("enum-as-int-cast", "", "int n = param_a as int; require(n >= 0);", "cannot use `EnumA` as `int`"),
        ("enum-unwrap-cannot-rewrap", "", "int n = int(param_b); param_a = n;", "cannot use `int` as `EnumA`"),
        ("enum-unwrap-directly-to-other-enum", "", "param_a = int(param_b);", "cannot use `int` as `EnumA`"),
    ] {
        let error = compile_inline("actor-enum-policy.ag", program(globals, body))
            .expect_err(&format!("{label} must be rejected by ActorValuePolicy"));
        let message = error.to_string();
        assert!(message.contains(expected_diag), "{label}: expected `{expected_diag}` in `{message}`");
        assert!(!message.contains("generated Silverscript"), "{label}: {message}");
    }
}

#[test]
fn matching_nominal_array_concatenation_and_state_self_reads_compile() {
    let source = r#"
        state StateA { int a; }
        state HolderState { actor_type<StateA> handle_a; }
        actor A1 owns HolderState { entry done_a() emits none { require(handle_a == handle_a); } }
        actor A2 owns HolderState { entry done_b(int n) emits none { require(n > 0); } }
        actor enum Choice { A1; A2; }
        actor Holder owns HolderState {
            entry inspect(Choice selected) emits next: Choice {
                HolderState snap = state(self);
                actor_type<StateA> from_self = snap.handle_a;
                HolderState { handle_a: actor_type<StateA> destructured } = snap;
                actor_type<StateA>[1] left = byte[32][1] { from_self };
                actor_type<StateA>[1] right = byte[32][1] { destructured };
                actor_type<StateA>[2] pair = left + right;
                actor_type<StateA>[2] local_plus_inline = left + byte[32][1] { destructured };
                actor_type<StateA>[2] both_inline = byte[32][1] { from_self } + byte[32][1] { destructured };
                actor_type<StateA>[2] inferred_inline = byte[32][_] { from_self } + byte[32][_] { destructured };
                actor_type<StateA>[] dyn_handles;
                dyn_handles = dyn_handles.append(from_self);
                actor_type<StateA>[] extended = dyn_handles + left;
                actor_type<StateA>[] extended_inline = dyn_handles + byte[32][1] { destructured };
                actor_type<StateA>[] inline_extended = byte[32][1] { from_self } + dyn_handles;
                byte[32][1] explicit_raw = byte[32][1] { byte[32](from_self) };
                Choice[1] c1 = Choice[1] { selected };
                Choice[1] c2 = Choice[1] { Choice::A1 };
                Choice[2] choices = c1 + c2;
                require(pair[0] == pair[1]);
                require(local_plus_inline[1] == destructured);
                require(both_inline[0] == from_self && inferred_inline[1] == destructured);
                require(extended.length == 2 && extended_inline.length == 2 && inline_extended.length == 2);
                require(explicit_raw[0] == byte[32](from_self));
                require(choices[0] == selected);
                unrestricted(next.value);
                HolderState next_state = state(self);
                become next <- selected(next_state);
            }
        }
        app Test { actor Holder; actor A1; actor A2; }
    "#;
    compile_inline("nominal-concat-and-state-self.ag", source)
        .expect("same-type nominal array concatenation and state(self) nominal reads compile");

    let physical_state_read = r#"
        state Item { int a; }
        state HolderState { actor_type<Item> stored; }
        actor Holder owns HolderState {
            entry inspect() emits none {
                State { stored: actor_type<Item> extracted } = readInputState(this.activeInputIndex);
                require(extracted == stored);
            }
        }
        app PhysicalStateRead { actor Holder; }
    "#;
    compile_inline("physical-state-destructure.ag", physical_state_read)
        .expect("physical State destructuring preserves nominal actor_type fields");
}

#[test]
fn explicit_one_way_nominal_unwrap_casts_compile() {
    let source = r#"
        state StateA { int a; }
        state HolderState { actor_type<StateA> handle_a; }
        actor A1 owns HolderState { entry done_a() emits none { require(handle_a == handle_a); } }
        actor A2 owns HolderState { entry done_b(int n) emits none { require(n > 0); } }
        actor enum Choice { A1; A2; }
        actor Holder owns HolderState {
            entry inspect(Choice selected) emits next: Choice {
                byte[32] raw_fixed = byte[32](handle_a);
                byte[] raw_dyn = byte[](handle_a);
                (byte[] left, byte[] right) = byte[32](handle_a).split(16);
                byte[] prefix = byte[32](handle_a).slice(0, 16);
                byte first = byte[32](handle_a)[0];
                byte[32] hashed = blake3(raw_dyn);
                int ordinal = int(selected);
                byte single = selected as byte;
                byte[8] encoded = selected as byte[8];
                require(raw_fixed == byte[32](handle_a));
                require(left == prefix);
                require(right.length == 16);
                require(first == left[0]);
                require(hashed == blake3(byte[](handle_a)));
                require(ordinal >= 0);
                require(unsigned(single) == ordinal);
                require(encoded == ordinal as byte[8]);
                unrestricted(next.value);
                HolderState next_state = state(self);
                become next <- selected(next_state);
            }
        }
        app Test { actor Holder; actor A1; actor A2; }
    "#;
    compile_inline("explicit-nominal-unwrap.ag", source).expect("explicit one-way unwraps compile through Silverscript");
}

#[test]
fn handle_byte_literals_accept_decimal_and_hex_elements_and_reject_invalid_values() {
    let valid = r#"
        state StateA { int a; }
        state HolderState { actor_type<StateA> handle_a; }
        actor Holder owns HolderState {
            entry inspect() emits none {
                actor_type<StateA> from_hex_cast = byte[32](0x0101010101010101010101010101010101010101010101010101010101010101);
                actor_type<StateA> from_decimal = byte[32] {
                    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
                    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1
                };
                actor_type<StateA> from_braced_hex = byte[32] {
                    0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01,
                    0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01,
                    0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01,
                    0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01
                };
                actor_type<StateA>[1] wrapped = byte[32][1] {
                    byte[32] {
                        0, 255, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
                        1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1
                    }
                };
                require(from_hex_cast == from_decimal);
                require(from_decimal == from_braced_hex);
                require(wrapped[0] != handle_a);
            }
        }
        app Test { actor Holder; }
    "#;
    compile_inline("decimal-handle-byte-literal.ag", valid)
        .expect("decimal and braced hex 32-byte literals compile for actor_type<S>");

    let trailing_zeros = vec!["0"; 31].join(", ");
    for (label, setup, first_element) in
        [("out of range byte", "", "256"), ("negative byte", "", "-1"), ("non-literal variable element", "byte b = 0x01; ", "b")]
    {
        let source = format!(
            r#"
            state StateA {{ int a; }}
            state HolderState {{ actor_type<StateA> handle_a; }}
            actor Holder owns HolderState {{
                entry inspect() emits none {{
                    {setup}actor_type<StateA> bad = byte[32] {{ {first_element}, {trailing_zeros} }};
                    require(bad == handle_a);
                }}
            }}
            app Test {{ actor Holder; }}
            "#
        );
        let err = compile_inline("invalid-handle-byte-literal.ag", &source).expect_err(label);
        assert!(
            err.to_string().contains("declares actor handle `bad` as actor_type<StateA>, but its initializer has byte[32]"),
            "{label}: unexpected error: {err}"
        );
    }
}
