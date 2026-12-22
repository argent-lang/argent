use std::fs;

use argent::{build_inline, compile_inline};

#[test]
fn authenticates_each_binding_and_reads_the_captured_index() {
    let source = r#"
        interface Quote { fn check(int amount) -> bool; }
        state Config { p2sh expected; cov_id other; }
        fn as_hash(byte[32] raw) -> p2sh { return raw as p2sh; }
        actor Caller owns Config {
            entry check(int i, byte[32] raw, bool run) emits none {
                int selected = i;
                p2sh_input service = bind_input(as_hash(raw), selected + 1);
                selected = i + 2;
                require(Quote::check(service, 3));
                require(!run || Quote::check(service, 4));
                require(Quote::check(other, 5));
                if (run) {
                    p2sh_input unused = bind_input(self.expected, selected);
                } else {
                    p2sh_input unused = bind_input(raw as p2sh, selected);
                }
                for (position, 0, 1, 1) {
                    p2sh_input loop_input = bind_input(expected, i + position);
                    require(Quote::check(loop_input, position));
                }
            }
        }
    "#;
    let dir = tempfile::tempdir().unwrap();
    let artifact = build_inline("p2sh-input.ag", source, dir.path()).unwrap();
    let entry = &artifact.argent.actors["Caller"].entries["check"];
    assert!(entry.hidden_params.is_empty());

    let sil = fs::read_to_string(dir.path().join("sil/Caller.sil")).unwrap();
    assert_eq!(sil.matches("// :: call Quote::check (bound input)").count(), 1, "{sil}");
    assert_eq!(sil.matches("// :: call Quote::check (cov[0])").count(), 1, "{sil}");
    assert_eq!(sil.matches("// :: first SigScript push (OpData41, 1-byte header + 41-byte payload)").count(), 2, "{sil}");
    assert!(sil.contains("int service = selected + 1;"), "{sil}");
    assert_eq!(sil.matches("selected + 1").count(), 1, "{sil}");
    assert!(sil.contains("require(service != this.activeInputIndex);"), "{sil}");
    assert!(sil.contains("OpTxInputSpkLen(service) == 37"), "{sil}");
    assert!(sil.contains("tx.inputs[service].scriptPubKey"), "{sil}");
    assert_eq!(sil.matches("_p2sh(service,").count(), 2, "{sil}");
    assert_eq!(sil.matches("OpTxInputSpkLen(unused) == 37").count(), 2, "{sil}");
    assert!(sil.contains("OpTxInputSpkLen(loop_input) == 37"), "{sil}");
    assert_eq!(sil.matches("new ScriptPubKeyP2SH(").count(), 4, "{sil}");
    assert_eq!(sil.matches("OpCovInputIdx(").count(), 1, "{sil}");
    assert_eq!(sil.matches("OpTxInputScriptSigSubstr(gen__dispatch_input,").count(), 2, "{sil}");
}

#[test]
fn accepts_emitted_output_value_as_an_index() {
    let source = r#"
        state Config { p2sh expected; }
        actor Caller owns Config {
            entry check() emits next: Caller {
                p2sh_input computed = bind_input(self.expected, next.value + 0);
                p2sh_input peer = bind_input(self.expected, next.value);
                become next <- self;
            }
        }
    "#;
    let dir = tempfile::tempdir().unwrap();
    build_inline("p2sh-input-output-value.ag", source, dir.path()).unwrap();
    let sil = fs::read_to_string(dir.path().join("sil/Caller.sil")).unwrap();
    assert!(sil.contains("int computed = tx.outputs[gen__next_output_idx].value + 0;"), "{sil}");
    assert!(sil.contains("int peer = tx.outputs[gen__next_output_idx].value;"), "{sil}");

    for invalid in ["next.covenant_id", "next[0].value"] {
        let source = source.replace("bind_input(self.expected, next.value);", &format!("bind_input(self.expected, {invalid});"));
        let error = compile_inline("p2sh-input-output-value.ag", source).unwrap_err();
        assert!(error.message.contains("input index requires an expression of type `int`"), "{invalid}: {error}");
    }
}

#[test]
fn accepts_grouped_and_ranged_output_values_as_indices() {
    let source = r#"
        state Config { p2sh expected; cov_id remote_id; }
        state ItemState { int amount; }
        actor Item owns ItemState {
            entry check() emits none { require(self.amount >= 0); }
        }
        actor Caller owns Config {
            entry check(ItemState[] states)
            observes remote by self.remote_id {
                inputs { item: Item }
                outputs { head: Item, items: Item[1..=2] }
            }
            spawns children by child_id { outputs { child: Item } }
            emits { next: Item[1..=2] } {
                p2sh_input emitted = bind_input(self.expected, next[0].value);
                p2sh_input observed = bind_input(self.expected, remote.outputs.head.value);
                p2sh_input observed_range = bind_input(self.expected, remote.outputs.items[0].value);
                p2sh_input spawned = bind_input(self.expected, children.outputs.child.value);
                require children.outputs become { child <- Item(ItemState { amount: 1 }) };
                become next <- Item[](states);
            }
        }
    "#;
    compile_inline("p2sh-input-output-values.ag", source).unwrap();
}

#[test]
fn rejects_untyped_binding_operands_and_raw_dispatch_targets() {
    for (body, message) in [
        ("p2sh_input peer = bind_input(config.raw, i);", "expected hash must be `p2sh`, got `byte[32]`"),
        ("p2sh_input peer = bind_input(config.id, i);", "expected hash must be `p2sh`, got `cov_id`"),
        ("p2sh_input peer = bind_input(config.expected, config.expected);", "input index must be `int`, got `p2sh`"),
        ("p2sh_input peer = bind_input(config.expected, config.flag);", "input index must be `int`, got `bool`"),
        ("p2sh_input peer = bind_input(config.expected);", "`bind_input` expects a p2sh value and an input index"),
        ("require(Quote::check(config.expected, i));", "dispatch on a `p2sh` value requires a `p2sh_input` binding"),
        ("int peer = bind_input(config.expected, i);", "`bind_input` must initialize an entry-local `p2sh_input` binding"),
    ] {
        let source = format!(
            "interface Quote {{ fn check(int amount) -> bool; }}
             state Config {{ p2sh expected; cov_id id; byte[32] raw; bool flag; }}
             actor Caller owns Config {{ entry check(Config config, int i) emits none {{ {body} }} }}"
        );
        let error = compile_inline("p2sh-input-operands.ag", source).unwrap_err();
        assert!(error.message.contains(message), "expected {message:?}, got {error}");
        assert!(error.location.is_some(), "{error}");
    }
}

#[test]
fn rejects_non_target_uses_and_in_scope_collisions() {
    let binding = "p2sh_input peer = bind_input(expected, i);";
    for (before, after, message) in [
        (binding, "peer = i;", "p2sh_input binding `peer` is immutable"),
        (binding, "int index = peer;", "`peer` can only be used as a dispatch target"),
        (binding, "keep(peer);", "`peer` can only be used as a dispatch target"),
        (binding, "require(Quote::check(peer, peer));", "`peer` can only be used as a dispatch target"),
        (binding, "require(Quote::check(peer + 0, i));", "`peer` can only be used as a dispatch target"),
        (binding, "int peer = i;", "binding `peer` collides"),
        ("int peer = i;", binding, "p2sh_input binding `peer` collides"),
        ("if (i > 0) { p2sh_input peer = bind_input(expected, i); }", "require(Quote::check(peer, i));", "unknown reference `peer`"),
    ] {
        let source = format!(
            "interface Quote {{ fn check(int amount) -> bool; }}
             fn keep(int value) {{ require(value >= 0); }}
             state Config {{ p2sh expected; }}
             actor Caller owns Config {{ entry check(int i) emits none {{ {before} {after} }} }}"
        );
        let error = compile_inline("p2sh-input-scope.ag", source).unwrap_err();
        assert!(error.message.contains(message), "expected {message:?}, got {error}");
    }
}

#[test]
fn handle_types_and_bindings_are_entry_local() {
    for source in [
        "state S { p2sh_input handle; }",
        "fn use_handle(p2sh_input handle) { require(true); }",
        "fn make_handle(p2sh expected, int i) { p2sh_input handle = bind_input(expected, i); }",
        "state S { int amount; } actor A owns S { entry check(p2sh_input handle) emits none {} }",
    ] {
        let error = compile_inline("p2sh-input-context.ag", source).unwrap_err();
        assert!(error.message.contains("`p2sh_input` is only allowed as an entry-local binding"), "{error}");
        assert!(error.location.is_some(), "{error}");
    }
}
