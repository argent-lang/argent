use std::fmt::Write;
use std::fs;
use std::path::Path;

#[test]
fn qualified_builtin_like_methods_can_be_served_and_called() {
    let methods = ["append", "split", "slice", "co_spent", "digest", "state", "unrestricted"];
    let mut interface = String::from("interface Fee {\n");
    let mut provider = String::from("actor Provider owns Wallet implements api::Fee {\n");
    let mut caller = String::from("actor Caller owns Wallet { entry quote() emits none {\n");
    for method in methods {
        writeln!(interface, "fn {method}(int amount) -> int;").unwrap();
        writeln!(provider, "entry serve_{method}() emits none {{ serve api::Fee::{method} as |amount| => amount; }}").unwrap();
        writeln!(caller, "require(api::Fee::{method}(provider_id, 1) == 1);").unwrap();
    }
    interface.push('}');
    provider.push('}');
    caller.push_str("} }");

    let dir = tempfile::tempdir().unwrap();
    let input = dir.path().join("fees.ag");
    fs::write(dir.path().join("api.ag"), interface).unwrap();
    fs::write(&input, format!("import \"api.ag\" as api; state Wallet {{ cov_id provider_id; }} {provider} {caller}")).unwrap();

    let artifact = argent::build_file(&input, dir.path().join("out")).unwrap();
    assert_eq!(artifact.argent.dispatch_methods.len(), methods.len());
    let report = argent::inspect::inspect_artifact(&artifact).unwrap();
    let provider = report.actors.iter().find(|actor| actor.name == "Provider").unwrap();
    for method in methods {
        let entry = provider.entries.iter().find(|entry| entry.name == format!("serve_{method}")).unwrap();
        assert!(entry.generated_arguments.iter().any(|arg| arg.contains(&format!("serve Fee::{method}"))));
    }
}

#[test]
fn rejects_dot_serve_targets_and_keeps_reserved_identifiers() {
    for target in ["Fee.quote", "api::Fee.quote"] {
        let source = format!(
            "state Wallet {{ int n; }} actor Provider owns Wallet {{ entry quote() emits none {{ serve {target} as || => 1; }} }}"
        );
        let error = argent::compile_inline("dot-serve.ag", source).unwrap_err();
        assert!(error.message.contains("`Interface::method`"), "{error}");
        assert!(error.location.is_some(), "{error}");
    }
    for method in ["self", "tx", "this", "State", "true", "false", "new", "gen__method"] {
        let source = format!("interface Fee {{ fn {method}() -> int; }}");
        let error = argent::compile_inline("reserved-method.ag", source).unwrap_err();
        assert!(error.message.contains("reserved"), "{error}");
    }
}

#[test]
fn serve_binder_collisions_point_to_the_binder() {
    for (params, clauses, emits, before, name) in [
        ("", "", "none", "", "n"),
        ("int amount", "", "none", "", "amount"),
        ("", "", "none", "int amount = n;", "amount"),
        ("", "consumes peer: Peer[0..=1]", "none", "", "peer"),
        ("", "", "next: Provider", "", "next"),
        ("", "observes remote by remote_id { inputs { member: Peer, } }", "none", "", "remote"),
        ("", "spawns family by covenant { outputs { child: Peer, } }", "none", "", "family"),
        ("", "spawns family by covenant { outputs { child: Peer, } }", "none", "", "covenant"),
        ("", "spawns family by covenant { outputs { child: Peer, } }", "none", "", "child"),
    ] {
        let source = format!(
            "interface Fee {{ fn quote(int v) -> int; }}
             state Wallet {{ int n; cov_id remote_id; }}
             actor Peer owns Wallet {{}}
             actor Provider owns Wallet implements Fee {{
                 entry quote({params}) {clauses} emits {emits} {{
                     {before}
                     serve Fee::quote as |{name}| => {name};
                 }}
             }}"
        );
        let error = argent::compile_inline("binder.ag", &source).unwrap_err();
        assert!(error.message.contains(&format!("serve binder `{name}` collides")), "{error}");
        assert_eq!(error.path.as_deref(), Some(Path::new("binder.ag")));
        assert_eq!(error.location.unwrap().byte_offset, source.find(&format!("|{name}|")).unwrap() + 1);
    }
}

#[test]
fn serve_binders_use_lexical_scope() {
    argent::compile_inline(
        "binder-scope.ag",
        "interface Fee { fn quote(int amount) -> int; }
         state Wallet { int n; }
         actor Provider owns Wallet implements Fee {
             entry quote() emits none {
                 if (n > 0) { int amount = n; require(amount > 0); }
                 serve Fee::quote as |amount| => amount;
             }
         }",
    )
    .unwrap();
}

#[test]
fn serve_blocks_require_one_terminal_result_and_keep_bindings_local() {
    let compile = |answer: &str, before: &str, after: &str| {
        argent::compile_inline(
            "serve-block.ag",
            format!(
                "interface Fee {{ fn quote(int amount) -> int; }}
                 state Wallet {{ int n; }}
                 actor Provider owns Wallet implements Fee {{
                     entry quote() emits none {{
                         {before}
                         serve Fee::quote as |amount| => {answer};
                         {after}
                     }}
                 }}"
            ),
        )
    };
    let valid = "{ int fee = amount; return fee; }";
    compile(valid, "", "").unwrap();

    for (answer, before, after, diagnostic) in [
        ("{}", "", "", "single-value return"),
        ("{ require(amount > 0); }", "", "", "single-value return"),
        ("{ return; }", "", "", "single-value return"),
        ("{ return (amount, n); }", "", "", "single-value return"),
        ("{ return amount; require(n > 0); }", "", "", "single-value return"),
        ("{ return amount; return n; }", "", "", "must serve unconditionally"),
        ("{ if (n > 0) { return n; } return amount; }", "", "", "must serve unconditionally"),
        ("{ for (i, 0, 1, 1) { return n; } return amount; }", "", "", "must serve unconditionally"),
        ("{ serve Fee::quote as |v| => v; return amount; }", "", "", "serve must be unconditional"),
        ("{ become next <- self; return amount; }", "", "", "expected `;`, found identifier `next`"),
        (valid, "return;", "", "must serve unconditionally"),
        (valid, "", "return;", "must serve unconditionally"),
        (valid, "", "require(fee > 0);", "unknown reference `fee`"),
        (valid, "", "require(amount > 0);", "unknown reference `amount`"),
        ("{ return later; }", "", "int later = 1;", "unknown reference `later`"),
    ] {
        let error = compile(answer, before, after).unwrap_err();
        assert!(error.message.contains(diagnostic), "{answer}: {error}");
    }
}

#[test]
fn serve_block_lowers_co_spend_and_state_digest() {
    argent::compile_inline(
        "serve-digest.ag",
        "state Reserves { int a; }
         interface Quote { fn hash(Reserves r) -> byte[32]; }
         state S { cov_id peer; }
         actor Provider owns S implements Quote {
             entry quote() emits none {
                 serve Quote::hash as |r| => {
                     require(self.peer.co_spent());
                     byte[32] h = digest(r);
                     return h;
                 };
             }
         }",
    )
    .unwrap();
}

#[test]
fn serve_blocks_return_named_state_values() {
    let compile = |answer: &str| {
        argent::compile_inline(
            "serve-state.ag",
            format!(
                "state Reply {{ int fee; }}
                 interface Fee {{ fn quote(int amount) -> Reply; }}
                 actor Provider owns Reply implements Fee {{
                     entry quote() emits none {{ serve Fee::quote as |amount| => {answer}; }}
                 }}"
            ),
        )
    };
    compile("{ Reply reply = { fee: amount }; return reply; }").unwrap();
    compile("{ return Reply { fee: amount }; }").unwrap();
    for answer in ["{ fee: amount }", "{ return { fee: amount }; }"] {
        let error = compile(answer).unwrap_err();
        assert!(error.message.contains("serve result requires an explicitly named struct literal"), "{error}");
    }
}

#[test]
fn dispatch_metadata_follows_the_selected_app() {
    let dir = tempfile::tempdir().unwrap();
    let input = dir.path().join("apps.ag");
    fs::write(
        dir.path().join("shared.ag"),
        "import \"amount.ag\" as values;
         interface External { fn quote(Amount v) -> int; }
         interface UnusedImported { fn quote() -> int; }
         interface UnusableImported { fn quote(byte[] v) -> int; }
         state Amount { values::Units units; }",
    )
    .unwrap();
    fs::write(dir.path().join("amount.ag"), "state Units { int value; }").unwrap();
    fs::write(
        &input,
        "import \"shared.ag\";
         interface Local { fn quote(int v) -> int; }
         interface UnusedLocal { fn quote() -> int; }
         interface UnusableLocal { fn quote() -> byte[]; }
         state Wallet { cov_id provider_id; }
         actor Caller owns Wallet {
             entry quote(Amount amount) emits none { require(External::quote(provider_id, amount) == 1); }
         }
         actor Provider owns Wallet implements Local {
             entry quote() emits none { serve Local::quote as |v| => v; }
         }
         actor Plain owns Wallet { entry retire() emits none {} }
         app Calling { actor Caller; }
         app Serving { actor Provider; }
         app PlainApp { actor Plain; }",
    )
    .unwrap();

    for (app, expected) in [("Calling", vec!["External"]), ("Serving", vec!["Local"]), ("PlainApp", vec![])] {
        let artifact = argent::build_file_app(&input, app, dir.path().join(app)).unwrap();
        let interfaces = artifact.argent.dispatch_methods.iter().map(|method| method.interface.as_str()).collect::<Vec<_>>();
        assert_eq!(interfaces, expected, "{app}");
    }
}

#[test]
fn standalone_interfaces_still_validate_wire_types() {
    let artifact = argent::compile_inline("schema.ag", "interface Fee { fn quote(int amount) -> int; }").unwrap();
    assert_eq!(artifact.argent.dispatch_methods[0].interface, "Fee");

    let error = argent::compile_inline("schema.ag", "interface Fee { fn quote(byte[] amount) -> int; }").unwrap_err();
    assert!(error.message.contains("dispatch fields require"), "{error}");
    assert!(error.location.is_some(), "{error}");
}
