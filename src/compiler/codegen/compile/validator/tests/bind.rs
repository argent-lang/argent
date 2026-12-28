use super::{AppCompilationContext, CompiledActors, SourceSet, default_route_planner, parse_contract_ast};
use crate::compiler::codegen::compile::validator::bind;
use crate::compiler::model::link::LinkedDependency;
use crate::compiler::syntax::AuthoredEntryStatement;
use silverscript_lang::ast::{BinaryOp, Expr, ExprKind, Statement};

const SOURCE: &str = r#"
    actor Remote { entry close() emits none { require(self.value > 0); } }
    actor Caller {
        entry call(p2sh expected, int i) emits none {
            p2sh_input service = bind_input(expected, i + 1);
            p2sh_input fixed = bind_input(Remote, i);
        }
    }
    app Test { actor Caller; actor Remote; }
"#;

const TARGET: &str = r#"
    contract Caller() {
        entry call(byte[32] expected, int i) {
            require(true);
            int service = i + 1;
            require(service != this.activeInputIndex);
            require(OpTxInputSpkLen(service) == 37);
            require(byte[](tx.inputs[service].scriptPubKey) == byte[](new ScriptPubKeyP2SH(expected)));
            int fixed = i;
            require(fixed != this.activeInputIndex);
            require(OpTxInputSpkLen(fixed) == 37);
            require(byte[](tx.inputs[fixed].scriptPubKey) == byte[](gen__remote_fixed_spk));
            require(true);
        }
    }
"#;

fn is_ident(expr: &Expr<'_>, expected: &str) -> bool {
    matches!(&expr.kind, ExprKind::Identifier(name) if name == expected)
}

fn is_index(expr: &Expr<'_>) -> bool {
    matches!(&expr.kind, ExprKind::Binary { op: BinaryOp::Add, left, right }
        if is_ident(left, "i") && matches!(right.kind, ExprKind::Int(1)))
}

#[test]
fn binding_guards_consume_exactly_four_statements_at_the_supplied_offset() {
    let sources = SourceSet::discover_inline("bind.ag".into(), SOURCE.to_owned()).unwrap();
    sources
        .with_resolved(|program| {
            let model = AppCompilationContext::from_resolved(&program, None, &Default::default(), &default_route_planner)?;
            let (_, entry) = model.entries_in_app_order().find(|(_, entry)| entry.source().name == "call").unwrap();
            let authored = model.resolution.entry_body(entry.id)?;
            let [AuthoredEntryStatement::Sil(dynamic), AuthoredEntryStatement::Sil(fixed)] = authored else {
                panic!("expected two authored binding statements");
            };
            let check_operands = |body: &[Statement<'_>], offset| {
                let checked = bind::check(&model, entry.id, dynamic, body, offset).unwrap();
                assert_eq!(checked.next, offset + 4);
                assert!(is_index(checked.index.0) && is_index(checked.index.1));
                let (source_hash, target_hash) = checked.hash.unwrap();
                assert!(is_ident(source_hash, "expected") && is_ident(target_hash, "expected"));

                let checked = bind::check(&model, entry.id, fixed, body, checked.next).unwrap();
                assert_eq!(checked.next, offset + 8);
                assert!(is_ident(checked.index.0, "i") && is_ident(checked.index.1, "i"));
                assert!(checked.hash.is_none());
            };

            let contract = parse_contract_ast(TARGET).unwrap();
            let body = &contract.functions[0].body;
            check_operands(body, 1);
            assert!(bind::check(&model, entry.id, dynamic, body, 0).is_none());
            assert!(bind::check(&model, entry.id, dynamic, body, usize::MAX).is_none());
            assert!(bind::check(&model, entry.id, dynamic, &body[..4], 1).is_none());
            assert!(bind::check(&model, entry.id, &body[1], body, 1).is_none());

            for (offset, source, from, to) in [
                (1, dynamic, "int service = i + 1;", "bool service = true;"),
                (1, dynamic, "int service = i + 1;", "int service;"),
                (1, dynamic, "int service", "int substitute"),
                (1, dynamic, "service != this.activeInputIndex", "service == this.activeInputIndex"),
                (1, dynamic, "service != this.activeInputIndex", "i != this.activeInputIndex"),
                (1, dynamic, "service != this.activeInputIndex", "service != i"),
                (1, dynamic, "require(service != this.activeInputIndex);", ""),
                (1, dynamic, "OpTxInputSpkLen(service)", "OpTxInputSpkLen(i)"),
                (1, dynamic, "OpTxInputSpkLen(service)", "OpTxInputSpkLen(service, i)"),
                (1, dynamic, "OpTxInputSpkLen", "OpTxOutputSpkLen"),
                (1, dynamic, "== 37", "== 35"),
                (1, dynamic, "require(OpTxInputSpkLen(service) == 37);", "if (false) { require(OpTxInputSpkLen(service) == 37); }"),
                (1, dynamic, "tx.inputs[service]", "tx.outputs[service]"),
                (1, dynamic, "tx.inputs[service]", "tx.inputs[i]"),
                (1, dynamic, "byte[](tx.inputs[service].scriptPubKey)", "tx.inputs[service].scriptPubKey"),
                (1, dynamic, "byte[](new ScriptPubKeyP2SH(expected))", "new ScriptPubKeyP2SH(expected)"),
                (1, dynamic, "new ScriptPubKeyP2SH", "ScriptPubKeyP2SH"),
                (1, dynamic, "new ScriptPubKeyP2SH(expected)", "new Wrong(expected)"),
                (1, dynamic, "new ScriptPubKeyP2SH(expected)", "new ScriptPubKeyP2SH(expected, expected)"),
                (1, dynamic, "new ScriptPubKeyP2SH(expected)", "gen__remote_fixed_spk"),
                (5, fixed, "gen__remote_fixed_spk", "gen__other_fixed_spk"),
                (5, fixed, "gen__remote_fixed_spk", "new ScriptPubKeyP2SH(expected)"),
            ] {
                let changed = TARGET.replacen(from, to, 1);
                assert_ne!(changed, TARGET);
                let contract = parse_contract_ast(&changed).unwrap_or_else(|error| panic!("{from} -> {to}: {error}"));
                assert!(bind::check(&model, entry.id, source, &contract.functions[0].body, offset).is_none(), "{from} -> {to}");
            }

            let changed = TARGET.replace("int service = i + 1;", "int service = i + 2;").replace("P2SH(expected)", "P2SH(other)");
            let contract = parse_contract_ast(&changed).unwrap();
            let checked = bind::check(&model, entry.id, dynamic, &contract.functions[0].body, 1).unwrap();
            assert!(is_index(checked.index.0) && !is_index(checked.index.1));
            let (source_hash, target_hash) = checked.hash.unwrap();
            assert!(is_ident(source_hash, "expected") && is_ident(target_hash, "other"));

            // Check the actual retained AST with the same independent operand expectations.
            let compiled = CompiledActors::from_model(&model)?;
            let target = compiled.contract(entry.id.actor)?.functions.iter().find(|f| f.entrypoint && f.name == "call").unwrap();
            let offset = target
                .body
                .iter()
                .position(|stmt| matches!(stmt, Statement::VariableDefinition { name, .. } if name == "service"))
                .unwrap();
            check_operands(&target.body, offset);
            Ok(())
        })
        .unwrap();
}

#[test]
fn linked_binding_uses_qualified_fixed_identity_inside_a_loop() {
    let provider = "actor Remote { entry close() emits none { require(self.value > 0); } } app Service { actor Remote; }";
    let artifact = crate::compile_inline("service.ag", provider).unwrap();
    let source = format!(
        "{provider}
         actor Caller {{
             entry call(int i) emits none {{
                 for (pos, 0, 2, 2) {{ p2sh_input fixed = bind_input(Service::Remote, i + pos); }}
             }}
         }}
         app Client {{ actor Caller; }}"
    );
    let sources = SourceSet::discover_inline("bind-linked.ag".into(), source).unwrap();
    sources
        .with_resolved(|program| {
            let origins = Default::default();
            let dependencies = [("Service".to_owned(), LinkedDependency { artifact: &artifact, origins: &origins })].into();
            let model = AppCompilationContext::from_resolved(&program, Some("Client"), &dependencies, &default_route_planner)?;
            let (_, entry) = model.entries_in_app_order().find(|(_, entry)| entry.source().name == "call").unwrap();
            let [AuthoredEntryStatement::Sil(statement)] = model.resolution.entry_body(entry.id)? else {
                panic!("expected an authored loop");
            };
            let Statement::For { body, .. } = statement.as_ref() else { panic!("expected an authored loop") };
            let [source] = body.as_slice() else { panic!("expected a binding in the loop") };
            let compiled = CompiledActors::from_model(&model)?;
            let contract = compiled.contract(entry.id.actor)?;
            let target = contract.functions.iter().find(|f| f.entrypoint && f.name == "call").unwrap();
            let body = target
                .body
                .iter()
                .find_map(|stmt| match stmt {
                    Statement::For { body, .. } => Some(body.as_slice()),
                    _ => None,
                })
                .unwrap();
            let checked = bind::check(&model, entry.id, source, body, 0).unwrap();
            assert_eq!(checked.next, 4);
            assert!(checked.hash.is_none());

            let qualified = "gen__7_Service_Remote_fixed_spk";
            let retained = compiled.format_actor(entry.id.actor)?;
            let changed = retained.replace(&format!("byte[]({qualified})"), "byte[](gen__remote_fixed_spk)");
            assert_ne!(retained, changed);
            let contract = parse_contract_ast(&changed).unwrap();
            let target = contract.functions.iter().find(|f| f.entrypoint && f.name == "call").unwrap();
            let body = target
                .body
                .iter()
                .find_map(|stmt| match stmt {
                    Statement::For { body, .. } => Some(body.as_slice()),
                    _ => None,
                })
                .unwrap();
            assert!(bind::check(&model, entry.id, source, body, 0).is_none());
            Ok(())
        })
        .unwrap();
}
