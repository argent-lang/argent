use argent_validator::check::codec;
use silverscript_lang::ast::{BinaryOp, Expr, ExprKind, Statement, TypeBase};

use super::{
    AppCompilationContext, CompiledActors, ContractAst, FunctionAst, PathBuf, Reader, SourceSet, default_route_planner,
    parse_contract_ast,
};
use crate::compiler::codegen::compile::validator::codec as bridge;
use crate::compiler::syntax::node::EntryId;

const SOURCE: &str = r#"
    state Inner { bool approved; byte[2] data; }
    state Packet { int total; Inner inner; byte tag; }
    interface Wire {
        fn exchange(Packet packet, bool enabled, int count, byte tag, byte[3] salt) -> Packet;
        fn ready() -> bool;
        fn count() -> int;
        fn tag(byte tag) -> byte;
        fn token(byte[2] data) -> byte[2];
    }
    actor Service implements Wire {
        entry exchange() emits none {
            int before = 1;
            { before = before + 1; }
            serve Wire::exchange as |packet, enabled, count, tag, salt| => {
                require(enabled && count == before && salt.length == 3);
                Packet reply = Packet { total: packet.total + count, inner: packet.inner, tag: tag };
                return reply;
            };
            require(before == 2);
        }
        entry ready() emits none { serve Wire::ready as || => true; }
        entry count() emits none { serve Wire::count as || => 8; }
        entry tag() emits none { serve Wire::tag as |tag| => tag; }
        entry token() emits none { serve Wire::token as |data| => "ok"; }
    }
    state CallerState { cov_id service; }
    actor Caller owns CallerState {
        entry read(Packet packet, int index) emits none {
            p2sh_input input = bind_input(Service, index);
            Packet from_cov = Wire::exchange(service, packet, true, 2, packet.tag, "abc");
            Packet from_p2sh = Wire::exchange(input, packet, true, 2, packet.tag, "abc");
            require(Wire::ready(service));
            require(Wire::count(service) == 8);
            require(Wire::tag(service, packet.tag) == packet.tag);
            require(Wire::token(service, packet.inner.data).length == 2);
            require(from_cov.total == from_p2sh.total);
        }
    }
    app Test { actor Service; actor Caller; }
"#;

fn exchange(function: &FunctionAst<'_>) -> bool {
    function.name.starts_with("gen__dispatch_read_") && function.params.len() == 6 && !function.name.ends_with("_p2sh")
}

fn change_prefix_byte(function: &mut FunctionAst<'_>, index: usize) {
    let prefix_check = function.body.len() - 3;
    let Statement::Require { expr, .. } = &mut function.body[prefix_check] else { panic!() };
    let ExprKind::Binary { right, .. } = &mut expr.kind else { panic!() };
    let ExprKind::Call { args, .. } = &mut right.kind else { panic!() };
    let mut prefix = &mut args[0];
    loop {
        match &mut prefix.kind {
            ExprKind::Binary { op: BinaryOp::Add, left, .. } => prefix = left,
            ExprKind::Array { values, .. } => {
                let ExprKind::Byte(byte) = &mut values[index].kind else { panic!() };
                *byte ^= 1;
                return;
            }
            _ => panic!("missing reader prefix"),
        }
    }
}

#[test]
fn dispatch_codec_visits_every_actor_and_entry() {
    let source = SourceSet::discover_inline(PathBuf::from("codec.ag"), SOURCE.to_owned()).unwrap();
    source
        .with_resolved(|program| {
            let model = AppCompilationContext::from_resolved(&program, None, &Default::default(), &default_route_planner)?;
            let reader = Reader::default();
            let mut compiled = CompiledActors::from_model(&model)?;
            assert!(codec::program(&reader, &model, &compiled).is_ok());
            let (service, _) = model.app_actors.iter_with_ids().find(|(_, name)| *name == "Service").unwrap();
            let (caller, _) = model.app_actors.iter_with_ids().find(|(_, name)| *name == "Caller").unwrap();

            // The last service entry is missing, but all previous entries still match.
            let functions = &mut compiled.contracts.get_mut(&service).unwrap().contract.functions;
            let last = functions.iter().position(|f| f.name == "token").unwrap();
            let removed = functions.remove(last);
            assert!(matches!(
                codec::program(&reader, &model, &compiled),
                Err(argent_validator::check::Error::Entry(id, 4, _)) if id == service
            ));
            compiled.contracts.get_mut(&service).unwrap().contract.functions.insert(last, removed);

            // The second actor is missing a reader used by its entry.
            compiled.contracts.get_mut(&caller).unwrap().contract.functions.retain(|f| !exchange(f));
            assert!(matches!(
                codec::program(&reader, &model, &compiled),
                Err(argent_validator::check::Error::Actor(id, _)) if id == caller
            ));
            Ok(())
        })
        .unwrap();
}

#[test]
fn dispatch_codec_checks_the_retained_reader_set_and_bodies() {
    let source = SourceSet::discover_inline(PathBuf::from("codec.ag"), SOURCE.to_owned()).unwrap();
    source
        .with_resolved(|program| {
            let model = AppCompilationContext::from_resolved(&program, None, &Default::default(), &default_route_planner)?;
            let compiled = CompiledActors::from_model(&model)?;
            let (actor, _) = model.app_actors.iter_with_ids().find(|(_, name)| *name == "Caller").unwrap();
            let contract = compiled.contract(actor)?;
            assert!(codec::actor(&Reader::default(), &model, actor, contract).is_ok());
            let position = contract.functions.iter().position(exchange).unwrap();
            let p2sh = contract.functions.iter().position(|f| f.name.ends_with("_p2sh")).unwrap();
            let edited = |description, edit: fn(&mut FunctionAst<'_>)| {
                let mut altered = contract.clone();
                edit(&mut altered.functions[position]);
                assert!(codec::actor(&Reader::default(), &model, actor, &altered).is_err(), "accepted {description}");
            };
            edited("reader renamed out of the namespace", |f| f.name = "other".to_owned());
            edited("entrypoint reader", |f| f.entrypoint = true);
            edited("tuple result", |f| f.returns_tuple = true);
            edited("missing result type", |f| f.return_types.clear());
            edited("wrong nominal type", |f| f.params[1].type_ref.base = TypeBase::Custom("Other".into()));
            edited("arguments swapped in signature", |f| f.params.swap(2, 3));
            edited("wrong covenant lookup slot", |f| {
                let Statement::VariableDefinition { expr: Some(lookup), .. } = &mut f.body[0] else { panic!() };
                let ExprKind::Call { args, .. } = &mut lookup.kind else { panic!() };
                args[1] = Expr::int(1);
            });
            edited("missing self-read guard", |f| {
                f.body.remove(1);
            });
            edited("missing nested argument width check", |f| {
                f.body.remove(3);
            });
            edited("reordered width checks", |f| f.body.swap(3, 4));
            edited("changed push header", |f| change_prefix_byte(f, 0));
            edited("changed last byte of the method ID", |f| change_prefix_byte(f, 32));
            edited("extra statement", |f| f.body.insert(0, f.body[1].clone()));
            edited("wrong return value", |f| {
                let Some(Statement::Return { exprs, .. }) = f.body.last_mut() else { panic!() };
                exprs[0] = Expr::identifier("gen__dispatch_arg_0");
            });

            let mut altered = contract.clone();
            altered.functions[p2sh].params[0].type_ref.base = TypeBase::Bool;
            assert!(codec::actor(&Reader::default(), &model, actor, &altered).is_err(), "accepted wrong p2sh target type");
            let mut altered = contract.clone();
            altered.functions.remove(p2sh);
            assert!(codec::actor(&Reader::default(), &model, actor, &altered).is_err(), "accepted missing p2sh helper");
            let mut altered = contract.clone();
            altered.functions.push(altered.functions[position].clone());
            assert!(codec::actor(&Reader::default(), &model, actor, &altered).is_err(), "accepted duplicate helper");
            altered.functions.last_mut().unwrap().name.push_str("_extra");
            assert!(codec::actor(&Reader::default(), &model, actor, &altered).is_err(), "accepted unexpected helper");

            let sil = compiled.format_actor(actor)?;
            let as_sil = parse_contract_ast(&sil).unwrap();
            assert!(codec::actor(&Reader::default(), &model, actor, &as_sil).is_ok(), "{sil}");
            let altered = |from, to| {
                let changed = sil.replacen(from, to, 1);
                assert_ne!(sil, changed, "no occurrence of {from}");
                assert!(
                    codec::actor(&Reader::default(), &model, actor, &parse_contract_ast(&changed).unwrap()).is_err(),
                    "accepted {from} -> {to}"
                );
            };
            altered("gen__dispatch_input, 0,", "gen__dispatch_input, 1,");
            altered("gen__dispatch_input, 0, 70", "gen__dispatch_input, 0, 69");
            altered("gen__dispatch_arg_0.inner.data", "gen__dispatch_arg_0.inner.approved");
            altered("gen__dispatch_arg_0.total as byte[8]", "gen__dispatch_arg_0.total as byte[7]");
            altered("gen__dispatch_arg_1 as int as byte[1]", "gen__dispatch_arg_1 as int as byte[2]");
            altered("gen__dispatch_arg_2 as byte[8]", "gen__dispatch_arg_1 as byte[8]");
            altered("gen__dispatch_frame.slice(0, 58)", "gen__dispatch_frame.slice(0, 57)");
            altered("gen__dispatch_frame.slice(58, 66)", "gen__dispatch_frame.slice(59, 66)");
            altered("gen__dispatch_frame[66]", "gen__dispatch_frame[67]");
            altered("gen__dispatch_frame.slice(67, 69)", "gen__dispatch_frame.slice(66, 68)");
            altered("gen__dispatch_frame[69]", "gen__dispatch_frame[68]");
            Ok(())
        })
        .unwrap();
}

fn serve_block<'a, 'i>(contract: &'a mut ContractAst<'i>) -> &'a mut Vec<Statement<'i>> {
    let f = contract.functions.iter_mut().find(|f| f.name == "exchange").unwrap();
    let block = f.body.iter_mut().find(|s| matches!(s, Statement::Block { body, .. } if body.len() > 5)).unwrap();
    let Statement::Block { body, .. } = block else { panic!() };
    body
}

#[test]
fn dispatch_codec_checks_serve_binders_and_result_around_authored_code() {
    let source = SourceSet::discover_inline(PathBuf::from("codec.ag"), SOURCE.to_owned()).unwrap();
    source
        .with_resolved(|program| {
            let model = AppCompilationContext::from_resolved(&program, None, &Default::default(), &default_route_planner)?;
            let compiled = CompiledActors::from_model(&model)?;
            let (actor, _) = model.app_actors.iter_with_ids().find(|(_, name)| *name == "Service").unwrap();
            let contract = compiled.contract(actor)?;
            assert!(codec::actor(&Reader::default(), &model, actor, contract).is_ok());
            let index = model.actor_by_decl(actor)?.entries.iter().position(|entry| entry.name == "exchange").unwrap();
            let id = EntryId { actor, index };
            let entry = contract.functions.iter().find(|f| f.name == "exchange").unwrap();
            let serve = model
                .resolution
                .entry_body(id)?
                .iter()
                .enumerate()
                .find_map(|(i, statement)| bridge::serve(&model, id, i, statement))
                .unwrap();
            let block = entry.body.iter().find(|s| matches!(s, Statement::Block { body, .. } if body.len() > 5)).unwrap();
            let parts = codec::serve_block(&Reader::default(), block, &serve, entry.params[0].name.as_bytes()).unwrap();
            assert_eq!(parts.statements.len(), 2);
            assert!(matches!(&parts.answer.kind, ExprKind::Identifier(name) if name == "reply"));

            let facts = super::super::prefix::AppFacts::new(&model)?;
            super::super::prefix::check_actor(&model, actor, contract, &facts)?;
            let altered = |description, edit: fn(&mut Vec<Statement<'_>>)| {
                let mut altered = contract.clone();
                edit(serve_block(&mut altered));
                assert!(super::super::prefix::check_actor(&model, actor, &altered, &facts).is_err(), "accepted {description}");
            };
            altered("reordered binders", |b| b.swap(0, 1));
            altered("changed comparison against captured local", |b| {
                let Statement::Require { expr, .. } = &mut b[5] else { panic!() };
                let ExprKind::Binary { left, .. } = &mut expr.kind else { panic!() };
                let ExprKind::Binary { right, .. } = &mut left.kind else { panic!() };
                let ExprKind::Binary { right: captured, .. } = &mut right.kind else { panic!() };
                assert!(matches!(&captured.kind, ExprKind::Identifier(name) if name == "before"));
                **captured = Expr::identifier("count");
            });
            altered("omitted lambda check", |b| {
                b.remove(5);
            });
            altered("same type, wrong returned packet", |b| {
                let Statement::VariableDefinition { expr, .. } = &mut b[7] else { panic!() };
                *expr = Some(Expr::identifier("packet"));
            });
            altered("wrong binder initializer", |b| {
                let Statement::VariableDefinition { expr, .. } = &mut b[1] else { panic!() };
                *expr = Some(Expr::bool(true));
            });
            altered("lambda return skipping the result check", |b| {
                b.insert(5, Statement::Return { exprs: Vec::new(), span: Default::default() });
            });
            altered("wrong answer declaration type", |b| {
                let Statement::VariableDefinition { type_ref, .. } = &mut b[7] else { panic!() };
                type_ref.base = TypeBase::Custom("Inner".into());
            });
            altered("missing result width check", |b| {
                b.pop();
                b.pop();
            });
            altered("reordered result width checks", |b| b.swap(8, 9));
            altered("missing result verification", |b| {
                b.pop();
            });
            altered("wrong result window", |b| {
                let Some(Statement::Require { expr, .. }) = b.last_mut() else { panic!() };
                let ExprKind::Binary { right, .. } = &mut expr.kind else { panic!() };
                let ExprKind::Call { args, .. } = &mut right.kind else { panic!() };
                let ExprKind::Slice { end, .. } = &mut args[0].kind else { panic!() };
                **end = Expr::int(0);
            });
            Ok(())
        })
        .unwrap();
}

#[test]
fn dispatch_codec_reads_every_push_header_from_the_resolved_schema() {
    for width in [75, 76, 255, 256, 65_535, 65_536] {
        let bytes = width - 33;
        let source = format!(
            r#"
            interface Wire {{ fn check(byte[{bytes}] payload) -> bool; }}
            actor Caller {{
                entry read(cov_id peer, byte[{bytes}] payload) emits none {{
                    require(Wire::check(peer, payload));
                }}
            }}
            app Test {{ actor Caller; }}
            "#
        );
        let source = SourceSet::discover_inline(PathBuf::from("codec-width.ag"), source).unwrap();
        source
            .with_resolved(|program| {
                let mut model = AppCompilationContext::from_resolved(&program, None, &Default::default(), &default_route_planner)?;
                let (actor, _) = model.app_actors.iter_with_ids().next().unwrap();
                let sil = CompiledActors::from_model(&model)?.format_actor(actor)?;
                let retained = parse_contract_ast(&sil).unwrap();

                for method in model.types.dispatch_methods.values_mut() {
                    method.layout.push_header = vec![0];
                    method.layout.method_id[0] ^= 1;
                    method.layout.result_offset = 0;
                    method.layout.statement_len = 0;
                }
                assert!(codec::actor(&Reader::default(), &model, actor, &retained).is_ok(), "width {width}");

                let mut altered = retained.clone();
                let reader = altered.functions.iter_mut().find(|f| f.name.starts_with("gen__dispatch_read_")).unwrap();
                change_prefix_byte(reader, 0);
                assert!(
                    codec::actor(&Reader::default(), &model, actor, &altered).is_err(),
                    "width {width} accepted a different header"
                );
                Ok(())
            })
            .unwrap();
    }
}
