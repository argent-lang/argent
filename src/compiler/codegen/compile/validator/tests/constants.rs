use std::collections::BTreeMap;
use std::fs;

use silverscript_lang::ast::{ArrayDim, BinaryOp, ConstantAst, Expr, ExprKind, TypeBase};

use super::{AppCompilationContext, CompiledActors, DeclId, SourceSet, default_route_planner};
use crate::artifact::Artifact;
use crate::compiler::{loader::plan_app_graph, model::link::LinkedDependency};

const IN_APP: &str = r#"
    const int COUNT = 2;
    const byte[2] HEADER = byte[COUNT](0x1234);
    const int TOTAL = COUNT + 3 * 4;
    const byte[2] CAST_HEADER = 4660 as byte[COUNT];
    const p2sh ADDRESS = p2sh(byte[32](0xf1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1));
    const byte[32] RAW_ADDRESS = ADDRESS as byte[32];
    const p2sh[1] ADDRESSES = p2sh[1] { ADDRESS };
    const CounterState INITIAL = CounterState { count: TOTAL };
    const Choice PICK = Choice::Other;
    state CounterState { int count; }
    actor enum Choice { Counter; Other; }
    actor Counter owns CounterState {
        entry read() consumes { peer: Counter } emits none {
            require(count >= INITIAL.count && HEADER.length == 2 && PICK == Choice::Other);
        }
    }
    actor Other owns CounterState {
        entry idle() emits none { require(count >= 0); }
    }
    app Test { actor Counter; actor Other; }
"#;

#[test]
fn retained_constants_check_exact_shared_declarations_and_current_template_lengths() {
    let artifact = crate::compile_inline("constants.ag", IN_APP).expect("constant fixture compiles through artifact validation");
    SourceSet::discover_inline("constants.ag".into(), IN_APP.to_owned())
        .unwrap()
        .with_resolved(|program| {
            let model = AppCompilationContext::from_resolved(&program, None, &Default::default(), &default_route_planner)?;
            let mut actors = CompiledActors::from_model(&model)?;
            actors.check_constants(&model, &artifact)?;
            let counter = model.types.names["Counter"];
            let other = model.types.names["Other"];
            rejects(&mut actors, &model, &artifact, counter, |constants| {
                constants.swap(0, 1);
            });
            rejects(&mut actors, &model, &artifact, counter, |constants| {
                constants.remove(0);
            });
            rejects(&mut actors, &model, &artifact, counter, |constants| {
                constants.push(constants[0].clone());
            });
            rejects(&mut actors, &model, &artifact, counter, |constants| {
                find(constants, "COUNT").type_ref.base = TypeBase::Custom("int".into());
            });
            rejects(&mut actors, &model, &artifact, counter, |constants| {
                let ExprKind::Array { type_ref, .. } = &mut find(constants, "HEADER").expr.kind else { panic!() };
                type_ref.array_dims[0] = ArrayDim::Constant("TOTAL".into());
            });
            rejects(&mut actors, &model, &artifact, counter, |constants| {
                let ExprKind::Call { name, .. } = &mut find(constants, "CAST_HEADER").expr.kind else { panic!() };
                *name = "__as_cast_byte[2]".into();
            });
            rejects(&mut actors, &model, &artifact, counter, |constants| {
                let ExprKind::Binary { right, .. } = &mut find(constants, "TOTAL").expr.kind else { panic!() };
                let ExprKind::Binary { op, .. } = &mut right.kind else { panic!() };
                *op = BinaryOp::Add;
            });
            rejects(&mut actors, &model, &artifact, counter, |constants| {
                let ExprKind::Call { name, .. } = &mut find(constants, "ADDRESS").expr.kind else { panic!() };
                *name = "p2sh".into();
            });
            rejects(&mut actors, &model, &artifact, counter, |constants| {
                let ExprKind::StructLiteral { name, .. } = &mut find(constants, "INITIAL").expr.kind else { panic!() };
                *name = "DifferentState".into();
            });
            rejects(&mut actors, &model, &artifact, counter, |constants| {
                let ExprKind::StructLiteral { fields, .. } = &mut find(constants, "INITIAL").expr.kind else { panic!() };
                fields[0].name = "different".into();
            });
            rejects(&mut actors, &model, &artifact, counter, |constants| {
                find(constants, "PICK").expr = Expr::int(0);
            });

            let prefix = by_suffix(&actors.contract(counter)?.constants, "_prefix_len");
            let suffix = by_suffix(&actors.contract(counter)?.constants, "_suffix_len");
            rejects(&mut actors, &model, &artifact, counter, |constants| constants.swap(prefix, suffix));
            rejects(&mut actors, &model, &artifact, counter, |constants| flip_byte(&mut constants[prefix].expr));
            rejects(&mut actors, &model, &artifact, counter, |constants| constants[suffix].type_ref.array_dims[0] = ArrayDim::Dynamic);
            let unexpected = actors.contract(counter)?.constants[prefix].clone();
            rejects(&mut actors, &model, &artifact, other, |constants| constants.push(unexpected));

            let mut altered = artifact.clone();
            let layout = &mut altered.sil_abi.contracts.get_mut("Counter").unwrap().compiled.state_span;
            layout.offset += 1;
            let error = actors.check_constants(&model, &altered).expect_err("shifted artifact span changes both template lengths");
            assert!(error.to_string().contains("constant translation validation failed"), "{error}");
            altered.sil_abi.contracts.get_mut("Counter").unwrap().compiled.state_span.offset = usize::MAX;
            let error = actors.check_constants(&model, &altered).expect_err("overflowing artifact span must be rejected");
            assert!(error.to_string().contains("invalid compiled state span"), "{error}");
            Ok(())
        })
        .unwrap();
}

#[test]
fn retained_constants_check_linked_template_and_fixed_script_membership() {
    let dir = tempfile::tempdir().unwrap();
    fs::write(
        dir.path().join("remote.ag"),
        r#"
            state RemoteState { int count; }
            actor Zed owns RemoteState { entry hold() emits none { require(count >= 0); } }
            actor Alpha owns RemoteState { entry hold() emits none { require(count > 0); } }
            actor Verifier { entry hold() emits none { require(self.value > 0); } }
            app Remote { actor Zed; actor Verifier; actor Alpha; }
        "#,
    )
    .unwrap();
    let source = dir.path().join("app.ag");
    fs::write(
        &source,
        r#"
            import "./remote.ag" as lib;
            const actor_type<lib::RemoteState> ZED = lib::Remote::Zed;
            const actor_type<lib::RemoteState> ALPHA = lib::Remote::Alpha;
            actor Local { entry hold() emits none {} }
            actor Host {
                entry check(int index) emits none {
                    p2sh_input peer = bind_input(lib::Remote::Verifier, index);
                    p2sh_input local = bind_input(Local, index);
                }
                entry again(int index) emits none {
                    p2sh_input peer = bind_input(lib::Remote::Verifier, index);
                }
            }
            app Test { actor Host; actor Local; }
        "#,
    )
    .unwrap();
    let bundle =
        crate::build_file_bundle(&source, dir.path().join("build")).expect("linked fixture compiles through artifact validation");
    SourceSet::discover_file(&source)
        .unwrap()
        .with_resolved(|program| {
            let graph = plan_app_graph(program, "Test")?;
            let [dependency, primary] = graph.units() else { panic!("expected one linked app") };
            let dependency = graph.program_for(dependency);
            let dependency =
                AppCompilationContext::from_resolved(&dependency, Some("Remote"), &Default::default(), &default_route_planner)?;
            let linked = LinkedDependency { artifact: bundle.app("Remote").unwrap(), origins: &dependency.declaration_origins };
            let program = graph.program_for(primary);
            let model = AppCompilationContext::from_resolved(
                &program,
                Some("Test"),
                &BTreeMap::from([("Remote".into(), linked)]),
                &default_route_planner,
            )?;
            let artifact = bundle.primary();
            let mut actors = CompiledActors::from_model(&model)?;
            actors.check_constants(&model, artifact)?;
            let host = model.types.names["Host"];
            let constants = &actors.contract(host)?.constants;
            let alpha = by_suffix(constants, "__alpha_template_const");
            let zed = by_suffix(constants, "__zed_template_const");
            let in_app = by_suffix(constants, "local_fixed_spk_const");
            let linked = by_suffix(constants, "Verifier_fixed_spk_const");
            assert!(alpha < zed && zed < in_app && in_app < linked);
            assert_eq!(constants.len(), 6);
            rejects(&mut actors, &model, artifact, host, |constants| constants.swap(alpha, zed));
            rejects(&mut actors, &model, artifact, host, |constants| flip_byte(&mut constants[alpha].expr));
            rejects(&mut actors, &model, artifact, host, |constants| {
                let ExprKind::Array { type_ref, .. } = &mut constants[zed].expr.kind else { panic!() };
                type_ref.array_dims[0] = ArrayDim::Dynamic;
            });
            rejects(&mut actors, &model, artifact, host, |constants| {
                constants[in_app].name = "different_fixed_target".into();
            });
            rejects(&mut actors, &model, artifact, host, |constants| constants.swap(in_app, linked));
            rejects(&mut actors, &model, artifact, host, |constants| {
                constants.remove(linked);
            });
            rejects(&mut actors, &model, artifact, host, |constants| flip_byte(&mut constants[linked].expr));
            rejects(&mut actors, &model, artifact, host, |constants| {
                constants[linked].type_ref.array_dims[0] = ArrayDim::Fixed(32);
            });
            rejects(&mut actors, &model, artifact, host, |constants| {
                find(constants, "ZED").expr = Expr::identifier("ALPHA");
            });
            let local = model.types.names["Local"];
            let unexpected = actors.contract(host)?.constants[linked].clone();
            rejects(&mut actors, &model, artifact, local, |constants| constants.push(unexpected));
            Ok(())
        })
        .unwrap();
}

fn find<'a, 'i>(constants: &'a mut [ConstantAst<'i>], name: &str) -> &'a mut ConstantAst<'i> {
    constants.iter_mut().find(|item| item.name == name).unwrap()
}

fn by_suffix(constants: &[ConstantAst<'_>], suffix: &str) -> usize {
    constants.iter().position(|item| item.name.ends_with(suffix)).unwrap_or_else(|| {
        let names: Vec<_> = constants.iter().map(|item| item.name.as_str()).collect();
        panic!("missing constant ending with {suffix}: {names:?}")
    })
}

fn flip_byte(expr: &mut Expr<'_>) {
    let ExprKind::Array { values, .. } = &mut expr.kind else { panic!("expected byte literal") };
    let ExprKind::Byte(byte) = &mut values[0].kind else { panic!("expected byte") };
    *byte ^= 1;
}

fn rejects<'i>(
    actors: &mut CompiledActors<'i>,
    model: &AppCompilationContext<'_>,
    artifact: &Artifact,
    actor: DeclId,
    edit: impl FnOnce(&mut Vec<ConstantAst<'i>>),
) {
    let contract = &mut actors.contracts.get_mut(&actor).unwrap().contract;
    let original = contract.constants.clone();
    edit(&mut contract.constants);
    let error = actors.check_constants(model, artifact).expect_err("edited constant must be rejected");
    assert!(error.to_string().contains("constant translation validation failed"), "{error}");
    actors.contracts.get_mut(&actor).unwrap().contract.constants = original;
}
