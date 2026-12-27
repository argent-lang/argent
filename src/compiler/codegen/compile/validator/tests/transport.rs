use argent_validator::check::{
    transition::{self, Field, FieldValue, Materialized, Ordinal, Output, State},
    transport::{self, Destinations, Entry, Failure, Role},
};
use silverscript_lang::ast::{ExprKind, Statement};

use crate::compiler::model::ActorOutputPlan;

use super::super::{prefix, transport::Facts};
use super::{AppCompilationContext, CompiledActors, Reader, Result, SourceSet, default_route_planner, parse_contract_ast};

const ROUTES: &str = include_str!("../../../../../../examples/route_state_bodies.ag");
const CHOICE: &str = include_str!("../../../../../../examples/route_state_body_choice.ag");

fn fixture(source: &str, test: impl FnOnce(&AppCompilationContext<'_>, &CompiledActors<'_>, Facts) -> Result<()>) {
    let sources = SourceSet::discover_inline("transport.ag".into(), source.to_owned()).unwrap();
    sources
        .with_resolved(|program| {
            let model = AppCompilationContext::from_resolved(&program, None, &Default::default(), &default_route_planner)?;
            let compiled = CompiledActors::from_model(&model)?;
            let facts = super::super::transport::read(&model)?;
            transport::check(&facts.app, &facts.entries).unwrap();
            test(&model, &compiled, facts)
        })
        .unwrap();
}

fn entry(model: &AppCompilationContext<'_>, facts: &Facts, actor: &str, name: &str) -> usize {
    let id = model.types.names[actor];
    facts.ids.iter().position(|key| key.actor == id && model.actor_by_decl(id).unwrap().entries[key.index].name == name).unwrap()
}

fn materialized(route: &mut transport::Route) -> &mut Materialized {
    let Output::Current(current) = &mut route.recipe.output else { panic!("expected a constructed route") };
    current.materialized.as_mut().unwrap()
}

fn assignment<'a>(entry: &'a mut Entry, name: &[u8]) -> &'a mut Field {
    materialized(&mut entry.routes[0]).layout.fields.iter_mut().find(|field| field.name == name).unwrap()
}

fn consumer() -> String {
    ROUTES.replace(
        "app RouteStateBodies {",
        r#"
        state ConsumerState { int nonce; }
        actor Consumer owns ConsumerState {
            entry pack() consumes { pawn: Pawn, } emits next: Archive {
                require(pawn.ply >= 0);
                unrestricted(next.value);
                ArchiveState value = { final_ply: nonce };
                become next <- Archive(value);
            }
            entry unpack() consumes { pawn: Pawn, } emits next: Mux {
                require(pawn.ply >= 0);
                unrestricted(next.value);
                BoardState value = { ply: nonce };
                become next <- Mux(value);
            }
        }
        app RouteStateBodies {
            actor Consumer;
        "#,
    )
}

#[test]
fn transport_rejects_a_reordered_digest_even_when_the_retained_route_matches_its_recipe() {
    fixture(&consumer(), |model, compiled, mut facts| {
        let index = entry(model, &facts, "Consumer", "pack");
        let id = facts.ids[index];
        let resolved = model.entry_model_by_id(id)?;
        let contract = compiled.contract(id.actor)?;
        let prefix = prefix::AppFacts::new(model)?;
        let actor_facts = prefix.actor(model, id.actor, contract)?;
        let function = contract.functions.iter().find(|func| func.name == "pack").unwrap();
        let suffix = prefix::entry_end(model, resolved, function, contract, &actor_facts)?;
        let mut body = function.body.clone();

        let recipe = &mut facts.entries[index];
        let binding = &materialized(&mut recipe.routes[0]).layout.binding;
        let physical = body
            .iter()
            .enumerate()
            .skip(suffix)
            .find_map(|(i, statement)| {
                matches!(statement, Statement::VariableDefinition { name, .. } if name.as_bytes() == binding).then_some(i)
            })
            .unwrap();
        let start = physical - usize::from(matches!(recipe.routes[0].recipe.state, State::Scalar));
        assert!(transition::check(&Reader::default(), &recipe.routes[0].recipe, &body, start, false).is_some());
        let digest = assignment(recipe, b"gen__mux_routes_digest");
        let FieldValue::DigestTemplates(order) = &mut digest.value else {
            panic!("expected a digest packed from individual templates")
        };
        assert_eq!(order, &[b"gen__pawn_template".to_vec(), b"gen__knight_template".to_vec()]);
        order.swap(0, 1);

        let Statement::VariableDefinition { expr: Some(expr), .. } = &mut body[physical] else { panic!("expected physical state") };
        let ExprKind::StructLiteral { fields, .. } = &mut expr.kind else { panic!("expected the state constructor") };
        let value = &mut fields.iter_mut().find(|field| field.name == "gen__mux_routes_digest").unwrap().expr;
        let ExprKind::Call { args, .. } = &mut value.kind else { panic!("expected the digest") };
        let ExprKind::Call { args, .. } = &mut args[0].kind else { panic!("expected the byte cast") };
        let ExprKind::Binary { left, right, .. } = &mut args[0].kind else { panic!("expected the concatenation") };
        std::mem::swap(left, right);

        let matched = transition::check(&Reader::default(), &recipe.routes[0].recipe, &body, start, false).unwrap();
        assert_eq!(matched.next, body.len());
        assert_eq!(transport::check(&facts.app, &facts.entries), Err(Failure { entry: index, route: 0 }));
        Ok(())
    });
}

#[test]
fn transport_compiler_gate_rejects_a_planner_carry_without_an_input_digest() {
    let sources = SourceSet::discover_inline("transport.ag".into(), ROUTES.to_owned()).unwrap();
    sources
        .with_resolved(|program| {
            let mut model = AppCompilationContext::from_resolved(&program, None, &Default::default(), &default_route_planner)?;
            let caller = model.types.names["Mux"];
            let target = model.types.names["Archive"];
            let transition = model.route_transitions.get_mut(&(caller, target)).unwrap();
            assert_eq!(transition.families_to_pack.len(), 1);
            transition.families_to_pack.clear();
            let plan = ActorOutputPlan::new(caller, model.actor_by_decl(caller)?, &model)?;
            model.output_plans.insert(caller, plan);
            let Err(error) = CompiledActors::from_model(&model) else { panic!("accepted an unavailable commitment") };
            assert!(error.message.contains("Mux::archive"), "{error}");
            assert!(error.message.contains("current route does not preserve destination routing fields"), "{error}");
            Ok(())
        })
        .unwrap();
}

#[test]
fn transport_requires_the_opening_and_its_input_commitment() {
    fixture(ROUTES, |model, compiled, mut facts| {
        let index = entry(model, &facts, "Lobby", "open_board");
        let id = facts.ids[index].actor;
        let original = compiled.format_actor(id)?;
        let edited = original.replace("require(blake3(byte[](gen__mux_routes)) == gen__mux_routes_digest);", "");
        assert_ne!(original, edited);
        let sil = parse_contract_ast(&edited).unwrap();
        let error = super::super::prelude::check_actor(model, id, &sil).unwrap_err();
        assert!(error.message.contains("entry template prelude"), "{error}");

        let entry = &mut facts.entries[index];
        let openings = std::mem::take(&mut entry.openings);
        assert_eq!(openings.len(), 1);
        assert!(!transport::edge(&facts.app, entry, &entry.routes[0]));
        entry.openings = openings;
        assert!(transport::edge(&facts.app, entry, &entry.routes[0]));

        let input = &mut facts.app.actors[entry.caller];
        input.fields.retain(|field| !matches!(field.role, Role::Commitment { .. }));
        assert!(!transport::edge(&facts.app, entry, &entry.routes[0]));
        Ok(())
    });
}

#[test]
fn transport_checks_all_selector_destinations_and_the_actual_table_order() {
    fixture(ROUTES, |model, _, mut facts| {
        let index = entry(model, &facts, "Mux", "choose");
        let entry = &mut facts.entries[index];
        let route = &mut entry.routes[0];
        let Destinations::Selector { variants, .. } = &route.destinations else { panic!("expected a selector route") };
        let [pawn, knight] = variants[..] else { panic!("expected two variants") };
        assert!(transport::edge(&facts.app, entry, &entry.routes[0]));

        let field = facts.app.actors[knight].fields.iter_mut().find(|field| field.name == b"gen__mux_template").unwrap();
        let Role::Template(actor) = &mut field.role else { panic!("expected a template slot") };
        let saved = *actor;
        *actor = pawn;
        let entry = &facts.entries[index];
        assert_eq!(transport::check(&facts.app, &facts.entries), Err(Failure { entry: index, route: 0 }));
        assert!(!transport::edge(&facts.app, entry, &entry.routes[0]));

        let field = facts.app.actors[knight].fields.iter_mut().find(|field| field.name == b"gen__mux_template").unwrap();
        field.role = Role::Template(saved);
        assert!(transport::edge(&facts.app, entry, &entry.routes[0]));

        let table = facts.app.actors[entry.caller].fields.iter_mut().find(|field| field.name == b"gen__mux_routes").unwrap();
        let Role::Table { actors, .. } = &mut table.role else { panic!("expected the physical table") };
        actors.swap(0, 1);
        assert!(!transport::edge(&facts.app, entry, &entry.routes[0]));
        Ok(())
    });
}

#[test]
fn transport_reports_a_failed_route_in_the_other_branch() {
    fixture(CHOICE, |model, _, mut facts| {
        let index = entry(model, &facts, "Lobby", "open_or_watch");
        let entry = &mut facts.entries[index];
        assert_eq!(entry.routes.len(), 2);
        assert!(transport::edge(&facts.app, entry, &entry.routes[0]));
        assert!(transport::edge(&facts.app, entry, &entry.routes[1]));
        let field =
            materialized(&mut entry.routes[1]).layout.fields.iter_mut().find(|field| field.name == b"gen__mux_routes").unwrap();
        field.value = FieldValue::Generated(b"gen__mux_routes_digest".to_vec());
        assert_eq!(transport::check(&facts.app, &facts.entries), Err(Failure { entry: index, route: 1 }));
        Ok(())
    });
}

#[test]
fn transport_rejects_using_another_family_on_the_same_state() {
    let source = ROUTES.replace(
        "app RouteStateBodies {",
        r#"
        actor enum SideMove { Rook; Bishop; }
        actor Rook owns BoardState { entry inspect() emits none { require(ply >= 0); } }
        actor Bishop owns BoardState { entry inspect() emits none { require(ply >= 0); } }
        actor Side owns BoardState {
            entry choose(SideMove next_actor) emits next: SideMove {
                unrestricted(next.value);
                BoardState value = { ply: ply + 1 };
                become next <- next_actor(value);
            }
        }
        app RouteStateBodies {
            actor Rook;
            actor Bishop;
            actor Side;
        "#,
    );
    fixture(&source, |model, _, mut facts| {
        let side = entry(model, &facts, "Side", "choose");
        let side = facts.entries[side].caller;
        let foreign = facts.app.actors[side].fields.iter().find(|field| matches!(field.role, Role::Table { .. })).unwrap();
        let name = foreign.name.clone();
        let Role::Table { family: foreign_family, .. } = &foreign.role else { unreachable!() };
        let foreign_family = foreign_family.clone();
        let index = entry(model, &facts, "Mux", "archive");
        let digest = assignment(&mut facts.entries[index], b"gen__mux_routes_digest");
        assert!(matches!(digest.value, FieldValue::DigestTable(_)));
        let correct = std::mem::replace(&mut digest.value, FieldValue::DigestTable(name));
        assert_eq!(transport::check(&facts.app, &facts.entries), Err(Failure { entry: index, route: 0 }));

        let entry = &mut facts.entries[index];
        assignment(entry, b"gen__mux_routes_digest").value = correct;
        assert!(transport::edge(&facts.app, entry, &entry.routes[0]));
        let input = facts.app.actors[entry.caller].fields.iter_mut().find(|field| field.name == b"gen__mux_routes").unwrap();
        let Role::Table { family, .. } = &mut input.role else { panic!("expected a table in the input cut") };
        *family = foreign_family;
        assert!(!transport::edge(&facts.app, entry, &entry.routes[0]));
        Ok(())
    });
}

#[test]
fn transport_checks_tables_packed_from_direct_templates_and_fixed_selectors() {
    fixture(&consumer(), |model, _, mut facts| {
        let unpack = entry(model, &facts, "Consumer", "unpack");
        let table = assignment(&mut facts.entries[unpack], b"gen__mux_routes");
        let FieldValue::TemplateTable { templates, .. } = &mut table.value else {
            panic!("expected a table from individual templates")
        };
        templates.swap(0, 1);
        assert_eq!(transport::check(&facts.app, &facts.entries), Err(Failure { entry: unpack, route: 0 }));
        Ok(())
    });

    let source = ROUTES.replace(
        "entry choose(MoveActor target) emits next: MoveActor {",
        "entry choose() emits next: MoveActor { MoveActor target = MoveActor::Pawn;",
    );
    fixture(&source, |model, _, mut facts| {
        let index = entry(model, &facts, "Mux", "choose");
        let route = &mut facts.entries[index].routes[0];
        let Destinations::Selector { fixed: Some(0), .. } = &route.destinations else { panic!("expected a fixed selector") };
        let selector = materialized(route).selector.as_mut().unwrap();
        assert!(matches!(selector.value, Ordinal::Fixed(0)));
        selector.value = Ordinal::Fixed(1);
        assert_eq!(transport::check(&facts.app, &facts.entries), Err(Failure { entry: index, route: 0 }));
        Ok(())
    });
}
