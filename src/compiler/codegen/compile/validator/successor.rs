//! Top-level, single-output become clauses. A successful entry must check
//! the declared output with the right script or actor template. The state
//! expression, template provenance and the contents of any input proof are
//! separate obligations. Selector routes are checked against the table later.
use silverscript_lang::ast::{BinaryOp, ContractAst, Expr, ExprKind, FunctionAst, IndexedIntrospectionKind as Read, Statement};

use super::{active, binding, unary_call};
use crate::compiler::codegen::sil::{
    fixed_actor_spk_const_name, fixed_actor_spk_name, hidden_output_idx_name, hidden_template_name, hidden_witness_prefix_len_name,
    hidden_witness_prefix_name, hidden_witness_suffix_len_name, hidden_witness_suffix_name,
};
use crate::compiler::model::{AppCompilationContext, BoundRouteActor, EntryModel, ResolvedSuccessor};
use crate::compiler::syntax::{AuthoredEntryStatement, AuthoredSuccessor};

fn named(expr: &Expr<'_>, id: &str) -> bool {
    matches!(&expr.kind,ExprKind::Identifier(name) if name==id)
}

enum Proof<'a> {
    SameScript,
    Fixed(&'a str),
    CurrentState,
    Template(&'a str),
}

impl Proof<'_> {
    fn matches(&self, stmt: &Statement<'_>, index: &str) -> bool {
        match stmt {
            Statement::Require { expr, .. } => {
                let ExprKind::Binary { op: BinaryOp::Eq, left, right } = &expr.kind else { return false };
                let ExprKind::IndexedIntrospection { kind: Read::OutputScriptPubKey, index: out, .. } = &left.kind else {
                    return false;
                };
                named(out, index)
                    && match self {
                        Self::SameScript => {
                            matches!(&right.kind,ExprKind::IndexedIntrospection{kind:Read::InputScriptPubKey,index,..} if active(index))
                        }
                        Self::Fixed(actor) => unary_call(right, "byte[]").is_some_and(|e| named(e, &fixed_actor_spk_name(actor))),
                        _ => false,
                    }
            }
            Statement::FunctionCall { name, args, .. } => match (self, name.as_str(), args.as_slice()) {
                (Self::CurrentState, "validateOutputState", [out, _]) => named(out, index),
                (Self::Template(actor), "validateOutputStateWithTemplate", [out, _, prefix, suffix, template]) => {
                    named(out, index)
                        && named(prefix, &hidden_witness_prefix_name(actor))
                        && named(suffix, &hidden_witness_suffix_name(actor))
                        && named(template, &hidden_template_name(actor))
                }
                (Self::Template(actor), "validateOutputStateWithInputTemplate", [out, _, _, prefix, suffix, template]) => {
                    named(out, index)
                        && named(prefix, &hidden_witness_prefix_len_name(actor))
                        && named(suffix, &hidden_witness_suffix_len_name(actor))
                        && named(template, &hidden_template_name(actor))
                }
                _ => false,
            },
            _ => false,
        }
    }
}

pub(super) fn check(
    model: &AppCompilationContext<'_>,
    entry: &EntryModel<'_>,
    authored: &[AuthoredEntryStatement<'_>],
    sil: &ContractAst<'_>,
    target: &FunctionAst<'_>,
) -> Option<()> {
    for stmt in authored {
        let AuthoredEntryStatement::Become { routes, .. } = stmt else { continue };
        for route in routes {
            let [output] = route.output.segments.as_slice() else { return None };
            let proof = match &route.successor {
                AuthoredSuccessor::SelfRef { .. } => Proof::SameScript,
                AuthoredSuccessor::Constructed { many: true, .. } => continue,
                AuthoredSuccessor::Constructed { many: false, .. } => {
                    let ResolvedSuccessor::Constructed { bound: Some(bound), .. } = &entry.route(route.id)?.successor else {
                        return None;
                    };
                    let BoundRouteActor::Fixed(id) = bound.actor_target else { continue };
                    let actor = model.app_actors.name(id)?;
                    match (id == entry.id.actor, model.has_empty_physical_layout(id).ok()?) {
                        (true, true) => Proof::SameScript,
                        (true, false) => Proof::CurrentState,
                        (false, true) => Proof::Fixed(actor),
                        (false, false) => Proof::Template(actor),
                    }
                }
            };
            let index = hidden_output_idx_name(output);
            let (bound, _) = binding(&target.body, &index, "int")?;
            if let Proof::Fixed(actor) = proof {
                // The completed artifact check compares the constant bytes to
                // the target bytecode. Check the connection to that constant.
                let key = fixed_actor_spk_const_name(actor);
                let constant = sil.constants.iter().find(|c| c.name == key)?;
                let (at, value) = binding(&target.body, &fixed_actor_spk_name(actor), &constant.type_ref.type_name())?;
                if at >= bound || !named(value, &key) || !target.body.iter().all(|s| super::preserves(s, &key)) {
                    return None;
                }
            }
            if !target.body[bound + 1..].iter().any(|s| proof.matches(s, &index)) {
                return None;
            }
        }
    }
    Some(())
}

#[test]
fn direct_successor_needs_the_expected_check_on_the_declared_output() {
    use super::{AppCompilationContext, CompiledActors, PathBuf, SourceSet, default_route_planner, parse_contract_ast};
    let verify = |source: &str, actor: &str, edits: &[(&str, &str)]| {
        let sources = SourceSet::discover_inline(PathBuf::from("outputs.ag"), source.to_owned()).unwrap();
        sources
            .with_resolved(|program| {
                let model = AppCompilationContext::from_resolved(&program, None, &Default::default(), &default_route_planner)?;
                let compiled = CompiledActors::from_model(&model)?;
                let id = model.types.names[actor];
                let original = compiled.format_actor(id)?;
                super::check_actor(&model, id, &parse_contract_ast(&original).unwrap())?;
                for &(from, to) in edits {
                    let changed = original.replacen(from, to, 1);
                    assert_ne!(original, changed, "mutation missed {from}");
                    let error = super::check_actor(&model, id, &parse_contract_ast(&changed).unwrap()).unwrap_err();
                    assert!(error.message.contains("successor"), "{error}");
                }
                Ok(())
            })
            .unwrap();
    };
    let counter = include_str!("../../../../../tests/fixtures/emit/single_actor_self_consume/app.ag");
    let current = "validateOutputState(gen__next_output_idx, next_state);";
    verify(
        counter,
        "Counter",
        &[
            (current, ""),
            (current, "if (false) { validateOutputState(gen__next_output_idx, next_state); }"),
            (current, "validateOutputState(0, next_state);"),
        ],
    );
    let same = "actor Wallet { entry renew() emits next: Wallet { require(next.value == self.value); become next <- self; } } app Test { actor Wallet; }";
    verify(same, "Wallet", &[("tx.inputs[this.activeInputIndex].scriptPubKey", "tx.inputs[0].scriptPubKey")]);
    verify(
        include_str!("../../../../../tests/fixtures/runtime/context_fixed_actor_scripts/app.ag"),
        "Controller",
        &[("byte[](gen__note_fixed_spk)", "byte[](gen__other_fixed_spk)")],
    );
    verify(
        include_str!("../../../../../examples/route_state_bodies.ag"),
        "Archive",
        &[("gen__pawn_template\n", "gen__knight_template\n")],
    );
    verify(
        include_str!("../../../../../tests/fixtures/emit/input_template_route_reuse/app.ag"),
        "Controller",
        &[("validateOutputStateWithInputTemplate(", "wrongProof(")],
    );
}
