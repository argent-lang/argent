use super::{AppCompilationContext, PathBuf, Reader, Result, SourceSet, default_route_planner, parse_contract_ast};
use crate::compiler::codegen::compile::validator::access::environment;
use crate::compiler::model::{EntryModel, InteractionId};
use crate::compiler::syntax::AuthoredEntryStatement;
use argent_validator::check::access::{self, Environment, Error};
use argent_validator::check::terms::Tree;
use silverscript_lang::ast::{Expr, ExprKind, Statement};

fn with_entry(text: &str, name: &str, test: impl FnOnce(&AppCompilationContext<'_>, &EntryModel<'_>) -> Result<()>) {
    let sources = SourceSet::discover_inline(PathBuf::from("entry-access.ag"), text.to_owned()).unwrap();
    sources
        .with_resolved(|program| {
            let model = AppCompilationContext::from_resolved(&program, None, &Default::default(), &default_route_planner)?;
            let (_, entry) = model.entries_in_app_order().find(|(_, e)| e.source().name == name).unwrap();
            test(&model, entry)
        })
        .unwrap();
}

fn initializer<'a, 'i>(body: &'a [AuthoredEntryStatement<'i>], name: &str) -> &'a Expr<'i> {
    body.iter()
        .find_map(|statement| {
            let AuthoredEntryStatement::Sil(statement) = statement else { return None };
            match statement.as_ref() {
                Statement::VariableDefinition { name: binding, expr, .. } if binding == name => expr.as_ref(),
                _ => None,
            }
        })
        .unwrap_or_else(|| panic!("missing initializer {name}"))
}

fn target(text: &str, check: impl FnOnce(&Expr<'_>)) {
    let expr = silverscript_lang::ast::parse_expression_ast(text).unwrap_or_else(|error| panic!("{text}\n{error}"));
    check(&expr);
}

fn expression(env: &Environment, source: &Expr<'_>, valid: &str, invalid: &str, reason: Error, pairs: usize) {
    target(valid, |target| {
        let a = Reader::default();
        let matched = access::check(&a, env, source, target).unwrap().unwrap();
        assert_eq!(usize::from(matched.pair.is_some()) + matched.child_pairs.len(), pairs);
        for pair in matched.child_pairs {
            assert!(access::child_pair(&a, source, target, pair).is_some());
        }
    });
    target(invalid, |target| {
        assert_eq!(access::check(&Reader::default(), env, source, target).err(), Some(reason), "{invalid}");
    });
}

#[test]
fn entry_access_rejects_peer_substitution_with_a_poisoned_emitter_use_map() {
    let source = r#"
        state BatchState { cov_id first_id; cov_id second_id; }
        state ItemState { int amount; }
        actor Batch owns BatchState {
            entry verify(ItemState snapshot)
            consumes { a: Item, b: Item, }
            observes first by self.first_id {
                inputs { head: Item, tail: Item, }
            }
            observes second by self.second_id {
                inputs { head: Item, }
            }
            emits none {
                int active = self.value;
                int consumed = a.value;
                int observed_member = first . inputs . head.value;
                int observed_group = first.inputs.head.value;
                int ordinary = snapshot.amount;
                require(active + consumed + observed_member + observed_group + ordinary > 0);
            }
        }
        actor Item owns ItemState {
            entry hold() emits none { require(amount >= 0); }
        }
        app Test { actor Batch; actor Item; }
    "#;
    SourceSet::discover_inline(PathBuf::from("peer-substitution.ag"), source.to_owned())
        .unwrap()
        .with_resolved(|program| {
            let mut model = AppCompilationContext::from_resolved(&program, None, &Default::default(), &default_route_planner)?;
            let (_, entry) = model.entries_in_app_order().find(|(_, entry)| entry.source().name == "verify").unwrap();
            let entry = entry.id;
            let body = program.entry_body(entry)?;
            let plan = model.input_plans.get_mut(&entry).unwrap();
            let a = plan.consumed(InteractionId::CurrentInput(0))?.id;
            let b = plan.consumed(InteractionId::CurrentInput(1))?.id;
            let first_head = plan.observed(InteractionId::ObservedInput { observe: 0, input: 0 })?.id;
            let first_tail = plan.observed(InteractionId::ObservedInput { observe: 0, input: 1 })?.id;
            let second_head = plan.observed(InteractionId::ObservedInput { observe: 1, input: 0 })?.id;
            let cases = [
                ("active", plan.active().id, b, "this.activeInputIndex", "gen__b_input_idx"),
                ("consumed", a, b, "gen__a_input_idx", "gen__b_input_idx"),
                ("observed_member", first_head, first_tail, "gen__first_head_input_idx", "gen__first_tail_input_idx"),
                ("observed_group", first_head, second_head, "gen__first_head_input_idx", "gen__second_head_input_idx"),
            ];
            for (name, original, replacement, _, _) in cases {
                let ExprKind::FieldAccess { source: handle, .. } = &initializer(body, name).kind else {
                    panic!("missing input access")
                };
                let site = (handle.span.start(), handle.span.end());
                assert_eq!(plan.reference_uses.insert(site, replacement), Some(original));
            }
            let ordinary = initializer(body, "ordinary");
            let ExprKind::FieldAccess { source: local, .. } = &ordinary.kind else { panic!("missing ordinary field access") };
            let local_site = (local.span.start(), local.span.end());
            assert_eq!(plan.reference_uses.insert(local_site, a), None);

            let env = environment(&model, entry)?;
            assert!(access::check(&Reader::default(), &env, ordinary, ordinary).unwrap().is_none());
            for (name, _, _, valid, invalid) in cases {
                expression(
                    &env,
                    initializer(body, name),
                    &format!("tx.inputs[{valid}].value"),
                    &format!("tx.inputs[{invalid}].value"),
                    Error::Input,
                    0,
                );
            }
            Ok(())
        })
        .unwrap();
}

#[test]
fn entry_access_checks_bound_inputs_and_checked_index_operands() {
    let source = r#"
        const int SIZE = 1;
        state BatchState { int total; }
        state ItemState { int amount; bool ready; }

        actor Batch owns BatchState {
            entry verify(int idx, ItemState unrelated)
            consumes { head: Item, items: Item[1..=3], }
            emits none {
                int active = self.value;
                cov_id own = self.cov_id;
                int direct = total;
                int singleton = head.amount;
                int count = items.length;
                int first = items[0].value;
                int later = items[idx].value;
                cov_id owner = items[idx].cov_id;
                bool ready = items[0].ready;
                ItemState found = state(items[idx]);
                ItemState built = ItemState { ready: true, amount: idx };
                ItemState[SIZE] typed = ItemState[SIZE] { built };
                byte[32] hash = digest(state(items[idx]));
                int ordinary = unrelated.amount;
                require(first <= later);
            }
        }
        actor Item owns ItemState {}
        app Test { actor Batch; actor Item; }
    "#;
    with_entry(source, "verify", |model, entry| {
        let env = environment(model, entry.id)?;
        let body = model.resolution.entry_body(entry.id)?;
        let read = |name| initializer(body, name);
        for (name, valid, altered, reason, pairs) in [
            ("active", "tx.inputs[this.activeInputIndex].value", "tx.inputs[0].value", Error::Input, 0),
            ("own", "OpInputCovenantId(this.activeInputIndex)", "OpInputCovenantId(1)", Error::Input, 0),
            ("direct", "total", "another", Error::Input, 0),
            ("singleton", "gen__head_state.amount", "gen__head_state.ready", Error::Input, 0),
            ("count", "gen__items_count", "gen__other_count", Error::Input, 0),
            (
                "first",
                "tx.inputs[OpCovInputIdx(gen__cov_id, 2 + 0)].value",
                "tx.inputs[OpCovInputIdx(gen__cov_id, 1 + 0)].value",
                Error::Input,
                1,
            ),
            (
                "later",
                "tx.inputs[OpCovInputIdx(gen__cov_id, 2 + gen__checked_range_index(idx, gen__items_count))].value",
                "tx.inputs[OpCovInputIdx(gen__cov_id, 2 + idx)].value",
                Error::Input,
                1,
            ),
            (
                "owner",
                "OpInputCovenantId(OpCovInputIdx(gen__cov_id, 2 + gen__checked_range_index(idx, gen__items_count)))",
                "OpInputCovenantId(OpCovInputIdx(gen__cov_id, 2 + gen__checked_range_index(idx, gen__other_count)))",
                Error::Input,
                1,
            ),
            ("ready", "gen__items_authored_states[0].ready", "gen__items_ready_values[0]", Error::Input, 1),
            (
                "found",
                "gen__items_authored_states[gen__checked_range_index(idx, gen__items_count)]",
                "gen__items_authored_states[idx]",
                Error::State,
                1,
            ),
            ("built", "ItemState { amount: idx, ready: true }", "ItemState { ready: true, amount: idx }", Error::State, 2),
            ("typed", "ItemState[SIZE] { built }", "ItemState[OTHER] { built }", Error::State, 1),
            (
                "hash",
                "gen__digest_ItemState(gen__items_authored_states[gen__checked_range_index(idx, gen__items_count)])",
                "gen__digest_BatchState(gen__items_authored_states[gen__checked_range_index(idx, gen__items_count)])",
                Error::Digest,
                1,
            ),
        ] {
            expression(&env, read(name), valid, altered, reason, pairs);
        }

        let a = Reader::default();
        assert!(access::check(&a, &env, read("ordinary"), read("ordinary")).unwrap().is_none());
        target("tx.inputs[OpCovInputIdx(gen__cov_id, 2 + gen__checked_range_index(other, gen__items_count))].value", |target| {
            let source = read("later");
            let matched = access::check(&a, &env, source, target).unwrap().unwrap();
            assert!(matched.checked_index_helper);
            let (authored_index, retained_index) = matched.pair.unwrap();
            assert_eq!(a.head(authored_index).name, b"idx");
            assert_eq!(a.head(retained_index).name, b"other");
        });

        let ExprKind::FieldAccess { source, .. } = &read("later").kind else { panic!("missing indexed input") };
        target("OpCovInputIdx(gen__cov_id, 2 + gen__checked_range_index(idx, gen__items_count))", |retained| {
            let matched = access::check_dispatch_input(&a, &env, source, retained).unwrap().unwrap();
            assert!(matched.checked_index_helper);
        });
        target("OpCovOutputIdx(gen__cov_id, 2 + gen__checked_range_index(idx, gen__items_count))", |retained| {
            assert_eq!(access::check_dispatch_input(&a, &env, source, retained).err(), Some(Error::Index));
        });
        target("gen__digest_ItemState(gen__items_authored_states[gen__checked_range_index(idx, gen__items_count)])", |retained| {
            let matched = access::check(&a, &env, read("hash"), retained).unwrap().unwrap();
            assert_eq!(env.states[matched.digest_helper.unwrap()].digest_helper, b"gen__digest_ItemState");
            let (value, cache) = matched.pair.unwrap();
            let state = access::check(&a, &env, value, cache).unwrap().unwrap();
            assert!(state.checked_index_helper);
            let (source_index, target_index) = state.pair.unwrap();
            assert_eq!(a.head(source_index).name, b"idx");
            assert_eq!(a.head(target_index).name, b"idx");
        });
        Ok(())
    });
}

#[test]
fn entry_access_checks_an_empty_state_digest() {
    let source = r#"
        state Empty {}
        actor EmptyActor owns Empty {
            entry verify(byte[32] expected) emits none {
                byte[32] actual = digest(state(self));
                require(actual == expected);
            }
        }
        app Test { actor EmptyActor; }
    "#;
    with_entry(source, "verify", |model, entry| {
        let env = environment(model, entry.id)?;
        let body = model.resolution.entry_body(entry.id)?;
        let source = initializer(body, "actual");
        let bytes = Expr::call("byte[]", vec![Expr::bytes(Vec::new())]);
        let retained = Expr::call("blake3", vec![bytes]);
        assert!(access::check(&Reader::default(), &env, source, &retained).unwrap().is_some());
        let packed = Expr::call("byte[]", vec![Expr::bytes(vec![0])]);
        let nonempty = Expr::call("blake3", vec![packed]);
        assert_eq!(access::check(&Reader::default(), &env, source, &nonempty).err(), Some(Error::Digest));
        Ok(())
    });
}

#[test]
fn entry_access_checks_expansion_projections_and_digest_layout() {
    let source = r#"
        state Storage { int nonce; virtual detail; }
        state Details { int count; }
        state Expanded expands Storage { detail: Details; }
        fn copy_detail(Details value) -> Details { return value; }
        actor Vault owns Expanded {
            entry verify() emits none {
                Expanded snapshot = state(self);
                Details opened = self.detail;
                int component = detail.count;
                int explicit = self.detail.count;
                byte[32] direct = digest(state(self));
                byte[32] local = digest(snapshot);
                byte[32] reopened = digest(copy_detail(opened));
            }
        }
        app Test { actor Vault; }
    "#;
    with_entry(source, "verify", |model, entry| {
        let env = environment(model, entry.id)?;
        let body = model.resolution.entry_body(entry.id)?;
        let constructor = "Expanded { nonce: nonce, detail: Details { count: gen__detail_count } }";
        let local = "blake3(byte[]((snapshot.nonce as byte[8]) + byte[](blake3(byte[](snapshot.detail.count as byte[8])))))";
        for (name, valid, altered, reason, pairs) in [
            ("snapshot", constructor, "Expanded { nonce: nonce, detail: detail }", Error::State, 0),
            ("opened", "Details { count: gen__detail_count }", "Details { count: detail }", Error::Input, 0),
            ("component", "gen__detail_count", "detail.count", Error::Input, 0),
            ("explicit", "gen__detail_count", "detail.count", Error::Input, 0),
            (
                "direct",
                "blake3(byte[]((nonce as byte[8]) + byte[](detail)))",
                "blake3(byte[](byte[](detail) + (nonce as byte[8])))",
                Error::Digest,
                0,
            ),
            (
                "local",
                local,
                "blake3(byte[]((snapshot.nonce as byte[8]) + byte[](blake3(byte[](substitute.detail.count as byte[8])))))",
                Error::Digest,
                1,
            ),
            ("reopened", "gen__digest_Details(copy_detail(opened))", "gen__digest_Expanded(copy_detail(opened))", Error::Digest, 1),
        ] {
            expression(&env, initializer(body, name), valid, altered, reason, pairs);
        }
        Ok(())
    });
}

#[test]
fn entry_access_checks_current_observed_and_spawned_output_locations() {
    let current = include_str!("../../../../../../tests/fixtures/emit/entry_range_outputs/app.ag").replace(
        "AccountState first_state =",
        "int count = next.length; int ranged = next[count - 1].value; int singleton = first.value; AccountState first_state =",
    );
    with_entry(&current, "distribute", |model, entry| {
        let env = environment(model, entry.id)?;
        let body = model.resolution.entry_body(entry.id)?;
        expression(&env, initializer(body, "count"), "gen__next_output_count", "gen__next_count", Error::Output, 0);
        expression(
            &env,
            initializer(body, "ranged"),
            "tx.outputs[OpAuthOutputIdx(this.activeInputIndex, 1 + gen__checked_range_index(count - 1, gen__next_output_count))].value",
            "tx.outputs[OpAuthOutputIdx(0, 1 + gen__checked_range_index(count - 1, gen__next_output_count))].value",
            Error::Output,
            1,
        );
        expression(
            &env,
            initializer(body, "singleton"),
            "tx.outputs[gen__first_output_idx].value",
            "tx.outputs[gen__last_output_idx].value",
            Error::Output,
            0,
        );
        Ok(())
    });

    let observed = include_str!("../../../../../../tests/fixtures/emit/observed_input_output_ranges/app.ag").replace(
        "require(remote.inputs.assets[0].amount > 0);",
        r#"
        int count = remote.outputs.assets.length;
        int singleton = remote.outputs.head.value;
        int ranged = remote.outputs.assets[0].value;
        int input = remote.inputs.assets[0].value;
        int amount = remote.inputs.assets[0].amount;
        "#,
    );
    with_entry(&observed, "inspect", |model, entry| {
        let env = environment(model, entry.id)?;
        let body = model.resolution.entry_body(entry.id)?;
        for (name, valid, invalid, reason, pairs) in [
            ("count", "gen__0_observed_output_1_assets_output_count", "gen__0_observed_1_assets_count", Error::Output, 0),
            (
                "singleton",
                "tx.outputs[gen__remote_head_output_idx].value",
                "tx.outputs[gen__remote_head_input_idx].value",
                Error::Output,
                0,
            ),
            (
                "ranged",
                "tx.outputs[OpCovOutputIdx(gen__remote_cov_id, 1 + gen__checked_range_index(0, gen__0_observed_output_1_assets_output_count))].value",
                "tx.outputs[OpCovOutputIdx(gen__remote_cov_id, 1 + 0)].value",
                Error::Output,
                1,
            ),
            (
                "input",
                "tx.inputs[OpCovInputIdx(gen__remote_cov_id, 1 + 0)].value",
                "tx.inputs[OpCovInputIdx(gen__cov_id, 1 + 0)].value",
                Error::Input,
                1,
            ),
            (
                "amount",
                "gen__0_observed_1_assets_authored_states[0].amount",
                "gen__0_observed_1_assets_authored_states[0].tag",
                Error::Input,
                1,
            ),
        ] {
            expression(&env, initializer(body, name), valid, invalid, reason, pairs);
        }
        Ok(())
    });

    let spawned = include_str!("../../../../../../tests/fixtures/emit/spawn_ranges/app.ag").replace(
        "require(mixed.outputs.head.value == 500);",
        r#"
        int count = mixed.outputs.items.length;
        int ranged = mixed.outputs.items[0].value;
        int singleton = mixed.outputs.head.value;
        require(singleton == 500);
        "#,
    );
    with_entry(&spawned, "launch", |model, entry| {
        let env = environment(model, entry.id)?;
        let body = model.resolution.entry_body(entry.id)?;
        expression(
            &env,
            initializer(body, "count"),
            "gen__1_spawned_output_1_items_output_count",
            "gen__0_spawned_output_0_items_output_count",
            Error::Output,
            0,
        );
        expression(
            &env,
            initializer(body, "ranged"),
            "tx.outputs[gen__1_spawned_output_1_items_output_indices[gen__checked_range_index(0, gen__1_spawned_output_1_items_output_count)]].value",
            "tx.outputs[gen__0_spawned_output_0_items_output_indices[gen__checked_range_index(0, gen__1_spawned_output_1_items_output_count)]].value",
            Error::Output,
            1,
        );
        expression(
            &env,
            initializer(body, "singleton"),
            "tx.outputs[gen__mixed_head_output_idx].value",
            "tx.outputs[gen__leading_head_output_idx].value",
            Error::Output,
            0,
        );
        Ok(())
    });
}

#[test]
fn entry_access_checks_dynamic_scripts_and_partial_state_caches() {
    let dynamic = include_str!("../../../../../../examples/open_lineage/vault_v1.ag")
        .replace("int i = this.activeInputIndex;", "byte[] script = next.scriptPubKey; int i = this.activeInputIndex;");
    with_entry(&dynamic, "upgrade", |model, entry| {
        let env = environment(model, entry.id)?;
        let body = model.resolution.entry_body(entry.id)?;
        expression(
            &env,
            initializer(body, "script"),
            "tx.outputs[gen__next_output_idx].scriptPubKey",
            "tx.outputs[gen__next_output_idx].value",
            Error::Output,
            0,
        );
        Ok(())
    });

    let partial = r#"
        state BatchState { int batch; }
        state Storage { int nonce; virtual detail; }
        state Details { int count; }
        state Expanded expands Storage { detail: Details; }
        actor Batch owns BatchState {
            entry verify() consumes { vaults: Vault[1..=2], } emits none {
                int nonce = vaults[0].nonce;
                require(nonce >= 0);
            }
        }
        actor Vault owns Expanded {
            entry inspect() emits none { require(nonce >= 0); }
        }
        app Test { actor Batch; actor Vault; }
    "#;
    with_entry(partial, "verify", |model, entry| {
        let env = environment(model, entry.id)?;
        let body = model.resolution.entry_body(entry.id)?;
        expression(
            &env,
            initializer(body, "nonce"),
            "gen__vaults_nonce_values[0]",
            "gen__vaults_authored_states[0].nonce",
            Error::Input,
            1,
        );
        let mut unavailable = initializer(body, "nonce").clone();
        let ExprKind::FieldAccess { field, .. } = &mut unavailable.kind else { panic!("missing projection") };
        *field = String::from("detail");
        target("gen__vaults_detail_values[0]", |retained| {
            assert_eq!(access::check(&Reader::default(), &env, &unavailable, retained).err(), Some(Error::Input));
        });
        Ok(())
    });
}

#[test]
fn entry_access_checks_index_and_digest_helper_bodies() {
    let a = Reader::default();
    let range = r#"
        contract Target() {
            function gen__checked_range_index(int gen__range_index, int gen__range_count): int {
                require(gen__range_index >= 0);
                require(gen__range_index < gen__range_count);
                return gen__range_index;
            }
        }
    "#;
    assert!(access::check_index_body(&a, &parse_contract_ast(range).unwrap().functions[0]));
    for (from, to) in [(" < ", " <= "), (">= 0", ">= 1"), ("return gen__range_index;", "return gen__range_count;")] {
        let changed = range.replace(from, to);
        assert!(!access::check_index_body(&a, &parse_contract_ast(&changed).unwrap().functions[0]));
    }
    let source = r#"
        state Saved { int count; bool flag; }
        actor Counter owns Saved {
            entry verify(byte[32] expected) emits none { require(digest(state(self)) == expected); }
        }
        app Test { actor Counter; }
    "#;
    with_entry(source, "verify", |model, entry| {
        let env = environment(model, entry.id)?;
        let state = env.inputs[0].state;
        let digest = r#"
            contract Target() {
                function gen__digest_Saved(State value): byte[32] {
                    return blake3(byte[]((value.count as byte[8]) + ((value.flag as int) as byte[1])));
                }
            }
        "#;
        let compiled = parse_contract_ast(digest).unwrap();
        assert!(access::check_digest_body(&a, &env, state, &compiled.functions[0]));
        for (from, to) in [("State value", "Saved value"), ("value.count", "other.count"), ("byte[8]", "byte[4]")] {
            let changed = digest.replace(from, to);
            assert!(!access::check_digest_body(&a, &env, state, &parse_contract_ast(&changed).unwrap().functions[0]));
        }
        Ok(())
    });
}
