use super::*;
use crate::compiler::{loader::SourceSet, model::default_route_planner};

const LABEL: &str = "structs.ag";
const SOURCE: &str = r#"
    state Pair { int left; int right; }
    state Same { int left; int right; }
    state Capsule { int nonce; virtual detail; }
    state Expanded expands Capsule { detail: Pair; }
    state Hidden { virtual reserved; }
    state ExpansionOnly expands Hidden { reserved: Pair; }
    state Nested { Pair pair; Expanded item; }
    state Shapes { byte[3] payload; p2sh destination; actor_type<Pair> owner; }
    state ReaderState { int count; }

    actor Vault owns Expanded {
        entry hold() emits none { require(nonce >= 0); }
    }
    actor Reader owns ReaderState {
        entry inspect() consumes { vault: Vault, } emits next: Reader {
            require(vault.nonce >= 0);
            unrestricted(next.value);
            become next <- self;
        }
    }
    actor Audit owns Pair {
        entry inspect(Expanded value) emits none { require(value.detail.left >= 0); }
    }
    app Test { actor Vault; actor Reader; actor Audit; }
"#;

#[test]
fn artifact_structs_cover_merged_rows_and_source_storage() {
    let valid = crate::compile_inline(LABEL, SOURCE).unwrap();
    let sources = SourceSet::discover_inline(LABEL.into(), SOURCE.to_owned()).unwrap();
    sources
        .with_resolved(|program| {
            let model = AppCompilationContext::from_resolved(&program, None, &Default::default(), &default_route_planner)?;
            let actors = CompiledActors::from_model(&model)?;
            let audit = actors.contract(model.types.names["Audit"])?;
            let nested = audit.structs.iter().find(|row| row.name == "Nested").unwrap();
            assert_eq!(nested.fields[0].type_ref.base, sil::TypeBase::Custom("State".to_string()));
            assert_eq!(valid.sil_abi.structs["Nested"].fields[0].ty, TypeArtifact::Struct { name: "Pair".to_string() });
            assert_eq!(valid.sil_abi.structs["Expanded"].fields[1].ty, TypeArtifact::Struct { name: "Pair".to_string() });
            assert_eq!(valid.sil_abi.structs["Gen__PhysicalExpanded"].fields[1].ty, TypeArtifact::FixedBytes { len: 32 });
            assert!(!valid.sil_abi.structs.contains_key("Hidden"));
            assert!(valid.argent.states["Hidden"].fields[0].virtual_slot);
            assert_eq!(valid.argent.states["ExpansionOnly"], valid.argent.states["Hidden"]);
            actors.check_artifact_structs(&model, &valid)?;

            let rejects = |kind: &str, change: fn(&mut Artifact)| {
                let mut bad = valid.clone();
                change(&mut bad);
                let error = actors.check_artifact_structs(&model, &bad).unwrap_err();
                assert!(error.message.contains(kind), "{error}");
            };
            rejects("Sil ABI", |a| a.sil_abi.structs.get_mut("Pair").unwrap().fields.swap(0, 1));
            rejects("Sil ABI", |a| {
                let fields = &mut a.sil_abi.structs.get_mut("Same").unwrap().fields;
                fields[1] = fields[0].clone();
            });
            rejects("Sil ABI", |a| {
                a.sil_abi.structs.get_mut("Expanded").unwrap().fields[1].ty = TypeArtifact::Struct { name: "Same".to_string() };
            });
            rejects("Sil ABI", |a| {
                a.sil_abi.structs.get_mut("Nested").unwrap().fields[0].ty = TypeArtifact::Struct { name: "State".to_string() };
            });
            rejects("Sil ABI", |a| {
                a.sil_abi.structs.get_mut("Shapes").unwrap().fields[0].ty = TypeArtifact::FixedBytes { len: 4 };
            });
            rejects("Sil ABI", |a| {
                a.sil_abi.structs.get_mut("Gen__PhysicalExpanded").unwrap().fields[1].ty =
                    TypeArtifact::FixedArray { item: Box::new(TypeArtifact::Byte), len: 32 };
            });
            rejects("Sil ABI", |a| {
                a.sil_abi.structs.remove("Same");
            });
            rejects("Sil ABI", |a| {
                a.sil_abi.structs.insert("Spurious".to_string(), a.sil_abi.structs["Same"].clone());
            });

            rejects("Argent state", |a| a.argent.states.get_mut("Same").unwrap().fields.swap(0, 1));
            rejects("Argent state", |a| {
                a.argent.states.get_mut("Hidden").unwrap().fields[0].virtual_slot = false;
            });
            rejects("Argent state", |a| {
                a.argent.states.get_mut("ExpansionOnly").unwrap().fields.clear();
            });
            rejects("Argent state", |a| {
                a.argent.states.get_mut("Shapes").unwrap().fields[2].source_type.as_mut().unwrap().actor_state =
                    Some("Same".to_string());
            });
            rejects("Argent state", |a| {
                a.argent.states.get_mut("Shapes").unwrap().fields[1].ty = TypeArtifact::Bytes;
            });
            rejects("Argent state", |a| {
                let row = a.argent.states.remove("Same").unwrap();
                a.argent.states.insert("SameRenamed".to_string(), row);
            });
            Ok(())
        })
        .unwrap();
}

#[test]
fn equal_rows_require_equal_ordered_physical_identities() {
    let sources = [SourceRow { name: bytes("Payload"), base: None, fields: Vec::new() }];
    let argent = [ArgentRow { name: bytes("Payload"), fields: Vec::new() }];
    let sil_rows = [WireRow {
        name: bytes("Physical"),
        fields: [wire_field("left", &TypeArtifact::Int), wire_field("right", &TypeArtifact::Int)].into(),
    }];

    let contract = || Contract {
        source: 0,
        runtime: Vec::new(),
        structs: vec![SilRow {
            name: bytes("Physical"),
            fields: ["left", "right"]
                .into_iter()
                .map(|name| SilField { name: bytes(name), base: Base { name: bytes("int"), primitive: true }, dimensions: Vec::new() })
                .collect(),
        }],
        physical: vec![PhysicalBinding { name: bytes("Physical"), source: 0, fields: vec![0, 1] }],
    };
    let mut contracts = [contract(), contract()];
    assert_eq!(structs::check(&sources, &contracts, &sil_rows, &argent), Ok(()));
    contracts[1].physical[0].fields.swap(0, 1);
    assert_eq!(structs::check(&sources, &contracts, &sil_rows, &argent), Err(Error::SilContract(1)));
}
