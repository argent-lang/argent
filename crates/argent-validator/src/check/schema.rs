//! Exact declarations of contract-local Sil state structs.

use alloc::vec::Vec;

mod types;
pub use types::{Base, Dimension, FieldType, SilBase};

pub trait Syntax {
    type Struct;
    type Field;
    type Dim;

    fn name<'a>(&self, item: &'a Self::Struct) -> &'a [u8];
    fn fields<'a>(&self, item: &'a Self::Struct) -> &'a [Self::Field];
    fn field<'a>(&self, field: &'a Self::Field) -> (&'a [u8], SilBase<'a>, &'a [Self::Dim]);
    fn dimension(&self, dim: &Self::Dim) -> Dimension;
}

/// Source identities index the declarations. Target identities index the
/// physical plan. Neither is derived from its allocated Sil name.
#[derive(Clone, Copy)]
pub enum Representation {
    State,
    Source(usize),
    Storage(usize),
    Target(usize),
}

#[derive(Clone, Copy)]
pub struct Source {
    pub expanded: bool,
    pub planned: Representation,
}

#[derive(Clone, Copy)]
pub struct SourceField<'a> {
    pub name: &'a [u8],
    pub ty: FieldType<'a>,
    pub virtual_slot: bool,
    pub digest: Option<usize>,
}

#[derive(Clone, Copy)]
pub struct PhysicalField<'a> {
    pub identity: usize,
    pub generated: bool,
    pub name: &'a [u8],
    pub encoding: &'a [u8],
    pub ty: FieldType<'a>,
}

#[derive(Clone, Copy)]
pub struct Target {
    pub source: usize,
    pub first_variant: Option<usize>,
    pub planned: Representation,
}

#[derive(Clone, Copy)]
pub struct Input {
    pub target: usize,
    pub fixed_script: bool,
}

#[derive(Clone, Copy)]
pub struct Output {
    pub target: usize,
    pub canonical: usize,
    pub planned: Representation,
}

#[derive(Clone, Copy)]
pub enum OutputUse {
    Planned(Output),
    Constructed { target: usize, current: bool, fixed_script: bool, output: Option<Output> },
}

/// Ordered access to declarations, nominal bindings, and physical plans.
pub trait Model {
    fn active(&self) -> usize;
    fn active_source(&self) -> usize;
    fn source_count(&self) -> usize;
    fn source(&self, index: usize) -> Source;
    fn source_name(&self, index: usize) -> &[u8];
    fn storage_name(&self, source: usize) -> &[u8];
    fn app_state_order(&self) -> &[usize];
    fn declaration_order(&self) -> &[usize];
    fn storage_count(&self, source: usize) -> usize;
    fn storage_field(&self, source: usize, index: usize) -> SourceField<'_>;
    fn target_count(&self) -> usize;
    fn target(&self, index: usize) -> Target;
    fn target_name(&self, target: usize) -> &[u8];
    fn physical_count(&self, target: usize) -> usize;
    fn physical_field(&self, target: usize, index: usize) -> PhysicalField<'_>;
    fn inputs(&self) -> &[Input];
    fn output_count(&self) -> usize;
    fn output(&self, index: usize) -> OutputUse;
}

fn same_representation(left: Representation, right: Representation) -> bool {
    match left {
        Representation::State => matches!(right, Representation::State),
        Representation::Source(i) => matches!(right, Representation::Source(j) if i == j),
        Representation::Storage(i) => matches!(right, Representation::Storage(j) if i == j),
        Representation::Target(i) => matches!(right, Representation::Target(j) if i == j),
    }
}

fn generated(model: &impl Model, target: usize) -> bool {
    let mut i = 0;
    while i < model.physical_count(target) {
        if model.physical_field(target, i).generated {
            return true;
        }
        i += 1;
    }
    false
}

fn identity(model: &impl Model, source: usize) -> bool {
    if model.source(source).expanded {
        return false;
    }
    let mut i = 0;
    while i < model.storage_count(source) {
        if model.storage_field(source, i).virtual_slot {
            return false;
        }
        i += 1;
    }
    true
}

#[derive(Clone, Copy)]
struct Active {
    source: usize,
    augmented: bool,
}

fn active_alias(model: &impl Model, source: usize, active: Active) -> bool {
    source == active.source && !active.augmented && identity(model, source)
}

fn authored_field<'a>(field: SourceField<'a>) -> Option<FieldType<'a>> {
    match field.digest {
        Some(child) => Some(FieldType { base: Base::Connected(child), array: None }),
        None if field.virtual_slot => None,
        None => Some(field.ty),
    }
}

fn authored_count(model: &impl Model, source: usize) -> usize {
    let mut count = 0;
    let mut i = 0;
    while i < model.storage_count(source) {
        if authored_field(model.storage_field(source, i)).is_some() {
            count += 1;
        }
        i += 1;
    }
    count
}

fn match_authored_field<A: Syntax>(
    a: &A,
    model: &impl Model,
    active: Active,
    field: SourceField<'_>,
    fields: &[A::Field],
    pos: usize,
) -> Option<usize> {
    let Some(ty) = authored_field(field) else { return Some(pos) };
    let Some(actual) = fields.get(pos) else { return None };
    if !types::matches_field(a, model, actual, field.name, ty, active) {
        return None;
    }
    Some(pos + 1)
}

fn authored_fields<A: Syntax>(a: &A, model: &impl Model, active: Active, source: usize, fields: &[A::Field]) -> bool {
    let mut pos = 0;
    let mut i = 0;
    while i < model.storage_count(source) {
        let Some(next) = match_authored_field(a, model, active, model.storage_field(source, i), fields, pos) else {
            return false;
        };
        pos = next;
        i += 1;
    }
    pos == fields.len()
}

fn authored<A: Syntax>(
    a: &A,
    model: &impl Model,
    active: Active,
    source: usize,
    structs: &[A::Struct],
    position: usize,
) -> Option<usize> {
    let declaration = model.source(source);
    let alias = active_alias(model, source, active);
    let repr = if alias { Representation::State } else { Representation::Source(source) };
    if !same_representation(repr, declaration.planned) {
        return None;
    }
    if alias || authored_count(model, source) == 0 {
        return Some(position);
    }
    let Some(item) = structs.get(position) else { return None };
    let name = model.source_name(source);
    if a.name(item) != name
        || find(a, structs, name, 0, position).is_some()
        || !authored_fields(a, model, active, source, a.fields(item))
    {
        return None;
    }
    Some(position + 1)
}

fn seen_slots(count: usize) -> Vec<bool> {
    let mut seen = Vec::new();
    let mut i = 0;
    while i < count {
        seen.push(false);
        i += 1;
    }
    seen
}

fn authored_declarations<A: Syntax>(
    a: &A,
    model: &impl Model,
    active: Active,
    structs: &[A::Struct],
    app_states: &[usize],
    declarations: &[usize],
) -> Option<usize> {
    let mut seen = seen_slots(model.source_count());
    let mut position = 0;
    let mut i = 0;
    // The source table is in nominal identity order. Its declarations that
    // have no local position come after the two local lists.
    let local_count = app_states.len() + declarations.len();
    while i < local_count + seen.len() {
        let source = if i < app_states.len() {
            app_states[i]
        } else if i < local_count {
            declarations[i - app_states.len()]
        } else {
            i - local_count
        };
        if source >= seen.len() {
            return None;
        }
        if !seen[source] {
            let Some(next) = authored(a, model, active, source, structs, position) else { return None };
            position = next;
            seen[source] = true;
        }
        i += 1;
    }
    Some(position)
}

// A physical field identity fixes its source and width. The encoding
// also distinguishes Sil types with the same width.
fn same_physical_field(field: PhysicalField<'_>, other: PhysicalField<'_>) -> bool {
    field.identity == other.identity && field.encoding == other.encoding
}

fn compatible(model: &impl Model, left: usize, right: usize) -> bool {
    let count = model.physical_count(left);
    if count != model.physical_count(right) {
        return false;
    }
    let mut i = 0;
    while i < count {
        if !same_physical_field(model.physical_field(left, i), model.physical_field(right, i)) {
            return false;
        }
        i += 1;
    }
    true
}

fn input_representation(model: &impl Model, id: usize) -> Option<Representation> {
    if id >= model.target_count() {
        return None;
    }
    if id == model.active() {
        return Some(Representation::State);
    }
    if generated(model, id) {
        return Some(Representation::Target(id));
    }
    let source = model.target(id).source;
    if source >= model.source_count() {
        return None;
    }
    if identity(model, source) { Some(Representation::Source(source)) } else { Some(Representation::Storage(source)) }
}

#[derive(Clone, Copy)]
enum Name {
    Source(usize),
    Storage(usize),
    Target(usize),
}

fn physical_name(model: &impl Model, name: Name) -> &[u8] {
    match name {
        Name::Source(id) => model.source_name(id),
        Name::Storage(id) => model.storage_name(id),
        Name::Target(id) => model.target_name(id),
    }
}

struct PhysicalUse {
    name: Name,
    layout: usize,
}

fn output_use(model: &impl Model, output: Output, needed: &mut Vec<PhysicalUse>) -> bool {
    if output.target >= model.target_count() || output.canonical >= model.target_count() {
        return false;
    }
    let target = model.target(output.target);
    let canonical = match target.first_variant {
        Some(first) => first,
        None => output.target,
    };
    if canonical != output.canonical || !compatible(model, output.target, canonical) {
        return false;
    }
    let repr = if compatible(model, output.target, model.active()) {
        Representation::State
    } else {
        let Some(repr) = input_representation(model, canonical) else { return false };
        repr
    };
    if !same_representation(repr, output.planned) {
        return false;
    }
    match repr {
        Representation::Storage(id) => needed.push(PhysicalUse { name: Name::Storage(id), layout: canonical }),
        Representation::Target(id) => needed.push(PhysicalUse { name: Name::Target(id), layout: canonical }),
        _ => {}
    }
    true
}

fn input_use(model: &impl Model, input: Input, needed: &mut Vec<PhysicalUse>) -> bool {
    let id = input.target;
    if id >= model.target_count() {
        return false;
    }
    if input.fixed_script {
        return model.physical_count(id) == 0;
    }
    let Some(repr) = input_representation(model, id) else { return false };
    if !same_representation(repr, model.target(id).planned) {
        return false;
    }
    match repr {
        Representation::Source(source) => needed.push(PhysicalUse { name: Name::Source(source), layout: id }),
        Representation::Storage(source) => needed.push(PhysicalUse { name: Name::Storage(source), layout: id }),
        Representation::Target(target) => needed.push(PhysicalUse { name: Name::Target(target), layout: id }),
        Representation::State => {}
    }
    true
}

fn input_uses(model: &impl Model, inputs: &[Input]) -> Option<Vec<PhysicalUse>> {
    let mut needed = Vec::new();
    let mut i = 0;
    while i < inputs.len() {
        if !input_use(model, inputs[i], &mut needed) {
            return None;
        }
        i += 1;
    }
    Some(needed)
}

fn output_uses(model: &impl Model, needed: &mut Vec<PhysicalUse>) -> bool {
    let mut i = 0;
    while i < model.output_count() {
        let ok = match model.output(i) {
            OutputUse::Planned(output) => output_use(model, output, needed),
            OutputUse::Constructed { target, current: true, fixed_script: true, .. } => {
                target < model.target_count() && model.physical_count(target) == 0
            }
            OutputUse::Constructed { target, output: Some(output), .. } => {
                target == output.target && output_use(model, output, needed)
            }
            OutputUse::Constructed { output: None, .. } => false,
        };
        if !ok {
            return false;
        }
        i += 1;
    }
    true
}

fn find<A: Syntax>(a: &A, structs: &[A::Struct], name: &[u8], start: usize, end: usize) -> Option<usize> {
    let mut i = start;
    while i < end {
        if a.name(&structs[i]) == name {
            return Some(i);
        }
        i += 1;
    }
    None
}

fn before(left: &[u8], right: &[u8]) -> bool {
    let mut i = 0;
    while i < left.len() && i < right.len() {
        if left[i] != right[i] {
            return left[i] < right[i];
        }
        i += 1;
    }
    left.len() < right.len()
}

fn sorted<A: Syntax>(a: &A, structs: &[A::Struct], start: usize) -> bool {
    let mut i = start;
    while i < structs.len() {
        if i > start && !before(a.name(&structs[i - 1]), a.name(&structs[i])) {
            return false;
        }
        i += 1;
    }
    true
}

fn physical_fields<A: Syntax>(
    a: &A,
    model: &impl Model,
    item: &A::Struct,
    target: usize,
    active: Active,
    generated: bool,
    mut pos: usize,
) -> Option<usize> {
    let actual = a.fields(item);
    let mut i = 0;
    while i < model.physical_count(target) {
        let field = model.physical_field(target, i);
        if field.generated == generated {
            if pos >= actual.len() || !types::matches_field(a, model, &actual[pos], field.name, field.ty, active) {
                return None;
            }
            pos += 1;
        }
        i += 1;
    }
    Some(pos)
}

fn physical_item<A: Syntax>(a: &A, model: &impl Model, item: &A::Struct, target: usize, active: Active) -> bool {
    let Some(pos) = physical_fields(a, model, item, target, active, true, 0) else { return false };
    match physical_fields(a, model, item, target, active, false, pos) {
        Some(end) => end == a.fields(item).len(),
        None => false,
    }
}

fn previous(model: &impl Model, needed: &[PhysicalUse], i: usize, name: &[u8]) -> Option<usize> {
    let mut j = 0;
    while j < i {
        if physical_name(model, needed[j].name) == name {
            return Some(needed[j].layout);
        }
        j += 1;
    }
    None
}

fn physical_declarations<A: Syntax>(
    a: &A,
    model: &impl Model,
    active: Active,
    structs: &[A::Struct],
    authored_end: usize,
    needed: &[PhysicalUse],
) -> bool {
    let mut count = authored_end;
    let mut i = 0;
    while i < needed.len() {
        let item = &needed[i];
        let name = physical_name(model, item.name);
        if name.is_empty() {
            return false;
        }
        if let Some(earlier) = previous(model, needed, i, name) {
            if !compatible(model, item.layout, earlier) {
                return false;
            }
        } else if find(a, structs, name, 0, authored_end).is_none() {
            let Some(pos) = find(a, structs, name, authored_end, structs.len()) else { return false };
            if !physical_item(a, model, &structs[pos], item.layout, active) {
                return false;
            }
            count += 1;
        }
        i += 1;
    }
    count == structs.len()
}

/// Check all declarations, including the absence of omitted and extraneous
/// structs. Authored types precede named physical types.
pub fn check<A: Syntax>(a: &A, model: &impl Model, structs: &[A::Struct]) -> bool {
    let target = model.active();
    if target >= model.target_count() {
        return false;
    }
    let layout = model.target(target);
    if !matches!(layout.planned, Representation::State) {
        return false;
    }
    let active = Active { source: layout.source, augmented: generated(model, target) };
    if active.source >= model.source_count() || active.source != model.active_source() {
        return false;
    }
    let Some(end) = authored_declarations(a, model, active, structs, model.app_state_order(), model.declaration_order()) else {
        return false;
    };
    let Some(mut needed) = input_uses(model, model.inputs()) else { return false };
    output_uses(model, &mut needed) && sorted(a, structs, end) && physical_declarations(a, model, active, structs, end, &needed)
}
