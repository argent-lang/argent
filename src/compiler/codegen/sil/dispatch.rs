//! Lower dispatch to ordinary Sil helpers, argument decoding and frame checks.

use argent_artifact::dispatch::{BUS_PARAMETER, DispatchType, METHOD_ID_WIDTH, bus_parameter_name};
use silverscript_lang::ast::visit::{AstVisitorMut, walk_expr_mut};

use crate::compiler::model::dispatch::{DispatchTarget, MethodKey, MethodPlan};
use crate::compiler::model::{AppCompilationContext, ResolvedType, ResolvedTypeBase, StaticActorId};
use crate::compiler::syntax::is_p2sh_input_binding;
use crate::compiler::syntax::node::{DeclId, EntryId};

use super::body::{P2SH_SCRIPT_LEN, SPK_VERSION_LEN};
use super::{ContractLowerer, ast as sil, state_types::StateValueTypes};

const SERVICE: &str = "gen__dispatch_peer";
const SERVER_ID: &str = "gen__dispatch_server_id";
const INPUT: &str = "gen__dispatch_input";
const FRAME: &str = "gen__dispatch_frame";
pub(super) const ANSWER: &str = "gen__dispatch_answer";
const VERSIONED_P2SH_SPK_LEN: i64 = (SPK_VERSION_LEN + P2SH_SCRIPT_LEN) as i64;

pub(super) fn helper_name(key: MethodKey, target: DispatchTarget) -> String {
    let suffix = match target {
        DispatchTarget::CovenantId => "",
        DispatchTarget::P2shInput => "_p2sh",
    };
    format!("gen__dispatch_read_{}_{}_{}{suffix}", key.0.module.index(), key.0.index, key.1)
}

pub(super) fn lower_calls(model: &AppCompilationContext<'_>, owner: DeclId, statements: &mut [sil::Statement<'_>]) {
    let mut visitor = CallLowerer { model, owner, has_call: false };
    for statement in statements {
        visitor.visit_statement(statement);
    }
}

pub(super) fn lower_input_bindings(model: &AppCompilationContext<'_>, owner: DeclId, statements: &mut Vec<sil::Statement<'_>>) {
    let mut lowered = Vec::with_capacity(statements.len());
    for mut statement in statements.drain(..) {
        match &mut statement {
            sil::Statement::Block { body, .. } | sil::Statement::For { body, .. } => lower_input_bindings(model, owner, body),
            sil::Statement::If { then_branch, else_branch, .. } => {
                lower_input_bindings(model, owner, then_branch);
                if let Some(branch) = else_branch {
                    lower_input_bindings(model, owner, branch);
                }
            }
            _ => {}
        }
        let checks = lower_input_binding(model, owner, &mut statement);
        lowered.push(statement);
        lowered.extend(checks.into_iter().flatten());
    }
    *statements = lowered;
}

fn lower_input_binding<'ast>(
    model: &AppCompilationContext<'_>,
    owner: DeclId,
    statement: &mut sil::Statement<'ast>,
) -> Option<[sil::Statement<'ast>; 3]> {
    let sil::Statement::VariableDefinition { type_ref, name, expr, .. } = statement else { return None };
    if !is_p2sh_input_binding(type_ref) {
        return None;
    }
    let Some(sil::Expr { kind: sil::ExprKind::Call { mut args, .. }, .. }) = expr.take() else {
        unreachable!("parsed bind_input call");
    };
    *expr = args.pop();
    *type_ref = sil::ty_int();
    let input = sil::ident(name.as_str());
    let span = sil::Span::default();
    let expected_spk = match model.dispatch.fixed_input(owner, args[0].span) {
        Some(StaticActorId::InApp(actor)) => sil::ident(super::names::fixed_actor_spk_name(&model.types.display_names[actor])),
        Some(StaticActorId::Linked(actor)) => {
            sil::bytes(model.linked_actors[actor].fixed_spk.as_ref().expect("validated fixed SPK").clone())
        }
        None => sil::Expr::new(sil::ExprKind::New { name: "ScriptPubKeyP2SH".into(), args, name_span: span }, span),
    };
    // The length opcode also validates the global input index. Compare the complete, versioned SPK.
    Some([
        sil::require(sil::bin(sil::BinaryOp::Ne, input.clone(), sil::active_input())),
        sil::require(sil::eq(sil::call("OpTxInputSpkLen", [input.clone()]), sil::int(VERSIONED_P2SH_SPK_LEN))),
        sil::require(bytes_equal(sil::input_spk(input), expected_spk)),
    ])
}

struct CallLowerer<'a, 'src> {
    model: &'a AppCompilationContext<'src>,
    owner: DeclId,
    has_call: bool,
}

impl<'ast> AstVisitorMut<'ast> for CallLowerer<'_, '_> {
    fn visit_expr(&mut self, expr: &mut sil::Expr<'ast>) {
        if let sil::ExprKind::Binary { op: op @ (sil::BinaryOp::And | sil::BinaryOp::Or), left, right } = &mut expr.kind {
            // Sil boolean opcodes are eager. Preserve conditional evaluation of dispatch on the RHS.
            let prior = std::mem::take(&mut self.has_call);
            self.visit_expr(left);
            let left_call = std::mem::take(&mut self.has_call);
            self.visit_expr(right);
            let right_call = self.has_call;
            self.has_call = prior || left_call || right_call;
            if right_call {
                let (then_expr, else_expr) = match op {
                    sil::BinaryOp::And => (right.clone(), Box::new(sil::Expr::bool(false))),
                    _ => (Box::new(sil::Expr::bool(true)), right.clone()),
                };
                expr.kind = sil::ExprKind::Ternary { condition: left.clone(), then_expr, else_expr };
            }
            return;
        }
        walk_expr_mut(self, expr);
        if let sil::ExprKind::Call { name, name_span, args } = &mut expr.kind {
            self.call(name, *name_span, args);
        }
    }
}

impl CallLowerer<'_, '_> {
    fn call(&mut self, name: &mut String, span: sil::Span<'_>, args: &mut [sil::Expr<'_>]) {
        let Some((key, target)) = self.model.dispatch.call(self.owner, span) else { return };
        let method = &self.model.types.dispatch_methods[&key];
        for (value, schema) in args.iter_mut().skip(1).zip(&method.schema.params) {
            fixed_string(value, schema);
        }
        *name = helper_name(key, target);
        self.has_call = true;
    }
}

fn fixed_string(expr: &mut sil::Expr<'_>, ty: &DispatchType) {
    if let (sil::ExprKind::String(text), DispatchType::Bytes { len }) = (&expr.kind, ty)
        && text.len() == *len
    {
        expr.kind = sil::bytes(text.as_bytes()).kind;
    }
}

struct Codec<'a, 'm, 'src> {
    model: &'a AppCompilationContext<'src>,
    state_values: &'a StateValueTypes<'m>,
}

impl Codec<'_, '_, '_> {
    fn ty(&self, source: &ResolvedType, schema: &DispatchType) -> sil::TypeRef {
        match schema {
            DispatchType::Bool => sil::TypeRef { base: sil::TypeBase::Bool, array_dims: Vec::new() },
            DispatchType::Int => sil::ty_int(),
            DispatchType::Byte => sil::TypeRef { base: sil::TypeBase::Byte, array_dims: Vec::new() },
            DispatchType::Bytes { len } => sil::ty_fixed_bytes(*len),
            DispatchType::Struct { .. } => {
                sil::TypeRef { base: sil::TypeBase::Custom(self.struct_name(source).to_string()), array_dims: Vec::new() }
            }
        }
    }

    fn struct_name(&self, source: &ResolvedType) -> &str {
        let ResolvedTypeBase::State(state) = source.base else { unreachable!("dispatch struct has a bound state") };
        let source = self.model.source_state_id_by_decl(state).expect("dispatch state is in app closure");
        self.state_values.authored_sil_type(&source).expect("fixed dispatch state has a Sil representation")
    }

    fn decode<'ast>(&self, schema: &DispatchType, source: &ResolvedType, frame: &str, offset: &mut usize) -> sil::Expr<'ast> {
        let start = *offset;
        *offset += schema.width().expect("validated fixed width");
        let bytes = || slice(frame, start, *offset);
        match schema {
            DispatchType::Bool => bytes_equal(bytes(), sil::bytes([1])),
            DispatchType::Int => sil::op::bin2num(bytes()),
            DispatchType::Byte => sil::index(sil::ident(frame), sil::int(start as i64)),
            DispatchType::Bytes { len } => sil::call(format!("byte[{len}]"), [bytes()]),
            DispatchType::Struct { fields } => {
                let ResolvedTypeBase::State(state) = source.base else { unreachable!("dispatch struct has a bound state") };
                let mut position = start;
                let values = fields
                    .iter()
                    .enumerate()
                    .map(|(index, field)| {
                        let ty = &self.model.types.state_fields[&(state, index)];
                        sil::struct_field(&field.name, self.decode(&field.ty, ty, frame, &mut position))
                    })
                    .collect();
                sil::struct_lit(self.struct_name(source), values)
            }
        }
    }
}

fn encode<'ast>(ty: &DispatchType, value: sil::Expr<'ast>) -> sil::Expr<'ast> {
    match ty {
        DispatchType::Int => sil::call("__as_cast_byte[8]", [value]),
        DispatchType::Bool => sil::call("__as_cast_byte[1]", [sil::call("__as_cast_int", [value])]),
        DispatchType::Byte | DispatchType::Bytes { .. } => sil::call("byte[]", [value]),
        DispatchType::Struct { fields } => {
            sil::concat_bytes(fields.iter().map(|field| encode(&field.ty, sil::field(value.clone(), &field.name))))
        }
    }
}

fn check_width<'ast>(schema: &DispatchType, value: sil::Expr<'ast>, body: &mut Vec<sil::Statement<'ast>>) {
    match schema {
        DispatchType::Byte | DispatchType::Bytes { .. } => body.push(sil::require(sil::eq(
            sil::len(sil::call("byte[]", [value])),
            sil::int(schema.width().expect("validated fixed width") as i64),
        ))),
        DispatchType::Struct { fields } => {
            for field in fields {
                check_width(&field.ty, sil::field(value.clone(), &field.name), body);
            }
        }
        DispatchType::Int | DispatchType::Bool => {}
    }
}

fn check_canonical<'ast>(
    schema: &DispatchType,
    value: sil::Expr<'ast>,
    frame: &str,
    offset: &mut usize,
    body: &mut Vec<sil::Statement<'ast>>,
) {
    match schema {
        DispatchType::Struct { fields } => {
            for field in fields {
                check_canonical(&field.ty, sil::field(value.clone(), &field.name), frame, offset, body);
            }
        }
        DispatchType::Int | DispatchType::Bool => {
            let start = *offset;
            *offset += schema.width().expect("validated fixed width");
            body.push(sil::require(bytes_equal(encode(schema, value), slice(frame, start, *offset))));
        }
        DispatchType::Byte | DispatchType::Bytes { .. } => {
            *offset += schema.width().expect("validated fixed width");
        }
    }
}

fn bytes_equal<'ast>(left: sil::Expr<'ast>, right: sil::Expr<'ast>) -> sil::Expr<'ast> {
    sil::eq(sil::call("byte[]", [left]), sil::call("byte[]", [right]))
}

fn slice<'ast>(source: &str, start: usize, end: usize) -> sil::Expr<'ast> {
    sil::slice(sil::ident(source), sil::int(start as i64), sil::int(end as i64))
}

fn read_script<'ast>(input: sil::Expr<'ast>, end: usize) -> sil::Expr<'ast> {
    sil::call("OpTxInputScriptSigSubstr", [input, sil::int(0), sil::int(end as i64)])
}

fn min_script_len<'ast>(input: sil::Expr<'ast>, end: usize) -> sil::Statement<'ast> {
    sil::require(sil::ge(sil::call("OpTxInputScriptSigLen", [input]), sil::int(end as i64)))
}

pub(super) fn bus_parameter(model: &AppCompilationContext<'_>, entry: EntryId) -> Option<String> {
    model.dispatch.has_bus.then(|| match model.dispatch.serves.get(&entry) {
        Some(&key) => bus_parameter_name(model.dispatch.method_ordinal(&model.types, key)),
        None => BUS_PARAMETER.to_string(),
    })
}

pub(super) fn bus_prelude(model: &AppCompilationContext<'_>, entry: EntryId) -> Vec<sil::Statement<'static>> {
    let Some(parameter) = bus_parameter(model, entry) else { return Vec::new() };
    let method = model.dispatch.serves.get(&entry).map(|key| &model.types.dispatch_methods[key]);
    let (header, width) = method.map_or((&[0][..], 0), |method| (&method.layout.push_header, method.layout.statement_len));
    let end = header.len() + width;
    let mut statements = vec![
        sil::require(sil::eq(sil::len(sil::ident(&parameter)), sil::int(width as i64))),
        min_script_len(sil::active_input(), end),
        sil::require(bytes_equal(
            read_script(sil::active_input(), end),
            sil::concat_bytes([sil::bytes(header), sil::ident(&parameter)]),
        )),
    ];
    if let Some(method) = method {
        if model.needs_dispatch_leader_guard(entry).expect("serving entry has an input plan and physical layout") {
            statements.extend([
                sil::let_var(sil::ty_bytes32(), SERVER_ID, sil::op::input_covenant_id(sil::active_input())),
                sil::require(sil::eq(sil::op::cov_input_idx(sil::ident(SERVER_ID), sil::int(0)), sil::active_input())),
            ]);
        }
        statements.push(sil::require(bytes_equal(slice(&parameter, 0, METHOD_ID_WIDTH), sil::bytes(method.layout.method_id))));
    }
    statements
}

pub(super) fn serve<'ast>(
    model: &AppCompilationContext<'_>,
    state_values: &StateValueTypes<'_>,
    entry: EntryId,
    binders: &[(String, sil::Span<'ast>)],
    prefix: &[sil::Statement<'ast>],
    mut answer: sil::Expr<'ast>,
    span: sil::Span<'ast>,
) -> sil::Statement<'ast> {
    let codec = Codec { model, state_values };
    let method = &model.types.dispatch_methods[&model.dispatch.serves[&entry]];
    let parameter = bus_parameter(model, entry).expect("serving entry has a dispatch bus parameter");
    let mut offset = METHOD_ID_WIDTH;
    let mut body = Vec::new();
    for (((name, name_span), schema), source) in binders.iter().zip(&method.schema.params).zip(&method.params) {
        let mut canonical_offset = offset;
        let decoded = codec.decode(schema, source, &parameter, &mut offset);
        let mut binding = sil::let_var(codec.ty(source, schema), name, decoded);
        if let sil::Statement::VariableDefinition { name_span: target, .. } = &mut binding {
            *target = *name_span;
        }
        body.push(binding);
        check_canonical(
            schema,
            sil::Expr::new(sil::ExprKind::Identifier(name.clone()), *name_span),
            &parameter,
            &mut canonical_offset,
            &mut body,
        );
    }
    body.extend_from_slice(prefix);
    fixed_string(&mut answer, &method.schema.result);
    body.push(sil::let_var(codec.ty(&method.result, &method.schema.result), ANSWER, answer));
    check_width(&method.schema.result, sil::ident(ANSWER), &mut body);
    body.push(sil::require(bytes_equal(
        encode(&method.schema.result, sil::ident(ANSWER)),
        slice(&parameter, offset, method.layout.statement_len),
    )));
    sil::Statement::Block { body, span }
}

impl ContractLowerer<'_, '_> {
    pub(super) fn dispatch_helpers(&self) -> Vec<sil::FunctionAst<'static>> {
        let codec = Codec { model: self.model, state_values: &self.state_values };
        self.model
            .dispatch
            .called_methods(self.actor_id)
            .into_iter()
            .map(|(key, target)| reader(&codec, key, target, &self.model.types.dispatch_methods[&key]))
            .collect()
    }
}

fn reader(codec: &Codec<'_, '_, '_>, key: MethodKey, target: DispatchTarget, method: &MethodPlan) -> sil::FunctionAst<'static> {
    let layout = &method.layout;
    let header_len = layout.push_header.len();
    let end = header_len + layout.statement_len;
    let result_start = header_len + layout.result_offset;
    let names = (0..method.params.len()).map(|index| format!("gen__dispatch_arg_{index}")).collect::<Vec<_>>();
    let (target_param, mut body) = match target {
        DispatchTarget::CovenantId => (
            sil::param(sil::ty_bytes32(), SERVICE),
            vec![
                sil::let_var(sil::ty_int(), INPUT, sil::op::cov_input_idx(sil::ident(SERVICE), sil::int(0))),
                sil::require(sil::bin(sil::BinaryOp::Ne, sil::ident(INPUT), sil::active_input())),
            ],
        ),
        DispatchTarget::P2shInput => (sil::param(sil::ty_int(), INPUT), Vec::new()),
    };
    let mut params = vec![target_param];
    for ((name, schema), source) in names.iter().zip(&method.schema.params).zip(&method.params) {
        params.push(sil::param(codec.ty(source, schema), name));
    }
    let prefix = sil::concat_bytes(
        [sil::bytes([layout.push_header.as_slice(), &layout.method_id].concat())]
            .into_iter()
            .chain(names.iter().zip(&method.schema.params).map(|(name, schema)| encode(schema, sil::ident(name)))),
    );
    let result_type = codec.ty(&method.result, &method.schema.result);
    body.extend([min_script_len(sil::ident(INPUT), end), sil::let_var(sil::ty_bytes(), FRAME, read_script(sil::ident(INPUT), end))]);
    for (name, schema) in names.iter().zip(&method.schema.params) {
        check_width(schema, sil::ident(name), &mut body);
    }
    let mut offset = result_start;
    body.extend([
        sil::require(bytes_equal(slice(FRAME, 0, result_start), prefix)),
        sil::let_var(result_type.clone(), ANSWER, codec.decode(&method.schema.result, &method.result, FRAME, &mut offset)),
    ]);
    offset = result_start;
    check_canonical(&method.schema.result, sil::ident(ANSWER), FRAME, &mut offset, &mut body);
    body.push(sil::ret([sil::ident(ANSWER)]));
    let mut function = sil::entrypoint_fn(helper_name(key, target), params, body);
    function.entrypoint = false;
    function.return_types = vec![result_type];
    function
}
