//! Silverscript AST types and macro-free constructors for synthetic nodes.
//!
//! Sibling modules import this module as `use super::ast as sil;` so both Sil
//! AST types (`sil::Expr`, `sil::Statement`, …) and synthetic builders
//! (`sil::let_var`, `sil::require`, …) share one namespace.
//!
//! Every constructor helper emits `Span::default()` for compiler-generated
//! nodes. Call sites that preserve authored source spans must construct or
//! mutate AST nodes directly.

pub(super) use silverscript_lang::ast::*;

// ---------------------------------------------------------------------------
// Types
// ---------------------------------------------------------------------------

pub(super) fn ty_int() -> TypeRef {
    TypeRef { base: TypeBase::Int, array_dims: Vec::new() }
}

pub(super) fn ty_int_array() -> TypeRef {
    TypeRef { base: TypeBase::Int, array_dims: vec![ArrayDim::Dynamic] }
}

pub(super) fn ty_bytes() -> TypeRef {
    TypeRef { base: TypeBase::Byte, array_dims: vec![ArrayDim::Dynamic] }
}

pub(super) fn ty_bytes32() -> TypeRef {
    ty_fixed_bytes(32)
}

pub(super) fn ty_fixed_bytes(len: usize) -> TypeRef {
    TypeRef { base: TypeBase::Byte, array_dims: vec![ArrayDim::Fixed(len)] }
}

pub(super) fn ty_custom(name: impl Into<String>) -> TypeRef {
    TypeRef { base: TypeBase::Custom(name.into()), array_dims: Vec::new() }
}

pub(super) fn ty_custom_array(name: impl Into<String>) -> TypeRef {
    TypeRef { base: TypeBase::Custom(name.into()), array_dims: vec![ArrayDim::Dynamic] }
}

// ---------------------------------------------------------------------------
// Expressions
// ---------------------------------------------------------------------------

pub(super) fn ident(name: impl Into<String>) -> Expr<'static> {
    Expr::identifier(name)
}

pub(super) fn int(value: i64) -> Expr<'static> {
    Expr::int(value)
}

pub(super) fn neg<'a>(expr: Expr<'a>) -> Expr<'a> {
    Expr::new(ExprKind::Unary { op: UnaryOp::Neg, expr: Box::new(expr) }, Span::default())
}

pub(super) fn bytes(data: impl Into<Vec<u8>>) -> Expr<'static> {
    Expr::bytes(data.into())
}

pub(super) fn string(value: impl Into<String>) -> Expr<'static> {
    Expr::string(value)
}

pub(super) fn call<'a>(name: impl Into<String>, args: impl IntoIterator<Item = Expr<'a>>) -> Expr<'a> {
    Expr::call(name, args.into_iter().collect())
}

pub(super) fn bin<'a>(op: BinaryOp, left: Expr<'a>, right: Expr<'a>) -> Expr<'a> {
    Expr::new(ExprKind::Binary { op, left: Box::new(left), right: Box::new(right) }, Span::default())
}

pub(super) fn eq<'a>(left: Expr<'a>, right: Expr<'a>) -> Expr<'a> {
    bin(BinaryOp::Eq, left, right)
}

pub(super) fn ne<'a>(left: Expr<'a>, right: Expr<'a>) -> Expr<'a> {
    bin(BinaryOp::Ne, left, right)
}

pub(super) fn lt<'a>(left: Expr<'a>, right: Expr<'a>) -> Expr<'a> {
    bin(BinaryOp::Lt, left, right)
}

pub(super) fn le<'a>(left: Expr<'a>, right: Expr<'a>) -> Expr<'a> {
    bin(BinaryOp::Le, left, right)
}

pub(super) fn gt<'a>(left: Expr<'a>, right: Expr<'a>) -> Expr<'a> {
    bin(BinaryOp::Gt, left, right)
}

pub(super) fn ge<'a>(left: Expr<'a>, right: Expr<'a>) -> Expr<'a> {
    bin(BinaryOp::Ge, left, right)
}

pub(super) fn add<'a>(left: Expr<'a>, right: Expr<'a>) -> Expr<'a> {
    bin(BinaryOp::Add, left, right)
}

pub(super) fn sub<'a>(left: Expr<'a>, right: Expr<'a>) -> Expr<'a> {
    bin(BinaryOp::Sub, left, right)
}

pub(super) fn mul<'a>(left: Expr<'a>, right: Expr<'a>) -> Expr<'a> {
    bin(BinaryOp::Mul, left, right)
}

pub(super) fn concat_bytes<'a>(parts: impl IntoIterator<Item = Expr<'a>>) -> Expr<'a> {
    parts.into_iter().reduce(add).unwrap_or_else(|| bytes(Vec::new()))
}

pub(super) fn field<'a>(source: Expr<'a>, name: impl Into<String>) -> Expr<'a> {
    let span = Span::default();
    Expr::new(ExprKind::FieldAccess { source: Box::new(source), field: name.into(), field_span: span }, span)
}

pub(super) fn index<'a>(source: Expr<'a>, idx: Expr<'a>) -> Expr<'a> {
    Expr::new(ExprKind::ArrayIndex { source: Box::new(source), index: Box::new(idx) }, Span::default())
}

pub(super) fn slice<'a>(source: Expr<'a>, start: Expr<'a>, end: Expr<'a>) -> Expr<'a> {
    let span = Span::default();
    Expr::new(ExprKind::Slice { source: Box::new(source), start: Box::new(start), end: Box::new(end), span }, span)
}

pub(super) fn len<'a>(source: Expr<'a>) -> Expr<'a> {
    let span = Span::default();
    Expr::new(ExprKind::UnarySuffix { source: Box::new(source), kind: UnarySuffixKind::Length, span }, span)
}

pub(super) fn append<'a>(source: Expr<'a>, args: impl IntoIterator<Item = Expr<'a>>) -> Expr<'a> {
    let span = Span::default();
    Expr::new(ExprKind::Append { source: Box::new(source), args: args.into_iter().collect(), span }, span)
}

pub(super) fn ternary<'a>(condition: Expr<'a>, then_expr: Expr<'a>, else_expr: Expr<'a>) -> Expr<'a> {
    Expr::new(
        ExprKind::Ternary { condition: Box::new(condition), then_expr: Box::new(then_expr), else_expr: Box::new(else_expr) },
        Span::default(),
    )
}

pub(super) fn active_input() -> Expr<'static> {
    Expr::new(ExprKind::Introspection(IntrospectionKind::ActiveInputIndex), Span::default())
}

fn indexed_introspection<'a>(kind: IndexedIntrospectionKind, idx: Expr<'a>) -> Expr<'a> {
    let span = Span::default();
    Expr::new(ExprKind::IndexedIntrospection { kind, index: Box::new(idx), field_span: span }, span)
}

pub(super) fn input_value<'a>(idx: Expr<'a>) -> Expr<'a> {
    indexed_introspection(IndexedIntrospectionKind::InputValue, idx)
}

pub(super) fn output_value<'a>(idx: Expr<'a>) -> Expr<'a> {
    indexed_introspection(IndexedIntrospectionKind::OutputValue, idx)
}

pub(super) fn input_spk<'a>(idx: Expr<'a>) -> Expr<'a> {
    indexed_introspection(IndexedIntrospectionKind::InputScriptPubKey, idx)
}

pub(super) fn output_spk<'a>(idx: Expr<'a>) -> Expr<'a> {
    indexed_introspection(IndexedIntrospectionKind::OutputScriptPubKey, idx)
}

pub(super) fn struct_field<'a>(name: impl Into<String>, expr: Expr<'a>) -> StateFieldExpr<'a> {
    let span = Span::default();
    StateFieldExpr { name: name.into(), expr, span, name_span: span }
}

pub(super) fn struct_lit<'a>(name: impl Into<String>, fields: Vec<StateFieldExpr<'a>>) -> Expr<'a> {
    let span = Span::default();
    Expr::new(ExprKind::StructLiteral { name: name.into(), fields, name_span: span }, span)
}

// ---------------------------------------------------------------------------
// Statements
// ---------------------------------------------------------------------------

pub(super) fn let_var<'a>(type_ref: TypeRef, name: impl Into<String>, expr: Expr<'a>) -> Statement<'a> {
    let span = Span::default();
    Statement::VariableDefinition {
        type_ref,
        modifiers: Vec::new(),
        name: name.into(),
        expr: Some(expr),
        span,
        type_span: span,
        modifier_spans: Vec::new(),
        name_span: span,
    }
}

pub(super) fn decl_var<'a>(type_ref: TypeRef, name: impl Into<String>) -> Statement<'a> {
    let span = Span::default();
    Statement::VariableDefinition {
        type_ref,
        modifiers: Vec::new(),
        name: name.into(),
        expr: None,
        span,
        type_span: span,
        modifier_spans: Vec::new(),
        name_span: span,
    }
}

pub(super) fn assign<'a>(name: impl Into<String>, expr: Expr<'a>) -> Statement<'a> {
    let span = Span::default();
    Statement::Assign { name: name.into(), expr, span, name_span: span }
}

pub(super) fn require<'a>(expr: Expr<'a>) -> Statement<'a> {
    Statement::Require { expr, message: None, span: Span::default(), message_span: None }
}

pub(super) fn call_stmt<'a>(name: impl Into<String>, args: impl IntoIterator<Item = Expr<'a>>) -> Statement<'a> {
    let span = Span::default();
    Statement::FunctionCall { name: name.into(), args: args.into_iter().collect(), span, name_span: span }
}

pub(super) fn ret<'a>(exprs: impl IntoIterator<Item = Expr<'a>>) -> Statement<'a> {
    Statement::Return { exprs: exprs.into_iter().collect(), span: Span::default() }
}

pub(super) fn for_stmt<'a>(
    ident: impl Into<String>,
    start: Expr<'a>,
    end: Expr<'a>,
    max_iterations: Expr<'a>,
    body: Vec<Statement<'a>>,
) -> Statement<'a> {
    let span = Span::default();
    Statement::For { ident: ident.into(), start, end, max_iterations, body, span, ident_span: span, body_span: span }
}

// ---------------------------------------------------------------------------
// Contract Items
// ---------------------------------------------------------------------------

pub(super) fn param<'a>(type_ref: TypeRef, name: impl Into<String>) -> ParamAst<'a> {
    let span = Span::default();
    ParamAst { type_ref, name: name.into(), span, type_span: span, name_span: span }
}

pub(super) fn constant<'a>(type_ref: TypeRef, name: impl Into<String>, expr: Expr<'a>) -> ConstantAst<'a> {
    let span = Span::default();
    ConstantAst { type_ref, name: name.into(), expr, span, type_span: span, name_span: span }
}

pub(super) fn contract_field<'a>(type_ref: TypeRef, name: impl Into<String>, expr: Expr<'a>) -> ContractFieldAst<'a> {
    let span = Span::default();
    ContractFieldAst { type_ref, name: name.into(), expr, span, type_span: span, name_span: span }
}

pub(super) fn struct_field_decl<'a>(type_ref: TypeRef, name: impl Into<String>) -> StructFieldAst<'a> {
    let span = Span::default();
    StructFieldAst { type_ref, name: name.into(), span, type_span: span, name_span: span }
}

pub(super) fn struct_decl<'a>(name: impl Into<String>, fields: Vec<StructFieldAst<'a>>) -> StructAst<'a> {
    let span = Span::default();
    StructAst { name: name.into(), fields, span, name_span: span }
}

pub(super) fn helper_fn<'a>(
    name: impl Into<String>,
    params: Vec<ParamAst<'a>>,
    return_types: Vec<TypeRef>,
    body: Vec<Statement<'a>>,
) -> FunctionAst<'a> {
    let span = Span::default();
    let return_type_spans = vec![span; return_types.len()];
    FunctionAst {
        name: name.into(),
        attributes: Vec::new(),
        params,
        entrypoint: false,
        return_types,
        returns_tuple: false,
        body,
        return_type_spans,
        span,
        name_span: span,
        body_span: span,
    }
}

pub(super) fn entrypoint_fn<'a>(name: impl Into<String>, params: Vec<ParamAst<'a>>, body: Vec<Statement<'a>>) -> FunctionAst<'a> {
    let span = Span::default();
    FunctionAst {
        name: name.into(),
        attributes: Vec::new(),
        params,
        entrypoint: true,
        return_types: Vec::new(),
        returns_tuple: false,
        body,
        return_type_spans: Vec::new(),
        span,
        name_span: span,
        body_span: span,
    }
}

// ---------------------------------------------------------------------------
// Opcodes
// ---------------------------------------------------------------------------

pub(super) mod op {
    use super::{Expr, call};

    pub(in crate::compiler::codegen::sil) fn input_covenant_id<'a>(input_idx: Expr<'a>) -> Expr<'a> {
        call("OpInputCovenantId", [input_idx])
    }

    pub(in crate::compiler::codegen::sil) fn output_covenant_id<'a>(output_idx: Expr<'a>) -> Expr<'a> {
        call("OpOutputCovenantId", [output_idx])
    }

    pub(in crate::compiler::codegen::sil) fn cov_input_count<'a>(cov_id: Expr<'a>) -> Expr<'a> {
        call("OpCovInputCount", [cov_id])
    }

    pub(in crate::compiler::codegen::sil) fn cov_input_idx<'a>(cov_id: Expr<'a>, index: Expr<'a>) -> Expr<'a> {
        call("OpCovInputIdx", [cov_id, index])
    }

    pub(in crate::compiler::codegen::sil) fn cov_output_count<'a>(cov_id: Expr<'a>) -> Expr<'a> {
        call("OpCovOutputCount", [cov_id])
    }

    pub(in crate::compiler::codegen::sil) fn cov_output_idx<'a>(cov_id: Expr<'a>, index: Expr<'a>) -> Expr<'a> {
        call("OpCovOutputIdx", [cov_id, index])
    }

    pub(in crate::compiler::codegen::sil) fn auth_output_count<'a>(input_idx: Expr<'a>) -> Expr<'a> {
        call("OpAuthOutputCount", [input_idx])
    }

    pub(in crate::compiler::codegen::sil) fn auth_output_idx<'a>(input_idx: Expr<'a>, index: Expr<'a>) -> Expr<'a> {
        call("OpAuthOutputIdx", [input_idx, index])
    }

    pub(in crate::compiler::codegen::sil) fn outpoint_tx_id<'a>(input_idx: Expr<'a>) -> Expr<'a> {
        call("OpOutpointTxId", [input_idx])
    }

    pub(in crate::compiler::codegen::sil) fn outpoint_index<'a>(input_idx: Expr<'a>) -> Expr<'a> {
        call("OpOutpointIndex", [input_idx])
    }

    pub(in crate::compiler::codegen::sil) fn tx_output_spk_substr<'a>(
        output_idx: Expr<'a>,
        start: Expr<'a>,
        end: Expr<'a>,
    ) -> Expr<'a> {
        call("OpTxOutputSpkSubstr", [output_idx, start, end])
    }

    pub(in crate::compiler::codegen::sil) fn bin2num<'a>(bytes: Expr<'a>) -> Expr<'a> {
        call("OpBin2Num", [bytes])
    }
}
