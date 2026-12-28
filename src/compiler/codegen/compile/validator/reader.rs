//! Borrowed views of the compiler's retained syntax and resolved bounds.
//! The validator owns traversal and decides what the reported facts establish.

use std::marker::PhantomData;

use argent_validator::ast::{Authored, Bounds, Cardinality, Emits, Expr, Kind, Op, Program, Read, Sil, Source, Stmt, Ty};
use silverscript_lang::ast::{
    self as sil, BinaryOp, ExprKind, IndexedIntrospectionKind, IntrospectionKind, Statement, TypeBase, UnaryOp, UnarySuffixKind,
};

use crate::compiler::model::EntryModel;
use crate::compiler::syntax::{
    self, AuthoredEntryRoute, AuthoredEntryStatement, ConsumeDecl, EmitOutput, EmitSpec, EntryDecl, EntryKind,
};

/// The source lifetime determines the node types. Each view is tied to the
/// borrow of the node passed to the reader.
#[derive(Default)]
pub(crate) struct Reader<'i>(PhantomData<&'i ()>);

impl<'i> Sil for Reader<'i> {
    type S = Statement<'i>;
    type E = sil::Expr<'i>;

    fn stmt<'a>(&self, s: &'a Self::S) -> Stmt<'a, Self::S, Self::E> {
        match s {
            Statement::VariableDefinition { name, type_ref, expr, .. } => {
                Stmt::Let(name.as_bytes(), sil_type(type_ref), expr.as_ref())
            }
            Statement::Require { expr, .. } => Stmt::Require(expr),
            Statement::Assign { name, .. } => Stmt::Assign(name.as_bytes()),
            Statement::TupleAssignment { left_name, right_name, .. } => Stmt::Tuple(left_name.as_bytes(), right_name.as_bytes()),
            Statement::FunctionCallAssign { bindings, .. } => Stmt::MultiAssign(bindings.len()),
            Statement::StateFunctionCallAssign { bindings, .. } | Statement::StructDestructure { bindings, .. } => {
                Stmt::MultiAssign(bindings.len())
            }
            Statement::FunctionCall { name, args, .. } => Stmt::Call(name.as_bytes(), args),
            Statement::Block { body, .. } => Stmt::Block(body),
            Statement::If { then_branch, else_branch, .. } => Stmt::If(then_branch, else_branch.as_deref()),
            Statement::For { ident, start, end, max_iterations, body, .. } => {
                Stmt::For { ident: ident.as_bytes(), start, end, max: max_iterations, body }
            }
            Statement::Return { .. } => Stmt::Return,
            Statement::Console { .. } => Stmt::Console,
            Statement::RequireAgeDaa { .. } => Stmt::RequireAgeDaa,
            Statement::RequireTxDaa { .. } => Stmt::RequireTxDaa,
            Statement::RequireTxTime { .. } => Stmt::RequireTxTime,
        }
    }

    fn expr<'a>(&self, e: &'a Self::E) -> Expr<'a, Self::E> {
        match &e.kind {
            ExprKind::Int(n) => Expr::Int(*n),
            ExprKind::Bool(b) => Expr::Bool(*b),
            ExprKind::Byte(b) => Expr::Byte(*b),
            ExprKind::Identifier(name) => Expr::Ident(name.as_bytes()),
            ExprKind::FieldAccess { source, field, .. } => Expr::Field(source, field.as_bytes()),
            ExprKind::Binary { op, left, right } => Expr::Binary(binary_op(*op), left, right),
            ExprKind::Unary { op: UnaryOp::Not, expr } => Expr::Not(expr),
            ExprKind::Call { name, args, .. } => Expr::Call(name.as_bytes(), args),
            ExprKind::Introspection(kind) => match kind {
                IntrospectionKind::ActiveInputIndex => Expr::ActiveInputIndex,
                IntrospectionKind::ActiveScriptPubKey
                | IntrospectionKind::ThisBytecodeSize
                | IntrospectionKind::ThisBytecodeSizeDataPrefix
                | IntrospectionKind::TxInputsLength
                | IntrospectionKind::TxOutputsLength
                | IntrospectionKind::TxVersion => Expr::Other,
            },
            ExprKind::IndexedIntrospection { kind, index, .. } => Expr::Indexed(indexed_read(*kind), index),
            ExprKind::UnarySuffix { source, kind: UnarySuffixKind::Length, .. } => Expr::Length(source),
            ExprKind::Slice { source, start, end, .. } => Expr::Slice(source, start, end),
            ExprKind::Array { type_ref, values, .. } => Expr::Array(sil_type(type_ref), values),
            ExprKind::Temporal(_)
            | ExprKind::String(_)
            | ExprKind::DateLiteral(_)
            | ExprKind::New { .. }
            | ExprKind::Split { .. }
            | ExprKind::Append { .. }
            | ExprKind::ArrayIndex { .. }
            | ExprKind::Unary { op: UnaryOp::Neg, .. }
            | ExprKind::Ternary { .. }
            | ExprKind::StructLiteral { .. }
            | ExprKind::NumberWithUnit { .. } => Expr::Other,
        }
    }

    fn write_name<'a>(&self, s: &'a Self::S, index: usize) -> Option<&'a [u8]> {
        match s {
            Statement::FunctionCallAssign { bindings, .. } => Some(bindings.get(index)?.name.as_bytes()),
            Statement::StateFunctionCallAssign { bindings, .. } | Statement::StructDestructure { bindings, .. } => {
                Some(bindings.get(index)?.name.as_bytes())
            }
            _ => None,
        }
    }
}

fn binary_op(op: BinaryOp) -> Op {
    match op {
        BinaryOp::Or => Op::Or,
        BinaryOp::And => Op::And,
        BinaryOp::BitOr => Op::BitOr,
        BinaryOp::BitXor => Op::BitXor,
        BinaryOp::BitAnd => Op::BitAnd,
        BinaryOp::Eq => Op::Eq,
        BinaryOp::Ne => Op::Ne,
        BinaryOp::Lt => Op::Lt,
        BinaryOp::Le => Op::Le,
        BinaryOp::Gt => Op::Gt,
        BinaryOp::Ge => Op::Ge,
        BinaryOp::Add => Op::Add,
        BinaryOp::Sub => Op::Sub,
        BinaryOp::Mul => Op::Mul,
        BinaryOp::Div => Op::Div,
        BinaryOp::Mod => Op::Mod,
    }
}

fn indexed_read(kind: IndexedIntrospectionKind) -> Read {
    match kind {
        IndexedIntrospectionKind::InputValue => Read::InputValue,
        IndexedIntrospectionKind::OutputValue => Read::OutputValue,
        IndexedIntrospectionKind::InputScriptPubKey => Read::InputScriptPubKey,
        IndexedIntrospectionKind::OutputScriptPubKey => Read::OutputScriptPubKey,
        IndexedIntrospectionKind::InputSigScript
        | IndexedIntrospectionKind::InputOutpointTxId
        | IndexedIntrospectionKind::InputOutpointIndex => Read::Other,
    }
}

fn sil_type(ty: &sil::TypeRef) -> Ty {
    match (&ty.base, ty.array_dims.as_slice()) {
        (TypeBase::Int, []) => Ty::Int,
        (TypeBase::Bool, []) => Ty::Bool,
        (TypeBase::Custom(name), []) if name == syntax::word::COVENANT_ID => Ty::CovId,
        (TypeBase::Custom(name), []) if name == syntax::word::P2SH => Ty::P2sh,
        (TypeBase::Byte, [sil::ArrayDim::Dynamic]) => Ty::Bytes,
        (TypeBase::Byte, [sil::ArrayDim::Fixed(size)]) => Ty::FixedBytes(*size),
        _ => Ty::Other,
    }
}

fn source_type(ty: &syntax::TypeRef) -> Ty {
    match (ty.name.as_str(), ty.array) {
        ("int", None) => Ty::Int,
        ("bool", None) => Ty::Bool,
        (syntax::word::COVENANT_ID, None) => Ty::CovId,
        (syntax::word::P2SH, None) => Ty::P2sh,
        ("byte", Some(syntax::ArrayDim::Dynamic)) => Ty::Bytes,
        ("byte", Some(syntax::ArrayDim::Fixed(size))) => Ty::FixedBytes(size),
        _ => Ty::Other,
    }
}

impl<'i> Program for Reader<'i> {
    type Func = sil::FunctionAst<'i>;
    type Contract = sil::ContractAst<'i>;

    fn body<'a>(&self, f: &'a Self::Func) -> &'a [Self::S] {
        &f.body
    }

    fn params_len(&self, f: &Self::Func) -> usize {
        f.params.len()
    }

    fn param<'a>(&self, f: &'a Self::Func, i: usize) -> Option<(&'a [u8], Ty)> {
        let param = f.params.get(i)?;
        Some((param.name.as_bytes(), sil_type(&param.type_ref)))
    }

    fn constants_len(&self, c: &Self::Contract) -> usize {
        c.constants.len()
    }

    fn constant<'a>(&self, c: &'a Self::Contract, i: usize) -> Option<(&'a [u8], Ty, &'a Self::E)> {
        let constant = c.constants.get(i)?;
        Some((constant.name.as_bytes(), sil_type(&constant.type_ref), &constant.expr))
    }

    fn funcs<'a>(&self, c: &'a Self::Contract) -> &'a [Self::Func] {
        &c.functions
    }

    fn func_name<'a>(&self, f: &'a Self::Func) -> &'a [u8] {
        f.name.as_bytes()
    }

    fn entrypoint(&self, f: &Self::Func) -> bool {
        f.entrypoint
    }

    fn contract_name<'a>(&self, c: &'a Self::Contract) -> &'a [u8] {
        c.name.as_bytes()
    }

    fn fields_len(&self, c: &Self::Contract) -> usize {
        c.fields.len()
    }

    fn field<'a>(&self, c: &'a Self::Contract, i: usize) -> Option<&'a [u8]> {
        Some(c.fields.get(i)?.name.as_bytes())
    }

    fn contract_params_len(&self, c: &Self::Contract) -> usize {
        c.params.len()
    }

    fn contract_param<'a>(&self, c: &'a Self::Contract, i: usize) -> Option<&'a [u8]> {
        Some(c.params.get(i)?.name.as_bytes())
    }
}

impl<'i> Source for Reader<'i> {
    type Entry = EntryDecl;
    type Input = ConsumeDecl;
    type Output = EmitOutput;
    type Auth = AuthoredEntryStatement<'i>;
    type Route = AuthoredEntryRoute<'i>;

    fn kind(&self, entry: &Self::Entry) -> Kind {
        match entry.kind {
            EntryKind::Leader => Kind::Leader,
            EntryKind::Delegate => Kind::Delegate,
        }
    }

    fn entry_name<'a>(&self, entry: &'a Self::Entry) -> &'a [u8] {
        entry.name.as_bytes()
    }

    fn inputs<'a>(&self, entry: &'a Self::Entry) -> &'a [Self::Input] {
        &entry.consumes
    }

    fn input<'a>(&self, input: &'a Self::Input) -> (&'a [u8], Cardinality) {
        (input.name.as_bytes(), cardinality(&input.cardinality))
    }

    fn emits<'a>(&self, entry: &'a Self::Entry) -> Emits<'a, Self::Output> {
        match &entry.emits {
            EmitSpec::None => Emits::None,
            EmitSpec::DynamicScript { name } => Emits::Dynamic(name.as_bytes()),
            EmitSpec::Outputs(outputs) => Emits::Outputs(outputs),
        }
    }

    fn output<'a>(&self, output: &'a Self::Output) -> (&'a [u8], Cardinality) {
        (output.name.as_bytes(), cardinality(&output.cardinality))
    }

    fn source_params_len(&self, entry: &Self::Entry) -> usize {
        entry.params.len()
    }

    fn source_param<'a>(&self, entry: &'a Self::Entry, i: usize) -> Option<(&'a [u8], Ty)> {
        let param = entry.params.get(i)?;
        Some((param.name.as_bytes(), source_type(&param.ty)))
    }

    fn authored<'a>(&self, s: &'a Self::Auth) -> Authored<'a, Self::Auth, Self::S, Self::Route> {
        match s {
            AuthoredEntryStatement::Sil(statement) => Authored::Sil(statement),
            AuthoredEntryStatement::Serve { .. } => Authored::Serve,
            AuthoredEntryStatement::Become { routes, .. } => Authored::Become(routes),
            AuthoredEntryStatement::If { then_branch, else_branch, .. } => Authored::If(then_branch, else_branch.as_deref()),
            AuthoredEntryStatement::Block { statements, .. } => Authored::Block(statements),
            AuthoredEntryStatement::ForeignBecome { .. } => Authored::ForeignBecome,
            AuthoredEntryStatement::UnsafeBecome { .. } => Authored::UnsafeBecome,
        }
    }
}

fn cardinality(cardinality: &syntax::Cardinality) -> Cardinality {
    match cardinality {
        syntax::Cardinality::One => Cardinality::One,
        syntax::Cardinality::Range { .. } => Cardinality::Range,
    }
}

impl Bounds for EntryModel<'_> {
    fn input_bounds(&self, i: usize) -> Option<(&[u8], i64, i64)> {
        let input = self.current().inputs().get(i)?;
        let (min, max) = input.cardinality().range_bounds()?;
        Some((input.handle().as_bytes(), min, max))
    }

    fn output_bounds(&self, i: usize) -> Option<(&[u8], i64, i64)> {
        let output = self.current().outputs().get(i)?;
        let (min, max) = output.cardinality().range_bounds()?;
        Some((output.handle().as_bytes(), min, max))
    }
}
