//! Lossless expression observations for authored code. The operator and
//! literal are separate, so (for example) a temporal literal, an integer,
//! and a byte are never confused just because they have the same value.
use crate::ast::Sil;

#[derive(Clone, Copy)]
pub enum Kind {
    Int,
    Temporal,
    Bool,
    Byte,
    String,
    Date,
    Ident,
    Array,
    Call,
    New,
    SplitLeft,
    SplitRight,
    Slice,
    Append,
    Index,
    Not,
    Neg,
    Or,
    And,
    BitOr,
    BitXor,
    BitAnd,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    Ternary,
    ActiveInputIndex,
    ActiveScriptPubKey,
    ThisBytecodeSize,
    ThisBytecodeSizeDataPrefix,
    TxInputsLength,
    TxOutputsLength,
    TxVersion,
    InputValue,
    InputScriptPubKey,
    InputSigScript,
    InputOutpointTxId,
    InputOutpointIndex,
    OutputValue,
    OutputScriptPubKey,
    Struct,
    Field,
    NumberWithUnit,
    Length,
}

pub struct Head<'a> {
    pub kind: Kind,
    pub number: i64,
    pub name: &'a [u8],
    pub arity: usize,
}

pub trait Tree: Sil {
    type Type;
    fn head<'a>(&self, e: &'a Self::E) -> Head<'a>;
    /// Field label (empty on a positional argument) and child in source order.
    fn child<'a>(&self, e: &'a Self::E, index: usize) -> Option<(&'a [u8], &'a Self::E)>;
    fn array_type<'a>(&self, e: &'a Self::E) -> Option<&'a Self::Type>;
    /// Initializer, RHS, condition, call/return arguments, or the three
    /// operands of a loop, in order. Branches are read separately.
    fn operand<'a>(&self, s: &'a Self::S, index: usize) -> Option<&'a Self::E>;
}
