//! Public method identity, fixed-width statement encoding and entry bus roles.

use kaspa_txscript::{
    MAX_SCRIPT_ELEMENT_SIZE, MAX_SCRIPTS_SIZE,
    opcodes::{
        OP_DATA_MAX_VAL,
        codes::{OpPushData1, OpPushData2, OpPushData4},
    },
    script_builder::ScriptBuilder,
    serialize_i64,
};
use serde::{Deserialize, Serialize};
use silverscript_abi::{ArtifactValue, MAX_SIGNATURE_SCRIPT_LEN};

pub const BUS_PARAMETER: &str = "gen__dispatch_bus";
pub const METHOD_ID_WIDTH: usize = 32;
pub const DISPATCH_CODEC_VERSION: u32 = 1;
const METHOD_DOMAIN: &[u8] = b"Argent/dispatch/method/v1\0";

/// The generated serving parameter name for an index in the artifact method table.
pub fn bus_parameter_name(ordinal: usize) -> String {
    format!("{BUS_PARAMETER}_{ordinal}")
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum DispatchType {
    Bool,
    Int,
    Byte,
    Bytes { len: usize },
    Struct { fields: Vec<DispatchField> },
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DispatchField {
    pub name: String,
    pub ty: DispatchType,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DispatchMethod {
    pub version: u32,
    pub interface: String,
    pub method: String,
    pub params: Vec<DispatchType>,
    pub result: DispatchType,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum DispatchBus {
    Empty,
    Serve { method: DispatchMethod },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DispatchLayout {
    pub method_id: [u8; METHOD_ID_WIDTH],
    pub push_header: Vec<u8>,
    pub result_offset: usize,
    pub statement_len: usize,
}

impl DispatchLayout {
    /// The serving parameter name used by legacy artifacts.
    pub fn parameter_name(&self) -> String {
        format!("{BUS_PARAMETER}_{}", super::encode_hex(&self.method_id))
    }
}

#[derive(Debug, Clone)]
pub struct DispatchStatement {
    pub arguments: Vec<ArtifactValue>,
    pub result: ArtifactValue,
}

impl DispatchStatement {
    pub fn new(arguments: Vec<ArtifactValue>, result: impl Into<ArtifactValue>) -> Self {
        Self { arguments, result: result.into() }
    }
}

#[derive(Debug, thiserror::Error)]
pub enum DispatchError {
    #[error("invalid dispatch schema or statement exceeds the script size limit")]
    InvalidSchema,
    #[error("unsupported dispatch codec version {0}")]
    UnsupportedVersion(u32),
    #[error("dispatch value does not match fixed schema {0:?}")]
    Value(DispatchType),
    #[error("dispatch statement requires {expected} arguments, got {actual}")]
    Arity { expected: usize, actual: usize },
    #[error("this entry requires a dispatch statement")]
    Missing,
    #[error("this entry does not accept a dispatch statement")]
    Unexpected,
    #[error("this entry received more than one dispatch statement")]
    Duplicate,
}

fn u32_bytes(value: usize) -> Result<[u8; 4], DispatchError> {
    Ok(u32::try_from(value).map_err(|_| DispatchError::InvalidSchema)?.to_le_bytes())
}

fn append_name(out: &mut Vec<u8>, name: &str) -> Result<(), DispatchError> {
    if name.is_empty() {
        return Err(DispatchError::InvalidSchema);
    }
    out.extend(u32_bytes(name.len())?);
    out.extend(name.as_bytes());
    Ok(())
}

impl DispatchType {
    fn describe(&self, out: &mut Vec<u8>) -> Result<usize, DispatchError> {
        let width = match self {
            Self::Bool => {
                out.push(1);
                1
            }
            Self::Int => {
                out.push(2);
                8
            }
            Self::Byte => {
                out.push(3);
                1
            }
            Self::Bytes { len } => {
                if *len == 0 {
                    return Err(DispatchError::InvalidSchema);
                }
                out.push(4);
                out.extend(u32_bytes(*len)?);
                *len
            }
            Self::Struct { fields } => {
                if fields.is_empty() {
                    return Err(DispatchError::InvalidSchema);
                }
                out.push(5);
                out.extend(u32_bytes(fields.len())?);
                let mut names = std::collections::BTreeSet::new();
                let mut width = 0usize;
                for field in fields {
                    if !names.insert(&field.name) {
                        return Err(DispatchError::InvalidSchema);
                    }
                    append_name(out, &field.name)?;
                    width = width.checked_add(field.ty.describe(out)?).ok_or(DispatchError::InvalidSchema)?;
                }
                width
            }
        };
        if width >= MAX_SCRIPTS_SIZE {
            return Err(DispatchError::InvalidSchema);
        }
        Ok(width)
    }

    pub fn width(&self) -> Result<usize, DispatchError> {
        self.describe(&mut Vec::new())
    }

    fn encode(&self, value: &ArtifactValue, out: &mut Vec<u8>) -> Result<(), DispatchError> {
        let mismatch = || DispatchError::Value(self.clone());
        match (self, value) {
            (Self::Bool, ArtifactValue::Bool(value)) => out.push(u8::from(*value)),
            (Self::Int, ArtifactValue::Int(value)) => {
                let encoded = serialize_i64(*value, Some(8)).map_err(|_| mismatch())?;
                out.extend(encoded);
            }
            (Self::Byte, ArtifactValue::Byte(value)) => out.push(*value),
            (Self::Bytes { len }, ArtifactValue::Bytes(value)) if value.len() == *len => out.extend(value),
            (Self::Struct { fields }, ArtifactValue::Object(values)) if fields.len() == values.len() => {
                for field in fields {
                    field.ty.encode(values.get(&field.name).ok_or_else(mismatch)?, out)?;
                }
            }
            _ => return Err(mismatch()),
        }
        Ok(())
    }
}

impl DispatchMethod {
    pub fn layout(&self) -> Result<DispatchLayout, DispatchError> {
        if self.version != DISPATCH_CODEC_VERSION {
            return Err(DispatchError::UnsupportedVersion(self.version));
        }
        let mut descriptor = METHOD_DOMAIN.to_vec();
        append_name(&mut descriptor, &self.interface)?;
        append_name(&mut descriptor, &self.method)?;
        descriptor.extend(u32_bytes(self.params.len())?);
        let mut result_offset = METHOD_ID_WIDTH;
        for param in &self.params {
            result_offset = result_offset.checked_add(param.describe(&mut descriptor)?).ok_or(DispatchError::InvalidSchema)?;
        }
        let statement_len = result_offset.checked_add(self.result.describe(&mut descriptor)?).ok_or(DispatchError::InvalidSchema)?;
        // Leave room for the redeem-script push, whose actual size is checked during composition.
        if statement_len >= MAX_SIGNATURE_SCRIPT_LEN || statement_len > MAX_SCRIPT_ELEMENT_SIZE {
            return Err(DispatchError::InvalidSchema);
        }
        // Every statement includes a method ID, so empty and small-integer pushes are impossible.
        let push_header = if statement_len <= usize::from(OP_DATA_MAX_VAL) {
            vec![statement_len as u8]
        } else if let Ok(len) = u8::try_from(statement_len) {
            vec![OpPushData1, len]
        } else if let Ok(len) = u16::try_from(statement_len) {
            let [low, high] = len.to_le_bytes();
            vec![OpPushData2, low, high]
        } else {
            let [byte0, byte1, byte2, byte3] = u32_bytes(statement_len)?;
            vec![OpPushData4, byte0, byte1, byte2, byte3]
        };
        let push_size = statement_len + push_header.len();
        if push_size > MAX_SCRIPTS_SIZE || push_size + ScriptBuilder::canonical_data_size(&[0; 4]) + 1 > MAX_SIGNATURE_SCRIPT_LEN {
            return Err(DispatchError::InvalidSchema);
        }
        let method_id = *blake3::hash(&descriptor).as_bytes();
        Ok(DispatchLayout { method_id, push_header, result_offset, statement_len })
    }

    pub fn encode(&self, statement: &DispatchStatement) -> Result<Vec<u8>, DispatchError> {
        if self.params.len() != statement.arguments.len() {
            return Err(DispatchError::Arity { expected: self.params.len(), actual: statement.arguments.len() });
        }
        let layout = self.layout()?;
        let mut bytes = Vec::with_capacity(layout.statement_len);
        bytes.extend(layout.method_id);
        for (ty, argument) in self.params.iter().zip(&statement.arguments) {
            ty.encode(argument, &mut bytes)?;
        }
        self.result.encode(&statement.result, &mut bytes)?;
        Ok(bytes)
    }
}

impl DispatchBus {
    pub fn encode(&self, statement: Option<&DispatchStatement>) -> Result<Vec<u8>, DispatchError> {
        match (self, statement) {
            (Self::Empty, None) => Ok(Vec::new()),
            (Self::Empty, Some(_)) => Err(DispatchError::Unexpected),
            (Self::Serve { .. }, None) => Err(DispatchError::Missing),
            (Self::Serve { method }, Some(statement)) => method.encode(statement),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn statement_push_header_matches_script_builder_at_boundaries() {
        let max_statement_len = MAX_SIGNATURE_SCRIPT_LEN - 5 - ScriptBuilder::canonical_data_size(&[0; 4]) - 1;
        for len in [METHOD_ID_WIDTH + 1, 75, 76, 255, 256, 65_535, 65_536, max_statement_len] {
            let method = DispatchMethod {
                version: DISPATCH_CODEC_VERSION,
                interface: "Service".to_string(),
                method: "read".to_string(),
                params: Vec::new(),
                result: DispatchType::Bytes { len: len - METHOD_ID_WIDTH },
            };
            let layout = method.layout().expect("statement fits");
            assert_eq!(layout.statement_len, len);

            let statement = DispatchStatement::new(vec![], ArtifactValue::Bytes(vec![0xab; len - METHOD_ID_WIDTH]));
            let payload = method.encode(&statement).expect("statement encodes");
            let mut builder = ScriptBuilder::new();
            builder.add_data(&payload).expect("statement push fits");
            let script = builder.drain();
            assert_eq!(layout.push_header, &script[..script.len() - len], "statement length {len}");
        }

        let method = DispatchMethod {
            version: DISPATCH_CODEC_VERSION,
            interface: "Service".to_string(),
            method: "read".to_string(),
            params: Vec::new(),
            result: DispatchType::Bytes { len: max_statement_len + 1 - METHOD_ID_WIDTH },
        };
        assert!(matches!(method.layout(), Err(DispatchError::InvalidSchema)));
    }
}
