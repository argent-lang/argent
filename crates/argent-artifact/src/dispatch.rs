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

impl DispatchType {
    // KCC-1 §3.5.1 groups fields by their ordered types. Keep their names local to the value encoder.
    fn describe(&self, out: &mut String) -> Result<usize, DispatchError> {
        let width = match self {
            Self::Bool => {
                out.push_str("bool");
                1
            }
            Self::Int => {
                out.push_str("int");
                8
            }
            Self::Byte => {
                out.push_str("byte");
                1
            }
            Self::Bytes { len } => {
                if *len == 0 {
                    return Err(DispatchError::InvalidSchema);
                }
                out.push_str(&format!("byte[{len}]"));
                *len
            }
            Self::Struct { fields } => {
                if fields.is_empty() {
                    return Err(DispatchError::InvalidSchema);
                }
                out.push('{');
                let mut names = std::collections::BTreeSet::new();
                let mut width = 0usize;
                for (index, field) in fields.iter().enumerate() {
                    if field.name.is_empty() || !names.insert(&field.name) {
                        return Err(DispatchError::InvalidSchema);
                    }
                    if index > 0 {
                        out.push(',');
                    }
                    width = width.checked_add(field.ty.describe(out)?).ok_or(DispatchError::InvalidSchema)?;
                }
                out.push('}');
                width
            }
        };
        if width >= MAX_SCRIPTS_SIZE {
            return Err(DispatchError::InvalidSchema);
        }
        Ok(width)
    }

    pub fn width(&self) -> Result<usize, DispatchError> {
        self.describe(&mut String::new())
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
        // Artifact names must not introduce signature delimiters.
        for name in [&self.interface, &self.method] {
            let mut chars = name.chars();
            if !matches!(chars.next(), Some('a'..='z' | 'A'..='Z' | '_')) || !chars.all(|ch| ch.is_ascii_alphanumeric() || ch == '_') {
                return Err(DispatchError::InvalidSchema);
            }
        }
        let mut signature = format!("{}::{}(", self.interface, self.method);
        let mut result_offset = METHOD_ID_WIDTH;
        for (index, param) in self.params.iter().enumerate() {
            if index > 0 {
                signature.push(',');
            }
            result_offset = result_offset.checked_add(param.describe(&mut signature)?).ok_or(DispatchError::InvalidSchema)?;
        }
        signature.push_str(")->");
        let statement_len = result_offset.checked_add(self.result.describe(&mut signature)?).ok_or(DispatchError::InvalidSchema)?;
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
        let method_id = *blake3::hash(signature.as_bytes()).as_bytes();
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
    fn method_id_groups_ordered_record_types_in_arguments_and_results() {
        use DispatchType::{Bool, Byte, Bytes, Int, Struct};
        let field = |name: &str, ty| DispatchField { name: name.into(), ty };
        let nested = Struct { fields: vec![field("ok", Bool), field("data", Bytes { len: 12 })] };
        let mut method = DispatchMethod {
            version: DISPATCH_CODEC_VERSION,
            interface: "Oracle".into(),
            method: "read".into(),
            params: vec![Struct { fields: vec![field("n", Int), field("nested", nested.clone())] }, Byte],
            result: nested.clone(),
        };
        let id = method.layout().unwrap().method_id;
        assert_eq!(id, *blake3::hash(b"Oracle::read({int,{bool,byte[12]}},byte)->{bool,byte[12]}").as_bytes());
        method.params = vec![Int, nested, Byte];
        assert_ne!(method.layout().unwrap().method_id, id);
        method.params.clear();
        assert_eq!(method.layout().unwrap().method_id, *blake3::hash(b"Oracle::read()->{bool,byte[12]}").as_bytes());
        for (interface, name) in [("A::B", "read"), ("A", "B::read")] {
            let invalid = DispatchMethod { interface: interface.into(), method: name.into(), ..method.clone() };
            assert!(matches!(invalid.layout(), Err(DispatchError::InvalidSchema)));
        }

        // Local object keys still need to be usable even though the signature omits them.
        for name in ["", "n"] {
            method.result = Struct { fields: vec![field("n", Int), field(name, Bool)] };
            assert!(matches!(method.layout(), Err(DispatchError::InvalidSchema)));
        }
    }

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
