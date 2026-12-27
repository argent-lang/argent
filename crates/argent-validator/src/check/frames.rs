//! Extract and check the compiled frames of an app's local actors.

use alloc::vec::Vec;
use core::fmt;

use crate::frames::{Frame, first_conflict};

/// Raw compiled data. The reader does not need to validate the state span.
pub struct CompiledFrame<'a> {
    pub bytecode: &'a [u8],
    pub offset: usize,
    pub len: usize,
}

pub trait FrameReader {
    /// Yield every local actor and its referenced contract name in artifact
    /// order.
    fn actors(&self) -> impl Iterator<Item = (&str, &str)>;

    /// Look up a contract by its embedded name, even if its span is invalid.
    fn compiled_frame(&self, contract: &str) -> Option<CompiledFrame<'_>>;
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TemplateFrameLengths {
    pub prefix: usize,
    pub state: usize,
    pub suffix: usize,
    pub total: usize,
}

impl fmt::Display for TemplateFrameLengths {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            formatter,
            "prefix length {}, state length {}, suffix length {}, total length {}",
            self.prefix, self.state, self.suffix, self.total
        )
    }
}

impl From<&Frame<'_>> for TemplateFrameLengths {
    fn from(frame: &Frame<'_>) -> Self {
        Self {
            prefix: frame.state_start,
            state: frame.state_end - frame.state_start,
            suffix: frame.bytecode.len() - frame.state_end,
            total: frame.bytecode.len(),
        }
    }
}

pub enum FrameError<'a> {
    MissingContract { actor: &'a str, contract: &'a str },
    InvalidStateSpan { actor: &'a str, contract: &'a str, offset: usize, state_len: usize, total_len: usize },
    Ambiguous { first_actor: &'a str, first_frame: TemplateFrameLengths, second_actor: &'a str, second_frame: TemplateFrameLengths },
}

/// Return the exclusive state end if the entire span fits in the bytecode.
/// Checking against the available bytes also bounds the final addition.
pub fn checked_span_end(bytecode_len: usize, offset: usize, len: usize) -> Option<usize> {
    if offset > bytecode_len || len > bytecode_len - offset {
        return None;
    }
    Some(offset + len)
}

pub fn verify(reader: &impl FrameReader) -> Result<(), FrameError<'_>> {
    let mut frames = Vec::new();
    let mut names = Vec::new();
    for (actor, contract) in reader.actors() {
        let CompiledFrame { bytecode, offset, len } =
            reader.compiled_frame(contract).ok_or(FrameError::MissingContract { actor, contract })?;
        let Some(state_end) = checked_span_end(bytecode.len(), offset, len) else {
            return Err(FrameError::InvalidStateSpan { actor, contract, offset, state_len: len, total_len: bytecode.len() });
        };
        names.push(actor);
        frames.push(Frame { bytecode, state_start: offset, state_end });
    }

    // Check for conflicts only after all contracts and spans have been read.
    if let Some((i, j)) = first_conflict(&frames) {
        return Err(FrameError::Ambiguous {
            first_actor: names[i],
            first_frame: (&frames[i]).into(),
            second_actor: names[j],
            second_frame: (&frames[j]).into(),
        });
    }
    Ok(())
}
