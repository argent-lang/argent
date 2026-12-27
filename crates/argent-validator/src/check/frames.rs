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

/// Read the raw embedded contracts of all local actors in artifact order.
pub trait FrameReader<'a> {
    /// Number of local actors.
    fn actor_count(&self) -> usize;

    /// Look up an actor at an index below `actor_count()`. Return `None` if
    /// its embedded contract is missing. Return invalid spans as supplied.
    fn compiled_frame(&self, actor: usize) -> Option<CompiledFrame<'a>>;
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

/// Actor indices refer to the reader's artifact order.
pub enum FrameError {
    MissingContract { actor: usize },
    InvalidStateSpan { actor: usize, offset: usize, state_len: usize, total_len: usize },
    Ambiguous { first_actor: usize, first_frame: TemplateFrameLengths, second_actor: usize, second_frame: TemplateFrameLengths },
}

/// Return the exclusive state end if the entire span fits in the bytecode.
/// Checking against the available bytes also bounds the final addition.
pub fn checked_span_end(bytecode_len: usize, offset: usize, len: usize) -> Option<usize> {
    if offset > bytecode_len || len > bytecode_len - offset {
        return None;
    }
    Some(offset + len)
}

fn read_frames<'a>(reader: &impl FrameReader<'a>) -> Result<Vec<Frame<'a>>, FrameError> {
    let mut collected = Vec::new();
    let count = reader.actor_count();
    let mut actor = 0;
    while actor < count {
        let Some(CompiledFrame { bytecode, offset, len }) = reader.compiled_frame(actor) else {
            return Err(FrameError::MissingContract { actor });
        };
        let total_len = bytecode.len();
        let Some(state_end) = checked_span_end(total_len, offset, len) else {
            return Err(FrameError::InvalidStateSpan { actor, offset, state_len: len, total_len });
        };
        collected.push(Frame { bytecode, state_start: offset, state_end });
        actor += 1;
    }

    Ok(collected)
}

#[expect(clippy::question_mark, reason = "The pinned Aeneas model cannot translate Result::branch")]
pub fn verify<'a>(reader: &impl FrameReader<'a>) -> Result<(), FrameError> {
    // Check for conflicts only after all contracts and spans have been read.
    let collected = match read_frames(reader) {
        Ok(collected) => collected,
        Err(error) => return Err(error),
    };
    if let Some((i, j)) = first_conflict(&collected) {
        return Err(FrameError::Ambiguous {
            first_actor: i,
            first_frame: (&collected[i]).into(),
            second_actor: j,
            second_frame: (&collected[j]).into(),
        });
    }
    Ok(())
}
