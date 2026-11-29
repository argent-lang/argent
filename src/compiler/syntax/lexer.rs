//! Shared tokenization for Argent syntax and token-aware body passes.
//!
//! Tokens retain the source spans used by parsing and later lowering.

use super::word;
use crate::error::{ArgentError, Result};

pub const RESERVED_GENERATED_PREFIX: &str = "gen__";
pub const RESERVED_GENERATED_TYPE_PREFIX: &str = "Gen__";
pub const RESERVED_GENERATED_MODULE_NAME_PREFIX: &str = "gen__module__";

#[derive(Debug, Clone)]
pub struct Token {
    pub kind: TokenKind,
    pub span: Span,
}

#[cfg(test)]
mod tests;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TokenKind {
    Ident(String),
    Number(String),
    Str(String),
    Arrow,
    Symbol(char),
    Eof,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Span {
    pub start: usize,
    pub end: usize,
}

impl std::fmt::Display for Span {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}..{}", self.start, self.end)
    }
}

pub fn lex_argent_source(source: &str) -> Result<Vec<Token>> {
    lex(source, false)
}

/// Artifact declarations can contain module names assigned by the compiler.
pub(crate) fn lex_artifact_declarations(source: &str) -> Result<Vec<Token>> {
    lex(source, true)
}

fn lex(source: &str, allow_generated_module_names: bool) -> Result<Vec<Token>> {
    let mut lexer = Lexer { source, bytes: source.as_bytes(), pos: 0, tokens: Vec::new(), allow_generated_module_names };
    lexer.run()?;
    Ok(lexer.tokens)
}

/// Interpret a complete number token for consumers that still need an owned integer.
pub(crate) fn parse_number_value(raw: &str) -> Option<i64> {
    if let Some(hex) = raw.strip_prefix("0x").or_else(|| raw.strip_prefix("0X")) {
        return i64::from_str_radix(hex, 16).ok();
    }
    let (base, exponent) = raw.split_once(['e', 'E']).map_or((raw, None), |(base, exponent)| (base, Some(exponent)));
    let mut value = base.replace('_', "").parse::<i128>().ok()?;
    if let Some(exponent) = exponent {
        let exponent = exponent.replace('_', "").parse::<u32>().ok()?;
        value = value.checked_mul(10_i128.checked_pow(exponent)?)?;
    }
    i64::try_from(value).ok()
}

struct Lexer<'a> {
    source: &'a str,
    bytes: &'a [u8],
    pos: usize,
    tokens: Vec<Token>,
    allow_generated_module_names: bool,
}

impl Lexer<'_> {
    fn run(&mut self) -> Result<()> {
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            match b {
                b' ' | b'\t' | b'\r' | b'\n' => self.pos += 1,
                b'/' if self.peek_byte(1) == Some(b'/') => self.skip_line_comment(),
                b'/' if self.peek_byte(1) == Some(b'*') => self.skip_block_comment()?,
                b'"' => self.lex_string()?,
                b'0'..=b'9' => self.lex_number(),
                b'a'..=b'z' | b'A'..=b'Z' | b'_' => self.lex_ident()?,
                b'-' if self.peek_byte(1) == Some(b'>') => {
                    let start = self.pos;
                    self.pos += 2;
                    self.push(TokenKind::Arrow, start, self.pos);
                }
                b'{' | b'}' | b'(' | b')' | b'[' | b']' | b';' | b':' | b',' | b'|' | b'&' | b'^' | b'!' | b'=' | b'+' | b'-'
                | b'*' | b'/' | b'%' | b'<' | b'>' | b'.' => {
                    let start = self.pos;
                    self.pos += 1;
                    self.push(TokenKind::Symbol(b as char), start, self.pos);
                }
                _ => {
                    let unexpected = self.source[self.pos..].chars().next().expect("lexer position is within source");
                    return Err(self.error_at(self.pos, format!("unexpected character `{unexpected}`")));
                }
            }
        }
        self.push(TokenKind::Eof, self.pos, self.pos);
        Ok(())
    }

    fn peek_byte(&self, offset: usize) -> Option<u8> {
        self.bytes.get(self.pos + offset).copied()
    }

    fn skip_line_comment(&mut self) {
        while self.pos < self.bytes.len() && self.bytes[self.pos] != b'\n' {
            self.pos += 1;
        }
    }

    fn skip_block_comment(&mut self) -> Result<()> {
        let start = self.pos;
        self.pos += 2;
        let mut depth = 1;

        while self.pos < self.bytes.len() {
            match (self.peek_byte(0), self.peek_byte(1)) {
                (Some(b'/'), Some(b'*')) => {
                    depth += 1;
                    self.pos += 2;
                }
                (Some(b'*'), Some(b'/')) => {
                    depth -= 1;
                    self.pos += 2;
                    if depth == 0 {
                        return Ok(());
                    }
                }
                _ => self.pos += 1,
            }
        }

        Err(self.error_at(start, "unterminated block comment"))
    }

    fn lex_string(&mut self) -> Result<()> {
        let start = self.pos;
        self.pos += 1;
        while self.pos < self.bytes.len() {
            match self.bytes[self.pos] {
                b'"' => {
                    self.pos += 1;
                    let value = serde_json::from_str::<String>(&self.source[start..self.pos])
                        .map_err(|err| self.error_at(start, format!("invalid string literal: {err}")))?;
                    self.push(TokenKind::Str(value), start, self.pos);
                    return Ok(());
                }
                b'\\' => {
                    self.pos += 1;
                    self.bytes.get(self.pos).ok_or_else(|| self.error_at(self.pos, "unterminated string escape"))?;
                    self.pos += 1;
                }
                _ => self.pos += 1,
            }
        }
        Err(self.error_at(start, "unterminated string"))
    }

    fn lex_number(&mut self) {
        let start = self.pos;
        if self.peek_byte(0) == Some(b'0') && matches!(self.peek_byte(1), Some(b'x' | b'X')) {
            self.pos += 2;
            while matches!(self.peek_byte(0), Some(b'0'..=b'9' | b'a'..=b'f' | b'A'..=b'F')) {
                self.pos += 1;
            }
        } else {
            while matches!(self.peek_byte(0), Some(b'0'..=b'9' | b'_')) {
                self.pos += 1;
            }
            if matches!(self.peek_byte(0), Some(b'e' | b'E')) {
                self.pos += 1;
                while matches!(self.peek_byte(0), Some(b'0'..=b'9' | b'_')) {
                    self.pos += 1;
                }
            }
        }
        self.push(TokenKind::Number(self.source[start..self.pos].to_string()), start, self.pos);
    }

    fn lex_ident(&mut self) -> Result<()> {
        let start = self.pos;
        while matches!(self.peek_byte(0), Some(b'a'..=b'z' | b'A'..=b'Z' | b'0'..=b'9' | b'_')) {
            self.pos += 1;
        }
        let ident = self.source[start..self.pos].to_string();
        if ident == word::LEGACY_COVENANT_ID {
            return Err(self.error_at(start, format!("`{}` was renamed to `{}`", word::LEGACY_COVENANT_ID, word::COVENANT_ID)));
        }
        let generated_prefix =
            [RESERVED_GENERATED_PREFIX, RESERVED_GENERATED_TYPE_PREFIX].into_iter().find(|prefix| ident.starts_with(prefix));
        if let Some(generated_prefix) = generated_prefix
            && !(self.allow_generated_module_names && ident.starts_with(RESERVED_GENERATED_MODULE_NAME_PREFIX))
        {
            return Err(self.error_at(start, format!("identifier `{ident}` uses reserved generated namespace `{generated_prefix}`")));
        }
        self.push(TokenKind::Ident(ident), start, self.pos);
        Ok(())
    }

    fn error_at(&self, byte_offset: usize, message: impl Into<String>) -> ArgentError {
        ArgentError::in_source(self.source, byte_offset, message)
    }

    fn push(&mut self, kind: TokenKind, start: usize, end: usize) {
        self.tokens.push(Token { kind, span: Span { start, end } });
    }
}
