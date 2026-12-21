//! Entry control flow and transitions parsed on the shared source cursor.

use silverscript_lang::ast::Statement;

use super::{AuthoredEntryRoute, AuthoredEntryStatement, AuthoredSuccessor, NamePath, Origin, Parser, RouteId, TokenKind, word};
use crate::error::Result;

impl<'src> Parser<'src> {
    pub(super) fn parse_entry_statement_sequence(&mut self, top_level: bool) -> Result<Vec<AuthoredEntryStatement<'src>>> {
        let mut statements = Vec::new();
        while !self.check_symbol('}') && !self.is_eof() {
            if self.consume_symbol(';') {
                continue;
            }
            let statement = self.parse_entry_statement(top_level)?;
            if let AuthoredEntryStatement::Serve { span, .. } = &statement
                && statements.iter().any(|item| matches!(item, AuthoredEntryStatement::Serve { .. }))
            {
                return Err(self.file.error_at(span.start(), "an entry may contain only one serve"));
            }
            statements.push(statement);
        }
        Ok(statements)
    }

    pub(super) fn is_serve_start(&self) -> bool {
        self.check_ident("serve")
            && matches!(self.tokens.get(self.pos + 1).map(|token| &token.kind), Some(TokenKind::Ident(_)))
            && matches!(self.tokens.get(self.pos + 2).map(|token| &token.kind), Some(TokenKind::Symbol('.' | ':')))
    }

    fn parse_entry_statement(&mut self, top_level: bool) -> Result<AuthoredEntryStatement<'src>> {
        let start = self.current().span.start;
        if self.is_serve_start() {
            if !top_level {
                return Err(self.error("serve must be unconditional at entry-body scope"));
            }
            self.advance();
            let interface_start = self.current().span.start;
            let mut segments = vec![self.expect_any_ident()?];
            let (method, method_span, interface_end) = loop {
                let interface_end = self.previous().span.end;
                if !self.consume_path_separator()? {
                    return Err(self.error("expected `::` in serve target `Interface::method`"));
                }
                let start = self.current().span.start;
                let segment = self.expect_any_ident()?;
                if !self.check_symbol(':') && !self.check_symbol('.') {
                    break (segment, self.sil_span(start, self.previous().span.end), interface_end);
                }
                segments.push(segment);
            };
            self.expect_ident("as")?;
            self.expect_symbol('|')?;
            let mut binders: Vec<(String, silverscript_lang::ast::Span<'src>)> = Vec::new();
            if !self.check_symbol('|') {
                loop {
                    let start = self.current().span.start;
                    let name = self.expect_any_ident()?;
                    self.check_interface_identifier("serve binder", &name, start)?;
                    if binders.iter().any(|(binder, _)| binder == &name) {
                        return Err(self.file.error_at(start, format!("repeated serve binder `{name}`")));
                    }
                    binders.push((name, self.sil_span(start, self.previous().span.end)));
                    if !self.consume_symbol(',') {
                        break;
                    }
                }
            }
            self.expect_symbol('|')?;
            self.expect_symbol('=')?;
            self.expect_symbol('>')?;
            let answer_start = self.pos;
            let braced = self.check_symbol('{');
            const MISSING_RETURN: &str = "serve block must end with a single-value return";
            if braced && matches!(self.tokens.get(self.pos + 1).map(|token| &token.kind), Some(TokenKind::Symbol('}'))) {
                return Err(self.error(MISSING_RETURN));
            }
            let (prefix, answer) = match self.parse_expression() {
                Ok(answer) => (Vec::new(), answer),
                // Keep parsing anonymous struct literals as expressions so they retain their dispatch diagnostic.
                Err(_) if braced => {
                    self.pos = answer_start;
                    self.expect_symbol('{')?;
                    let mut prefix = self.parse_sil_statement_sequence()?;
                    let answer = match prefix.pop() {
                        Some(Statement::Return { mut exprs, .. }) if exprs.len() == 1 => exprs.remove(0),
                        _ => return Err(self.error(MISSING_RETURN)),
                    };
                    self.expect_symbol('}')?;
                    (prefix, answer)
                }
                Err(error) => return Err(error),
            };
            self.expect_symbol(';')?;
            return Ok(AuthoredEntryStatement::Serve {
                interface: NamePath {
                    segments,
                    origin: Origin::Authored { source: self.file.id, start: interface_start, end: interface_end },
                },
                method,
                method_span,
                binders,
                prefix,
                answer: Box::new(answer),
                span: self.sil_span(start, self.previous().span.end),
            });
        }
        if self.braced_assignment_start() {
            return Ok(AuthoredEntryStatement::Sil(Box::new(self.parse_sil_statement()?)));
        }
        if self.consume_symbol('{') {
            let statements = self.parse_entry_statement_sequence(false)?;
            self.expect_symbol('}')?;
            return Ok(AuthoredEntryStatement::Block { statements, span: self.sil_span(start, self.previous().span.end) });
        }
        if self.consume_ident(word::IF) {
            self.expect_symbol('(')?;
            let condition = self.parse_expression()?;
            self.expect_symbol(')')?;
            let then_branch = self.parse_entry_branch()?;
            let else_branch = if self.consume_ident(word::ELSE) { Some(self.parse_entry_branch()?) } else { None };
            return Ok(AuthoredEntryStatement::If {
                condition,
                then_branch,
                else_branch,
                span: self.sil_span(start, self.previous().span.end),
            });
        }
        if self.check_ident("unsafe") && self.peek_ident(1, word::BECOME) {
            self.advance();
            self.advance();
            let output = self.expect_any_ident()?;
            self.expect_symbol(';')?;
            return Ok(AuthoredEntryStatement::UnsafeBecome { output, span: self.sil_span(start, self.previous().span.end) });
        }
        if self.consume_ident(word::BECOME) {
            let routes = self.parse_entry_routes()?;
            return Ok(AuthoredEntryStatement::Become { routes, span: self.sil_span(start, self.previous().span.end) });
        }
        if self.check_ident(word::REQUIRE)
            && matches!(self.tokens.get(self.pos + 1).map(|token| &token.kind), Some(TokenKind::Ident(_)))
            && matches!(self.tokens.get(self.pos + 2).map(|token| &token.kind), Some(TokenKind::Symbol('.')))
            && self.peek_ident(3, word::OUTPUTS)
            && self.peek_ident(4, word::BECOME)
        {
            self.expect_ident(word::REQUIRE)?;
            let group_start = self.current().span.start;
            let group = self.expect_any_ident()?;
            let group_end = self.previous().span.end;
            self.expect_symbol('.')?;
            self.expect_ident(word::OUTPUTS)?;
            self.expect_ident(word::BECOME)?;
            let routes = self.parse_entry_routes()?;
            return Ok(AuthoredEntryStatement::ForeignBecome {
                group: NamePath {
                    segments: vec![group],
                    origin: Origin::Authored { source: self.file.id, start: group_start, end: group_end },
                },
                routes,
                span: self.sil_span(start, self.previous().span.end),
            });
        }
        Ok(AuthoredEntryStatement::Sil(Box::new(self.parse_sil_statement()?)))
    }

    fn parse_entry_branch(&mut self) -> Result<Box<AuthoredEntryStatement<'src>>> {
        let statement = self.parse_entry_statement(false)?;
        // Give an unbraced unsafe handoff the same branch shape as a braced one.
        let branch = match statement {
            AuthoredEntryStatement::UnsafeBecome { span, .. } => AuthoredEntryStatement::Block { statements: vec![statement], span },
            other => other,
        };
        Ok(Box::new(branch))
    }

    fn parse_entry_routes(&mut self) -> Result<Vec<AuthoredEntryRoute<'src>>> {
        if self.consume_symbol('{') {
            let mut routes = Vec::new();
            while !self.check_symbol('}') && !self.is_eof() {
                if self.check_ident(word::BECOME) {
                    return Err(self.error("nested `become` blocks are not supported yet"));
                }
                routes.push(self.parse_entry_route()?);
                self.expect_list_separator_or_end('}')?;
            }
            self.expect_symbol('}')?;
            self.consume_symbol(';');
            Ok(routes)
        } else {
            let route = self.parse_entry_route()?;
            self.consume_symbol(';');
            Ok(vec![route])
        }
    }

    fn parse_entry_route(&mut self) -> Result<AuthoredEntryRoute<'src>> {
        let output_start = self.current().span.start;
        let output = self.expect_any_ident()?;
        let output_end = self.previous().span.end;

        // The lexer leaves `<-` as two symbols so comparisons such as `x<-1` remain valid.
        // Require adjacent symbols when parsing a route arrow.
        if !self.check_symbol('<')
            || !self
                .tokens
                .get(self.pos + 1)
                .is_some_and(|token| matches!(token.kind, TokenKind::Symbol('-')) && self.current().span.end == token.span.start)
        {
            return Err(self.error("every `become` route must name its output with `output <- successor`"));
        }

        self.pos += 2;

        let successor_start = self.current().span.start;
        let successor = if self.check_ident(word::SELF)
            && matches!(
                self.tokens.get(self.pos + 1).map(|token| &token.kind),
                Some(TokenKind::Symbol(',' | ';' | '}') | TokenKind::Eof)
            ) {
            self.advance();
            AuthoredSuccessor::SelfRef {
                origin: Origin::Authored { source: self.file.id, start: successor_start, end: self.previous().span.end },
            }
        } else {
            let mut depth = 0usize;
            let mut open = None;
            for index in self.pos..self.tokens.len() {
                match self.tokens[index].kind {
                    TokenKind::Symbol('(') if depth == 0 => {
                        open = Some(index);
                        break;
                    }
                    TokenKind::Symbol('[' | '{' | '<') => depth += 1,
                    TokenKind::Symbol(']' | '}' | '>') if depth > 0 => depth -= 1,
                    TokenKind::Symbol(',' | ';' | ')' | '}') | TokenKind::Eof if depth == 0 => break,
                    _ => {}
                }
            }
            let open = open.ok_or_else(|| self.error("expected `(` after become target"))?;
            let many = open >= self.pos + 2
                && matches!(self.tokens[open - 2].kind, TokenKind::Symbol('['))
                && matches!(self.tokens[open - 1].kind, TokenKind::Symbol(']'));
            let target_end = if many { open - 2 } else { open };
            self.expression_end = Some(target_end);
            let actor = self.parse_expression();
            self.expression_end = None;
            let actor = actor?;
            if self.pos != target_end {
                return Err(self.error("expected `(` after become target"));
            }
            if many {
                self.expect_symbol('[')?;
                self.expect_symbol(']')?;
            }
            self.expect_symbol('(')?;
            let state = if self.check_symbol(')') { None } else { Some(Box::new(self.parse_expression()?)) };
            self.expect_symbol(')')?;
            AuthoredSuccessor::Constructed { actor: Box::new(actor), state, many }
        };
        let id = RouteId(self.next_route_id);
        self.next_route_id += 1;
        Ok(AuthoredEntryRoute {
            id,
            output: NamePath {
                segments: vec![output],
                origin: Origin::Authored { source: self.file.id, start: output_start, end: output_end },
            },
            successor,
        })
    }
}

#[cfg(test)]
mod tests;
