use super::Reader;
use crate::compiler::{model::AppCompilationContext, syntax::node::DeclId};
use crate::error::{ArgentError, Result};
use argent_validator::check::functions::{Command, Declaration, Functions, Syntax};
use silverscript_lang::ast::{FunctionAst, Statement};

impl<'i> Functions<Statement<'i>> for AppCompilationContext<'i> {
    fn count(&self, actor: DeclId) -> Result<usize> {
        Ok(self.functions.len() + self.actor_by_decl(actor)?.functions.len())
    }

    fn function(&self, actor: DeclId, index: usize) -> Result<Declaration<'_, Statement<'i>>> {
        let (owner, member, f, name) = if let Some(&(id, f)) = self.functions.get(index) {
            let name = self.types.display_names.get(&id).ok_or_else(|| ArgentError::new("missing global name"))?;
            (id, None, f, name)
        } else {
            let member = index - self.functions.len();
            let f = self.actor_by_decl(actor)?.functions.get(member).ok_or_else(|| ArgentError::new("missing actor function"))?;
            (actor, Some(member), f, &f.name)
        };
        Ok(Declaration {
            name: name.as_bytes(),
            params: f.params.len(),
            returns: usize::from(f.return_ty.is_some()),
            body: self.resolution.function_body(owner, member)?,
        })
    }
}

impl<'i> Syntax for Reader<'i> {
    fn signature(&self, f: &FunctionAst<'i>) -> (usize, bool, usize) {
        (f.attributes.len(), f.returns_tuple, f.return_types.len())
    }

    fn command<'a>(&self, s: &'a Statement<'i>) -> Command<'a, Statement<'i>> {
        match s {
            Statement::VariableDefinition { expr, .. } => Command::Let(expr.is_some()),
            Statement::TupleAssignment { .. } => Command::Pair,
            Statement::FunctionCall { name, args, .. } => Command::Call(name.as_bytes(), args.len()),
            Statement::FunctionCallAssign { name, bindings, args, .. } => Command::Bind(name.as_bytes(), bindings.len(), args.len()),
            Statement::StateFunctionCallAssign { bindings, args, .. } => Command::StateCall(bindings.len(), args.len()),
            Statement::StructDestructure { bindings, .. } => Command::Destructure(bindings.len()),
            Statement::Assign { .. } => Command::Assign,
            Statement::Require { .. } => Command::Require,
            Statement::RequireAgeDaa { .. } => Command::Age,
            Statement::RequireTxDaa { .. } => Command::Daa,
            Statement::RequireTxTime { .. } => Command::Time,
            Statement::Block { body, .. } => Command::Block(body),
            Statement::If { then_branch, else_branch, .. } => Command::If(then_branch, else_branch.as_deref()),
            Statement::For { body, .. } => Command::For(body),
            Statement::Return { exprs, .. } => Command::Return(exprs.len()),
            Statement::Console { args, .. } => Command::Console(args.len()),
        }
    }
}
