//! Discovers and retains the source graph before parsing declarations.

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

use crate::compiler::syntax::Program;
use crate::compiler::syntax::lexer::{Token, lex_argent_source};
use crate::compiler::syntax::node::SourceNodeIndex;
pub(crate) use crate::compiler::syntax::node::{ModuleId, SymbolKind};
use crate::compiler::syntax::parser::{DiscoveredImport, discover_imports, parse_module};
use crate::compiler::syntax::source::{SourceFile, SourceId};
use crate::error::{ArgentError, Result};

use self::stdlib::{is_standard_module, standard_source};
use super::resolve::ResolvedImport;
pub(crate) use super::resolve::{ResolvedDeclaration, ResolvedModules};

pub(crate) mod stdlib;

#[cfg(test)]
mod test_support;
#[cfg(test)]
mod tests;
#[cfg(test)]
pub(crate) use test_support::{load_app_graph, load_inline_program, load_program};

pub(crate) fn plan_app_graph<'src>(program: ResolvedModules<'src>, app: &str) -> Result<super::app_graph::AppGraphPlan<'src>> {
    super::app_graph::AppGraphPlan::new(program, app)
}

#[derive(Debug, Default)]
pub(crate) struct SourceSet {
    pub(crate) files: Vec<SourceFile>,
    tokens: Vec<Vec<Token>>,
    imports: Vec<Vec<DiscoveredImport>>,
    edges: Vec<Vec<ResolvedImport>>,
    source_ids: BTreeMap<SourceIdentity, SourceId>,
    root: Option<SourceId>,
}

#[derive(Debug, Eq, Ord, PartialEq, PartialOrd)]
enum SourceIdentity {
    File(PathBuf),
    Standard(String),
    Inline,
}

impl SourceSet {
    pub(crate) fn discover_file(path: &Path) -> Result<Self> {
        let mut sources = Self::default();
        sources.root = Some(sources.load_file(path)?);
        Ok(sources)
    }

    pub(crate) fn discover_inline(path: PathBuf, text: String) -> Result<Self> {
        let mut sources = Self::default();
        let root = sources.insert_source(SourceIdentity::Inline, path, text)?;
        sources.root = Some(root);
        let imports = sources.imports[root.0].clone();
        for discovered in imports {
            let import = discovered.import;
            if !is_standard_module(&import.path) {
                return Err(ArgentError::at(
                    &sources.files[root.0].display_path,
                    format!("inline source cannot import filesystem module `{}`", import.path),
                ));
            }
            let target = sources.load_standard(&import.path)?;
            sources.edges[root.0].push(ResolvedImport { target: ModuleId::new(target.0), alias: import.alias });
        }
        Ok(sources)
    }

    fn load_file(&mut self, path: &Path) -> Result<SourceId> {
        let canonical = fs::canonicalize(path).map_err(|err| ArgentError::at(path, err.to_string()))?;
        let identity = SourceIdentity::File(canonical.clone());
        if let Some(id) = self.source_ids.get(&identity).copied() {
            return Ok(id);
        }
        let text = fs::read_to_string(&canonical).map_err(|err| ArgentError::at(&canonical, err.to_string()))?;
        let display_path =
            strip_windows_verbatim_prefix(&std::path::absolute(path).map_err(|err| ArgentError::at(path, err.to_string()))?);
        let base = canonical.parent().ok_or_else(|| ArgentError::at(&display_path, "module path has no parent"))?.to_path_buf();
        let id = self.insert_source(identity, display_path, text)?;
        let imports = self.imports[id.0].clone();
        for discovered in imports {
            let import = discovered.import;
            let target = if is_standard_module(&import.path) {
                self.load_standard(&import.path)?
            } else {
                self.load_file(&base.join(&import.path))?
            };
            self.edges[id.0].push(ResolvedImport { target: ModuleId::new(target.0), alias: import.alias });
        }
        Ok(id)
    }

    fn load_standard(&mut self, path: &str) -> Result<SourceId> {
        let identity = SourceIdentity::Standard(path.to_string());
        if let Some(id) = self.source_ids.get(&identity).copied() {
            return Ok(id);
        }
        let text = standard_source(path)?.to_string();
        let id = self.insert_source(identity, PathBuf::from(path), text)?;
        let imports = self.imports[id.0].clone();
        for discovered in imports {
            let import = discovered.import;
            if !is_standard_module(&import.path) {
                return Err(ArgentError::new(format!("Argent standard module `{}` cannot import a filesystem module", import.path)));
            }
            let target = self.load_standard(&import.path)?;
            self.edges[id.0].push(ResolvedImport { target: ModuleId::new(target.0), alias: import.alias });
        }
        Ok(id)
    }

    fn insert_source(&mut self, identity: SourceIdentity, display_path: PathBuf, text: String) -> Result<SourceId> {
        let id = SourceId(self.files.len());
        let file = SourceFile { id, display_path, text };
        let tokens = lex_argent_source(&file.text).map_err(|err| err.with_path(file.display_path.clone()))?;
        let imports = discover_imports(&file, &tokens)?;
        self.source_ids.insert(identity, id);
        self.files.push(file);
        self.tokens.push(tokens);
        self.imports.push(imports);
        self.edges.push(Vec::new());
        Ok(id)
    }

    pub(crate) fn parse_modules(&self) -> Result<Program<'_>> {
        let mut modules = Vec::with_capacity(self.files.len());
        let mut nodes = SourceNodeIndex::default();
        for file in &self.files {
            let (module, module_nodes) = parse_module(file, &self.tokens[file.id.0], &self.imports[file.id.0])?;
            modules.push(module);
            nodes.push_module(ModuleId::new(file.id.0), module_nodes);
        }
        Ok(Program { modules, nodes })
    }

    pub(crate) fn with_resolved<R>(&self, use_program: impl for<'src> FnOnce(ResolvedModules<'src>) -> Result<R>) -> Result<R> {
        let program = self.parse_modules()?;
        let root = ModuleId::new(self.root.expect("source discovery sets a root").0);
        let resolved = ResolvedModules::from_program(&program, root, self.edges.clone())?;
        use_program(resolved)
    }
}

fn strip_windows_verbatim_prefix(path: &Path) -> PathBuf {
    #[cfg(windows)]
    {
        if let Some(raw) = path.to_str() {
            if let Some(unc) = raw.strip_prefix(r"\\?\UNC\") {
                return PathBuf::from(format!(r"\\{unc}"));
            }
            if let Some(stripped) = raw.strip_prefix(r"\\?\") {
                let bytes = stripped.as_bytes();
                if bytes.len() >= 3 && bytes[0].is_ascii_alphabetic() && bytes[1] == b':' && matches!(bytes[2], b'\\' | b'/') {
                    return PathBuf::from(stripped);
                }
            }
        }
    }
    path.to_path_buf()
}

#[cfg(all(test, windows))]
mod windows_path_tests {
    use super::*;

    #[test]
    fn strip_windows_verbatim_prefix_preserves_volume_guid_paths() {
        assert_eq!(strip_windows_verbatim_prefix(Path::new(r"\\?\C:\repo\child.ag")), PathBuf::from(r"C:\repo\child.ag"));
        assert_eq!(
            strip_windows_verbatim_prefix(Path::new(r"\\?\UNC\server\share\child.ag")),
            PathBuf::from(r"\\server\share\child.ag")
        );
        assert_eq!(
            strip_windows_verbatim_prefix(Path::new(r"\\?\Volume{01234567-89ab-cdef-0123-456789abcdef}\project\root.ag")),
            PathBuf::from(r"\\?\Volume{01234567-89ab-cdef-0123-456789abcdef}\project\root.ag")
        );
        // Calling `absolute` before stripping preserves trailing-dot verbatim filenames.
        assert_ne!(
            strip_windows_verbatim_prefix(&std::path::absolute(Path::new(r"\\?\C:\repo\child.ag")).unwrap()),
            strip_windows_verbatim_prefix(&std::path::absolute(Path::new(r"\\?\C:\repo\child.ag.")).unwrap())
        );
    }
}
