//! The files a check reads (RFD0005, RFD0020): the entry, and every module it uses, directly or
//! through other modules, each found under the graph's one source root and read and parsed
//! once.

use std::collections::HashMap;

use spock_syntax::{Diagnostic, FileIdentity, Files, SourceRoot, ast};

/// A used file, parsed.
pub(crate) struct Source {
    /// Where the reader reads it, and spans name it: the root joined with the first module path
    /// that reached it.
    pub path: String,
    pub file: ast::File,
}

/// How a `use` item resolved against the source root.
#[derive(Clone, Debug)]
pub(crate) enum ResolvedUse {
    /// Whole-module target (`use base::net;`, `use base::net::*;`, `use base::net::{..};`, or with givens).
    Module { source: usize, module_name: String },
    /// Single-item import (`use base::net::Rpc;` resolved to `base/net.spock` + item `Rpc`).
    Item { source: usize, module_name: String, item: String },
}

impl ResolvedUse {
    pub fn source(&self) -> usize {
        match self {
            ResolvedUse::Module { source, .. } | ResolvedUse::Item { source, .. } => *source,
        }
    }

    pub fn module_name(&self) -> &str {
        match self {
            ResolvedUse::Module { module_name, .. } | ResolvedUse::Item { module_name, .. } => {
                module_name
            }
        }
    }
}

/// Every module of a source graph, read once each, and how each `use` resolved.
pub(crate) struct Graph<'a> {
    sources: Vec<Source>,
    /// `(containing_file_path, use_item.span)` -> resolved target.
    by_use: HashMap<(String, spock_syntax::Span), ResolvedUse>,
    _root: std::marker::PhantomData<&'a SourceRoot>,
}

impl Graph<'_> {
    /// How `u` in `parent_path` resolved.
    pub fn resolve(&self, parent_path: &str, u: &ast::UseItem) -> Option<(&Source, &ResolvedUse)> {
        let resolved = self.by_use.get(&(parent_path.to_owned(), u.span))?;
        Some((self.sources.get(resolved.source())?, resolved))
    }
}

/// The `use` items of a file, in order.
pub(crate) fn uses(file: &ast::File) -> impl Iterator<Item = &ast::UseItem> {
    file.items.iter().filter_map(|item| match item {
        ast::Item::Use(u) => Some(u),
        _ => None,
    })
}

/// Reads and parses every module `file`, at `path`, uses, directly or through the modules it
/// uses, each from under `root`. A module that uses itself, directly or through others, is an
/// error, as is one that names a file that can't be read or that a link puts outside the root.
pub(crate) fn read_graph<'a>(
    file: &ast::File,
    path: &str,
    root: &'a SourceRoot,
    files: &dyn Files,
) -> Result<Graph<'a>, Diagnostic> {
    let mut reader = Reader {
        root,
        files,
        root_identity: None,
        chain: vec![Link {
            module: root.module_of(path).unwrap_or_else(|| path.to_owned()),
            // An entry that isn't a file the reader has, as a buffer the wasm build checks,
            // can't be used, so it can't be in a cycle.
            identity: files.identity(path).ok(),
        }],
        read: HashMap::new(),
        graph: Graph {
            sources: Vec::new(),
            by_use: HashMap::new(),
            _root: std::marker::PhantomData,
        },
    };
    reader.read_uses(file, path)?;
    #[cfg(feature = "experimental-certified-run")]
    if std::env::var_os("VRAI_CAPTURE").is_some() {
        eprintln!("#273 edges {}", serde_json::json!(reader.graph.edges()));
    }
    Ok(reader.graph)
}

impl Graph<'_> {
    /// How each `use` resolved, sorted: the file it is in, its span, the file it resolved to,
    /// and the item it names when it resolved to an item of that file rather than a module.
    #[cfg(feature = "experimental-certified-run")]
    pub(crate) fn edges(&self) -> Vec<(String, u32, u32, String, Option<String>)> {
        let mut edges: Vec<_> = self
            .by_use
            .iter()
            .filter_map(|((parent, span), target)| {
                let item = match target {
                    ResolvedUse::Item { item, .. } => Some(item.clone()),
                    ResolvedUse::Module { .. } => None,
                };
                let source = self.sources.get(target.source())?;
                Some((parent.clone(), span.lo, span.hi, source.path.clone(), item))
            })
            .collect();
        edges.sort();
        edges
    }
}

/// A module being read, with the modules that led to it.
struct Link {
    /// The module path, as diagnostics name it in a cycle.
    module: String,
    identity: Option<FileIdentity>,
}

struct Reader<'r, 'a> {
    root: &'a SourceRoot,
    files: &'r dyn Files,
    /// The root's own identity, read at the first `use`.
    root_identity: Option<FileIdentity>,
    /// The entry, and the modules being read, outermost first.
    chain: Vec<Link>,
    /// The sources read, by identity.
    read: HashMap<FileIdentity, usize>,
    graph: Graph<'a>,
}

impl Reader<'_, '_> {
    fn read_uses(&mut self, file: &ast::File, path: &str) -> Result<(), Diagnostic> {
        for u in uses(file) {
            self.read_use(path, u).map_err(|d| d.in_file(path))?;
        }
        Ok(())
    }

    /// Reads the module `u` names (or its parent module for `use base::net::Item;`), and what it
    /// uses, unless the graph has it already.
    fn read_use(&mut self, parent_file_path: &str, u: &ast::UseItem) -> Result<(), Diagnostic> {
        let can_be_item = u.imports == ast::UseImports::Path && u.givens.is_empty();
        if can_be_item && let Some(parent_mod) = u.module.parent() {
            let full_path = self.root.module_file(&u.module);
            match self.try_load_module(&u.module, u.module.span)? {
                Some(source) => {
                    self.graph.by_use.insert(
                        (parent_file_path.to_owned(), u.span),
                        ResolvedUse::Module { source, module_name: u.module.text() },
                    );
                    return Ok(());
                }
                None => {
                    if let Some(source) = self.try_load_module(&parent_mod, u.module.span)? {
                        self.graph.by_use.insert(
                            (parent_file_path.to_owned(), u.span),
                            ResolvedUse::Item {
                                source,
                                module_name: parent_mod.text(),
                                item: u.module.file.text.clone(),
                            },
                        );
                        return Ok(());
                    }
                    let _ = full_path;
                }
            }
        }
        let source = self.load_module(&u.module, u.module.span)?;
        self.graph.by_use.insert(
            (parent_file_path.to_owned(), u.span),
            ResolvedUse::Module { source, module_name: u.module.text() },
        );
        Ok(())
    }

    /// Tries to load `mod_path`, returning `Ok(None)` if the file does not exist / cannot be read,
    /// while still propagating real errors (cycles, link escapes, parse errors).
    fn try_load_module(
        &mut self,
        mod_path: &ast::ModulePath,
        span: spock_syntax::Span,
    ) -> Result<Option<usize>, Diagnostic> {
        let module = mod_path.text();
        let path = self.root.module_file(mod_path);
        let at_use = |message: String| Diagnostic::new(span, message);
        let Ok(identity) = self.files.identity(&path) else {
            return Ok(None);
        };
        if let Some(&index) = self.read.get(&identity) {
            self.check_within_root(&identity, &module, &path).map_err(at_use)?;
            if let Some(cycle) = self.cycle_to(&identity, &module) {
                return Err(at_use(format!("`use {module}` closes a cycle: {cycle}")));
            }
            return Ok(Some(index));
        }
        let Ok(text) = self.files.read(&path) else {
            return Ok(None);
        };
        self.check_within_root(&identity, &module, &path).map_err(at_use)?;
        if let Some(cycle) = self.cycle_to(&identity, &module) {
            return Err(at_use(format!("`use {module}` closes a cycle: {cycle}")));
        }
        self.parse_and_register(module, path, identity, text).map(Some)
    }

    fn load_module(
        &mut self,
        mod_path: &ast::ModulePath,
        span: spock_syntax::Span,
    ) -> Result<usize, Diagnostic> {
        let module = mod_path.text();
        let path = self.root.module_file(mod_path);
        let at_use = |message: String| Diagnostic::new(span, message);
        let identity = self.files.identity(&path).map_err(|e| {
            at_use(format!("`use {module}` names {path}, which can't be read: {e}"))
        })?;
        self.check_within_root(&identity, &module, &path).map_err(at_use)?;
        if let Some(cycle) = self.cycle_to(&identity, &module) {
            return Err(at_use(format!("`use {module}` closes a cycle: {cycle}")));
        }
        if let Some(&index) = self.read.get(&identity) {
            return Ok(index);
        }
        let text = self.files.read(&path).map_err(|e| {
            at_use(format!("`use {module}` names {path}, which can't be read: {e}"))
        })?;
        self.parse_and_register(module, path, identity, text)
    }

    fn parse_and_register(
        &mut self,
        module: String,
        path: String,
        identity: FileIdentity,
        text: String,
    ) -> Result<usize, Diagnostic> {
        #[cfg(feature = "experimental-certified-run")]
        if std::env::var_os("VRAI_CAPTURE").is_some() {
            eprintln!("#273 imported {}", serde_json::json!([path, text]));
        }
        let parsed = spock_syntax::parse(&text).map_err(|d| d.in_file(&path))?;
        self.chain.push(Link { module, identity: Some(identity.clone()) });
        let read = crate::grow_stack(|| self.read_uses(&parsed, &path));
        self.chain.pop();
        read?;
        let index = self.graph.sources.len();
        self.graph.sources.push(Source { path, file: parsed });
        self.read.insert(identity, index);
        Ok(index)
    }

    /// A module path can't leave the root lexically, but a link under the root can point
    /// outside it, to a file another invocation, or the wasm build, wouldn't see.
    fn check_within_root(
        &mut self,
        identity: &FileIdentity,
        module: &str,
        path: &str,
    ) -> Result<(), String> {
        let root_identity = match &self.root_identity {
            Some(known) => known,
            None => {
                let dir = self.root.dir_path();
                let read = self
                    .files
                    .identity(&dir)
                    .map_err(|e| format!("the root {dir} of `use {module}` can't be read: {e}"))?;
                self.root_identity.insert(read)
            }
        };
        if identity.is_within(root_identity) {
            Ok(())
        } else {
            Err(format!(
                "`use {module}` names {path}, which links outside the root {}",
                self.root.dir_path()
            ))
        }
    }

    /// `b -> lib/a -> b` when the module `module` at `identity` is being read already.
    fn cycle_to(&self, identity: &FileIdentity, module: &str) -> Option<String> {
        let at = self.chain.iter().position(|link| link.identity.as_ref() == Some(identity))?;
        let names: Vec<&str> = self.chain[at..].iter().map(|link| link.module.as_str()).collect();
        Some(format!("{} -> {module}", names.join(" -> ")))
    }
}

/// Every module `file`, at `path`, uses, directly or through other modules, with the path it
/// is read from, in the order they are first reached: the files a check reads besides the
/// entry. For tools that read the syntax trees themselves, such as the Lean surface semantics
/// (F0019).
pub fn used_files(
    file: &ast::File,
    path: &str,
    root: &SourceRoot,
    files: &dyn Files,
) -> Result<Vec<(String, ast::File)>, Diagnostic> {
    let graph = read_graph(file, path, root, files)?;
    Ok(graph.sources.into_iter().map(|s| (s.path, s.file)).collect())
}

/// Resolve each `use` with the same reader and item fallback as lowering. A recording
/// [Files] can keep the bytes read here alongside these (importer, byte offset, target)
/// edges, including repeated uses of a module that was read only once.
pub fn resolved_imports(
    file: &ast::File,
    path: &str,
    root: &SourceRoot,
    files: &dyn Files,
) -> Result<Vec<(String, u32, String)>, Diagnostic> {
    let graph = read_graph(file, path, root, files)?;
    let mut edges = Vec::new();
    for ((parent, span), target) in graph.by_use {
        edges.push((parent, span.lo, graph.sources[target.source()].path.clone()));
    }
    edges.sort();
    Ok(edges)
}
