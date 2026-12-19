//! Names, types and lowering (RFD0001): from a parsed `.spock` file and one of its models to
//! a [`spock_ir::Program`] the engine compiles.
//!
//! The checker computes each expression's type from its parts, and checks it against the
//! type its position declares. Nothing is inferred: there are no type variables, and an
//! empty literal (`{}`, `[]`, `None`) needs a position that says its type.
//!
//! [`trace()`] reads a trace of a system's run, typed against a program's model, for the engine
//! to check (RFD0008).

mod author;
mod effects;
mod files;
mod logs;
mod lower;
mod order;
mod pure;
pub use pure::{effects_written_trait, spell_effects};
pub mod symmetry;
mod tests_check;
mod trace;

use std::fmt;

use spock_syntax::{Diagnostic, ast};

pub use author::{Authored, View, author};
pub use files::{resolved_imports, used_files};
pub use logs::{LogFile, Sends, Unmatched, logs, strict_logs};
pub use lower::{
    lower, lower_abstract, lower_with_expect, lower_with_expect_abstract, lower_with_expect_files,
};
pub use spock_syntax::{Disk, FileIdentity, FileIdentityError, Files, SourceRoot, SourceRootError};
pub use tests_check::{
    CoverageMode, DriveStrategy, FaultProfile, ResolvedTest, TestExpect, TestMode, resolve_tests,
};
pub use trace::{
    Probe, check_no_duplicate_json_keys, strict_trace, trace, trace_json_event, trace_line,
};

#[inline(always)]
pub(crate) fn grow_stack<R>(f: impl FnOnce() -> R) -> R {
    #[cfg(not(target_arch = "wasm32"))]
    {
        stacker::maybe_grow(128 * 1024, 2 * 1024 * 1024, f)
    }
    #[cfg(target_arch = "wasm32")]
    {
        f()
    }
}

/// What outcome a suite (`spock check`, `spock prove`) expects a model to produce. Without `expect = ..;`, a model
/// expects [`Expect::Ok`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub enum Expect {
    #[default]
    Ok,
    /// A stateful check or proof found no admitted initial state.
    EmptyInit,
    Deadlock,
    /// Any false assumption, or the one named.
    Assumption(Option<String>),
    /// Any violated invariant (including range checks), or the one named.
    Invariant(Option<String>),
    /// Any violated step property, or the one named.
    StepProperty(Option<String>),
    /// Any violated temporal property, or the one named.
    Property(Option<String>),
}

impl fmt::Display for Expect {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Expect::Ok => f.write_str("ok"),
            Expect::EmptyInit => f.write_str("empty_init"),
            Expect::Deadlock => f.write_str("deadlock"),
            Expect::Assumption(None) => f.write_str("assumption"),
            Expect::Assumption(Some(n)) => write!(f, "assumption({n})"),
            Expect::Invariant(None) => f.write_str("invariant"),
            Expect::Invariant(Some(n)) => write!(f, "invariant({n})"),
            Expect::StepProperty(None) => f.write_str("step_property"),
            Expect::StepProperty(Some(n)) => write!(f, "step_property({n})"),
            Expect::Property(None) => f.write_str("property"),
            Expect::Property(Some(n)) => write!(f, "property({n})"),
        }
    }
}

/// A lowered model and what a suite expects of it.
#[derive(Clone, Debug)]
pub struct Loaded {
    pub program: spock_ir::Program,
    pub expect: Expect,
    /// What the model may get wrong without failing to load: a `symmetry` the code may
    /// break ([`symmetry`]).
    pub warnings: Vec<Warning>,
}

/// What a model may get wrong without failing to load, with what to do about it.
#[derive(Clone, Debug)]
pub struct Warning {
    /// A stable name for the kind of warning, as `symmetry-choose`.
    pub code: &'static str,
    /// The warning as it renders, with `fix` and `verify` among its notes.
    pub diagnostic: Diagnostic,
    /// The edit that removes the cause.
    pub fix: String,
    /// How to check that the edit, or leaving the code as it is, gives the right answer.
    pub verify: String,
}

/// `file` with its effect traits read as the interfaces the effect checks know (`effect Net`
/// as `interface Net`, `any Net` as `Net`, `impl Net for Bag` as `impl Bag`), or `None` when
/// it declares none. For tools that read the syntax tree in that form (the Lean mirrors).
pub fn lift_effect_traits(file: &ast::File) -> Option<ast::File> {
    // Pure traits are read away first (`pure::desugar`); an error there leaves them for the
    // checks to report.
    match pure::desugar(file) {
        Ok(Some(p)) => Some(effects::traits::lift(&p.file).unwrap_or(p.file)),
        _ => effects::traits::lift(file),
    }
}

/// The names of the file's models, in order. Unpinned plain traits expand across their
/// implementations. For effects, `type Net = any Net;` requests this expansion.
pub fn models(file: &ast::File) -> Vec<String> {
    match pure::desugar(file) {
        Ok(Some(p)) => lower::traits::expand_models(&p.file),
        _ => lower::traits::expand_models(file),
    }
}

/// As [`models`], also resolving `use`d modules under `entry.root` so traits and
/// implementations declared in imported modules expand automatically.
pub fn models_in_entry(file: &ast::File, entry: Entry<'_>) -> Vec<String> {
    match pure::desugar(file) {
        Ok(Some(p)) => {
            lower::traits::expand_models_graph(&p.file, entry.path, entry.root, entry.files)
        }
        _ => lower::traits::expand_models_graph(file, entry.path, entry.root, entry.files),
    }
}

/// Parses `source` and lowers `model` (or its only model) to a program, or gives the first
/// error, in the order the file is written.
pub fn load(
    path: &str,
    source: &str,
    model: Option<&str>,
) -> Result<spock_ir::Program, Diagnostic> {
    load_all(path, source, model).map_err(|mut errors| errors.remove(0))
}

/// Parses `source` and lowers `model` (or its only model) to a program, or gives the errors
/// lowering finds, in the order the file is written: one for each constant, function and
/// action with an error in its value or body. A parse error stops at the first. The modules
/// the file uses are read from disk, under the root [`SourceRoot::infer`] finds for `path`.
pub fn load_all(
    path: &str,
    source: &str,
    model: Option<&str>,
) -> Result<spock_ir::Program, Vec<Diagnostic>> {
    let root = SourceRoot::infer(path);
    let entry = Entry { path, source, root: &root, files: &Disk };
    load_entry(entry, model, Constants::Bound).map(|loaded| loaded.program)
}

/// As [`load_all`], reading modules through `files` under [`SourceRoot::infer`].
/// Use [`load_entry`] to supply an explicit root.
pub fn load_all_with(
    path: &str,
    source: &str,
    model: Option<&str>,
    files: &dyn Files,
) -> Result<spock_ir::Program, Vec<Diagnostic>> {
    let root = SourceRoot::infer(path);
    let entry = Entry { path, source, root: &root, files };
    load_entry(entry, model, Constants::Bound).map(|loaded| loaded.program)
}

/// A source graph's entry file, and where the modules it uses are found (RFD0020).
#[derive(Clone, Copy)]
pub struct Entry<'a> {
    /// The entry's path, as diagnostics name it, and as `files` reads it.
    pub path: &'a str,
    /// The entry's text.
    pub source: &'a str,
    /// Where every `use` of the graph, in the entry or in a module it uses, names its module
    /// from.
    pub root: &'a SourceRoot,
    /// Reads the modules: [`Disk`], or a reader that never touches the disk.
    pub files: &'a dyn Files,
}

/// What a model must give the abstract types and constants it leaves to models.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Constants {
    /// Every one has a value, for checking states.
    Bound,
    /// Any may stay abstract, for `spock prove` and `spock check --symbolic` (RFD0009).
    Abstract,
}

/// Parses `entry` and lowers `model` (or its only model), with every module it uses, to a
/// program, as [`load_all`] does; and also returns what the model's `expect` setting expects
/// of it.
pub fn load_entry(
    entry: Entry<'_>,
    model: Option<&str>,
    constants: Constants,
) -> Result<Loaded, Vec<Diagnostic>> {
    let file = spock_syntax::parse(entry.source).map_err(|d| vec![d])?;
    load_parsed(&file, entry, model, constants)
}

/// How each `use` of `entry`'s source graph resolves, sorted, as a certified run captures
/// it: the file the `use` is in, its span, the file it resolved to, and the item it names when
/// it resolved to an item rather than a module. Two reads of unchanged files give equal edges;
/// a file that starts or stops shadowing an item changes them even when no content does.
#[cfg(feature = "experimental-certified-run")]
pub fn resolution_edges(
    entry: Entry<'_>,
) -> Result<Vec<(String, u32, u32, String, Option<String>)>, Diagnostic> {
    let file = spock_syntax::parse(entry.source)?;
    files::read_graph(&file, entry.path, entry.root, entry.files).map(|graph| graph.edges())
}

/// Lowers `model` from an already-parsed `file` and its `entry` metadata, avoiding repeated
/// parsing when lowering multiple models from the same source file.
pub fn load_parsed(
    file: &spock_syntax::ast::File,
    entry: Entry<'_>,
    model: Option<&str>,
    constants: Constants,
) -> Result<Loaded, Vec<Diagnostic>> {
    let origin = lower::Origin { path: entry.path, root: entry.root, files: entry.files };
    lower::lower_graph(file, &origin, model, constants == Constants::Abstract)
}

/// F0026 contract request. IDs refer to the accompanying program, after
/// model inheritance, handler substitution and name resolution.
#[derive(Debug)]
pub struct Contract {
    pub subject: spock_ir::FnId,
    pub admission: spock_ir::FnId,
    pub promise: spock_ir::FnId,
}

/// Expansion follows the initializer's written return path to the state
/// fields. Resolve a bare `Self` to the inherent impl's owner for this
/// inventory only. Lowering still checks the original declaration.
fn contract_models(file: &ast::File, entry: Entry<'_>) -> Vec<String> {
    let mut inventory = file.clone();
    for item in &mut inventory.items {
        let ast::Item::Impl(owner) = item else { continue };
        if owner.trait_path.is_some() {
            continue;
        }
        for method in &mut owner.items {
            if let ast::TypeExprKind::Path(path, args) = &mut method.ret.kind
                && args.is_empty()
                && let [name] = path.segments.as_mut_slice()
                && name.text == "Self"
            {
                name.text.clone_from(&owner.ty.text);
            }
        }
    }
    models_in_entry(&inventory, entry)
}

/// Load one concrete model for the standalone feasibility pass. Ordinary
/// loaders reject the setting so callers cannot accidentally drop the duties.
pub fn load_contracts(
    entry: Entry<'_>,
    model: Option<&str>,
) -> Result<(Loaded, Vec<Contract>), Vec<Diagnostic>> {
    let file = spock_syntax::parse(entry.source).map_err(|d| vec![d])?;
    // parse_model_spec decomposes an already selected name. Only the suite's
    // concrete inventory can tell us whether that exact instance exists.
    let models = contract_models(&file, entry);
    let model = match (model, models.as_slice()) {
        (Some(name), _) if models.iter().any(|m| m == name) => name,
        (None, [only]) => only,
        _ => {
            let message = match model {
                Some(name) => format!("no model named {name}"),
                None => "select one concrete model with --model".to_owned(),
            };
            return Err(vec![Diagnostic::new(spock_syntax::Span { lo: 0, hi: 0 }, message)]);
        }
    };
    // Surface's effect rewrite handles plain names in the entry file.
    // Inventory labels qualify imports with :: and generic instances with <...>.
    if model.contains([':', '<']) {
        return Err(vec![Diagnostic::new(
            spock_syntax::Span { lo: 0, hi: 0 },
            "contract bindings require local, non-generic effect traits",
        )]);
    }
    let origin = lower::Origin { path: entry.path, root: entry.root, files: entry.files };
    let mut requests = Vec::new();
    let loaded = lower::lower_files(&file, &origin, Some(model), false, Some(&mut requests))?;
    Ok((loaded, requests))
}

/// As [`load_all`], and also returns what the model's `expect` setting expects of it.
pub fn load_with_expect(
    path: &str,
    source: &str,
    model: Option<&str>,
) -> Result<Loaded, Vec<Diagnostic>> {
    let file = spock_syntax::parse(source).map_err(|d| vec![d])?;
    lower_with_expect(&file, path, model)
}

/// As [`load_all`], with the model's warnings; with `allow_abstract`, as [`load_abstract`].
pub fn load_warned(
    path: &str,
    source: &str,
    model: Option<&str>,
    allow_abstract: bool,
) -> Result<(spock_ir::Program, Vec<Warning>), Vec<Diagnostic>> {
    let file = spock_syntax::parse(source).map_err(|d| vec![d])?;
    let loaded = if allow_abstract {
        lower_with_expect_abstract(&file, path, model)?
    } else {
        lower_with_expect(&file, path, model)?
    };
    Ok((loaded.program, loaded.warnings))
}

/// As [`load_all`], but leaves unbound abstract `type T;` and `const C: Ty;` declarations
/// abstract ([`spock_ir::TypeDefKind::Abstract`] and `Const.value == None`) for `spock prove`
/// and `spock check --symbolic` (RFD0009).
pub fn load_abstract(
    path: &str,
    source: &str,
    model: Option<&str>,
) -> Result<spock_ir::Program, Vec<Diagnostic>> {
    load_with_expect_abstract(path, source, model).map(|loaded| loaded.program)
}

/// As [`load_abstract`], and also returns what the model's `expect` setting expects of it.
pub fn load_with_expect_abstract(
    path: &str,
    source: &str,
    model: Option<&str>,
) -> Result<Loaded, Vec<Diagnostic>> {
    let file = spock_syntax::parse(source).map_err(|d| vec![d])?;
    lower_with_expect_abstract(&file, path, model)
}
