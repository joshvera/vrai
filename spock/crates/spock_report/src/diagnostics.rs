//! Failure-only views of recorded reports. No predicate evaluation or disk source reads.
use std::{collections::BTreeMap, fmt, sync::Arc};

use serde::Serialize;
use serde_json::{Value as Json, json};
use spock_engine::{Outcome, State};
use spock_ir::{Program, TypeDefKind, Value};
use spock_smt::{Failure, ObligationKind, ProveOutcome};
use spock_syntax::{
    FileIdentity, SourceRoot,
    lexer::{Keyword, Tok, lex},
    line_col,
};

use crate::Sources;

pub enum Finding<'a> {
    Invariant(&'a str, &'a [State]),
    Bound(usize, &'a Failure),
}

impl<'a> Finding<'a> {
    pub fn check(program: &Program, outcome: &'a Outcome) -> Option<Self> {
        // pure::law_items synthesizes the state, init and next at the same law
        // span. These checks enumerate law inputs, not source invariants. Names
        // like Laws or mc_laws alone are also valid user declarations.
        let state = program.types.get(program.state.index())?;
        let init = program.actions.get(program.model.init.index())?;
        let next = program.actions.get(program.model.next.index())?;
        if state.span == init.span && state.span == next.span {
            return None;
        }
        match outcome {
            Outcome::InvariantViolated { name, trace } => Some(Self::Invariant(name, trace)),
            _ => None,
        }
    }

    pub fn proof(outcome: &'a ProveOutcome) -> impl Iterator<Item = Self> {
        let failures = match outcome {
            ProveOutcome::Failed { failures } => failures.as_slice(),
            _ => &[],
        };
        failures.iter().enumerate().filter_map(|(i, f)| {
            (f.kind == ObligationKind::WellDefined && f.target == "integer overflow")
                .then_some(Self::Bound(i, f))
        })
    }

    /// The report digest, when available, covers the emitted v1 JSON record without its newline.
    pub fn diagnostic(
        self,
        src: &Sources<'_>,
        root: Option<&SourceRoot>,
        entry_hash: Option<&str>,
        report_hash: Option<&str>,
    ) -> Diagnostic {
        let mut d = self.render(src, root, &BTreeMap::new(), report_hash);
        if let (Some(entry), Some(hash)) =
            (d.source["entry"].as_str().map(str::to_owned), entry_hash)
        {
            d.source["files"][entry] = json!(hash);
        } else {
            d.note("Entry identity or digest unavailable.");
        }
        d.note("No capture manifest, source revision or graph digest is available.");
        d
    }

    /// Resolve declaration spans against the exact texts passed to lowering.
    /// Keys in `sources` are loader paths. Published file hashes are root-relative.
    pub fn diagnostic_with_sources(
        self,
        src: &Sources<'_>,
        root: &SourceRoot,
        sources: &BTreeMap<String, Arc<str>>,
        hashes: &BTreeMap<String, String>,
        graph: &str,
        report_hash: &str,
    ) -> Diagnostic {
        let mut d = self.render(src, Some(root), sources, Some(report_hash));
        d.source["files"] = json!(hashes);
        d.source["graph"] = json!(graph);
        d
    }

    fn render(
        self,
        src: &Sources<'_>,
        root: Option<&SourceRoot>,
        sources: &BTreeMap<String, Arc<str>>,
        report_hash: Option<&str>,
    ) -> Diagnostic {
        let p = src.program;
        let text = |path: &str| {
            if path == src.spec { Some(src.source) } else { sources.get(path).map(AsRef::as_ref) }
        };
        // Use the loader's lexical normalization on both sides. Module names
        // cannot round-trip literal filesystem components such as `a::b.spock`.
        let cwd = std::env::current_dir().ok();
        let relative = |path: &str| {
            let cwd = cwd.as_ref()?;
            let root = SourceRoot::new(cwd.join(root?.dir()));
            let file = FileIdentity::lexical(cwd.join(path).to_str()?);
            let under = file.path().strip_prefix(root.dir()).ok()?;
            let name = under.to_str()?;
            (!name.is_empty()).then(|| name.replace(std::path::MAIN_SEPARATOR, "/"))
        };
        let entry = relative(src.spec);
        let mut d = Diagnostic {
            version: 1,
            severity: "error",
            code: "",
            message: String::new(),
            source: json!({"entry":entry,"files":{},"revision":null,"graph":null}),
            model: json!({"name":p.model.name,"bindings":bindings(p)}),
            claim: Json::Null,
            span: None,
            values: vec![],
            notes: vec![],
            evidence: vec![],
            detail: Json::Null,
        };
        let pointer = match self {
            Self::Invariant(name, trace) => {
                d.code = "check.invariant_false";
                d.message = format!("invariant {name} failed");
                d.note("State fields are from the reported trace. Predicate operands and independent validation are unavailable.");
                let mut matches = p
                    .model
                    .invariants
                    .iter()
                    .filter_map(|id| p.fns.get(id.index()))
                    .filter(|f| f.name == name);
                if let Some(f) = matches.next()
                    && matches.next().is_none()
                    && let Some(path) = p.files.get(f.span.file as usize)
                    && let Some(module) = relative(path)
                    && let Some((owner, member)) = name.rsplit_once("::")
                    && !name.contains('<')
                {
                    let owner = owner.rsplit("::").next();
                    d.claim = json!({"kind":"invariant","module":module,"owner":owner,"args":[],"member":member});
                    d.span = text(path).and_then(|source| {
                        declaration(source, &module, f.span, Keyword::Fn, member)
                    });
                }
                if d.span.is_none() {
                    d.note("No unique declaration with verified source bytes is available.");
                }
                if let Some(last) = trace.last() {
                    let index = trace.len() - 1;
                    d.message.push_str(&format!(" at state {index}"));
                    d.detail = json!({"state":index});
                    d.fields(p, "self", &last.fields);
                    format!("/trace/{index}")
                } else {
                    d.note("No final state was recorded.");
                    "/outcome".to_owned()
                }
            }
            Self::Bound(index, f) => {
                let target = f.action.and_then(|id| p.actions.get(id.index()));
                let action = target.map(|a| a.name.as_str());
                if let Some(a) = target
                    && let Some(path) = p.files.get(a.span.file as usize)
                    && let Some(module) = relative(path)
                    && let Some((owner, member)) = a.name.rsplit_once("::")
                    && !a.name.contains('<')
                {
                    let owner = owner.rsplit("::").next();
                    d.claim = json!({"kind":"action","module":module,"owner":owner,"args":[],"member":member});
                    d.span = text(path).and_then(|source| {
                        declaration(source, &module, a.span, Keyword::Action, member)
                    });
                }
                d.code = "prove.overflow_bound";
                d.message = action.map_or_else(
                    || "Int overflow bound failed".to_owned(),
                    |name| format!("{name} may overflow Int"),
                );
                d.detail = json!({"action":action});
                d.note("No operation location or predicate was recorded. This proof obligation does not establish a reachable overflow.");
                if let Some(pre) = &f.cti.pre {
                    d.note("Pre-state fields come from the solver.");
                    d.fields(p, "pre", &pre.fields);
                } else {
                    d.note("No concrete pre-state was recorded.");
                }
                format!("/failures/{index}")
            }
        };
        // v1 consumers interpret the top-level span as offsets into the entry.
        // Keep the actual imported declaration with the module it belongs to.
        if let Some(span) = &d.span
            && Some(&span.file) != entry.as_ref()
        {
            d.claim["declaration"] = json!(span);
            d.span = None;
        }
        d.evidence.push(json!({"role":"report","sha256":report_hash,"pointer":pointer}));
        if report_hash.is_none() {
            d.note("No report digest available.");
        }
        if d.model["bindings"].is_null() {
            d.note("Complete model bindings unavailable.");
        }
        d
    }
}

fn bindings(p: &Program) -> Option<serde_json::Map<String, Json>> {
    if !p.consts.is_empty() || !p.traits.is_empty() {
        return None;
    }
    let mut bindings = serde_json::Map::new();
    for def in &p.types {
        match &def.kind {
            TypeDefKind::Atoms(names) => {
                bindings.insert(def.name.clone(), json!(names));
            }
            TypeDefKind::Abstract => return None,
            _ => {}
        }
    }
    Some(bindings)
}

#[derive(Serialize)]
struct Location {
    file: String,
    lo: u32,
    hi: u32,
    precision: &'static str,
    line: usize,
    column: usize,
    selected: String,
}

fn declaration(
    source: &str,
    file: &str,
    span: spock_ir::Span,
    keyword: Keyword,
    member: &str,
) -> Option<Location> {
    let decl = source.get(span.lo as usize..span.hi as usize)?;
    let tokens = lex(decl).ok()?;
    let mut tokens = tokens.iter();
    tokens.find(|t| t.tok == Tok::Keyword(keyword))?;
    let name = tokens.next()?;
    let Tok::Ident(selected) = &name.tok else { return None };
    if selected != member {
        return None;
    }
    let (lo, hi) = (span.lo + name.span.lo, span.lo + name.span.hi);
    let (line, column) = line_col(source, lo);
    Some(Location {
        file: file.to_owned(),
        lo,
        hi,
        precision: "declaration",
        line,
        column,
        selected: selected.clone(),
    })
}

#[derive(Serialize)]
pub struct Diagnostic {
    version: u8,
    code: &'static str,
    severity: &'static str,
    message: String,
    source: Json,
    model: Json,
    claim: Json,
    span: Option<Location>,
    values: Vec<Observation>,
    notes: Vec<Note>,
    evidence: Vec<Json>,
    detail: Json,
}

#[derive(Serialize)]
struct Note {
    text: String,
    span: Option<Location>,
}

#[derive(Serialize)]
struct Observation {
    expr: String,
    r#type: String,
    data: Json,
}

// Limit the entire field, including nested maps. Never present a prefix as complete.
fn data(p: &Program, value: &Value, remaining: &mut usize) -> Option<Json> {
    *remaining = remaining.checked_sub(1)?;
    Some(match value {
        Value::Int(n) => json!(n.to_string()),
        Value::Bool(b) => json!(b),
        Value::Atom(id, index) => {
            let TypeDefKind::Atoms(names) = &p.def(*id).kind else { return None };
            json!(names.get(*index as usize)?)
        }
        Value::Ctor(id, index, args) => {
            let TypeDefKind::Variant(ctors) = &p.def(*id).kind else { return None };
            let tag = &ctors.get(*index as usize)?.name;
            let args = args.iter().map(|v| data(p, v, remaining)).collect::<Option<Vec<_>>>()?;
            json!({"tag":tag,"args":args})
        }
        Value::Map(entries) => {
            let mut pairs = vec![];
            for (key, value) in entries {
                pairs.push(json!([data(p, key, remaining)?, data(p, value, remaining)?]));
            }
            Json::Array(pairs)
        }
        _ => return None,
    })
}

impl Diagnostic {
    fn note(&mut self, text: &str) {
        self.notes.push(Note { text: text.to_owned(), span: None });
    }

    fn fields(&mut self, p: &Program, prefix: &str, fields: &[Value]) {
        if p.state_fields().len() != fields.len() {
            self.note("State field layout unavailable.");
            return;
        }
        for (field, value) in p.state_fields().iter().zip(fields) {
            let expr = format!("{prefix}.{}", field.name);
            if let Some(data) = data(p, value, &mut 128) {
                self.values.push(Observation { expr, r#type: p.show(field.ty), data });
            } else {
                self.note(&format!("{expr} unavailable in this view. See the full report."));
            }
        }
    }
}

impl fmt::Display for Diagnostic {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        writeln!(
            f,
            "{} [{}] {} · {} · {}",
            self.severity,
            self.code,
            self.source["entry"].as_str().unwrap_or("?"),
            self.model["name"].as_str().unwrap_or("?"),
            self.message
        )?;
        let bindings = &self.model["bindings"];
        if bindings.as_object().is_some_and(|b| !b.is_empty()) {
            writeln!(f, "Bindings {bindings}")?;
        }
        if let Some(span) = &self.span {
            writeln!(
                f,
                "{}:{}:{}  {} ({})",
                span.file, span.line, span.column, span.selected, span.precision
            )?;
        } else if let Some(module) = self.claim["module"].as_str() {
            let location = &self.claim["declaration"];
            if let (Some(line), Some(column)) =
                (location["line"].as_u64(), location["column"].as_u64())
            {
                writeln!(f, "Defined in {module}:{line}:{column}")?;
            } else {
                writeln!(f, "Defined in {module}")?;
            }
        }
        for value in &self.values {
            write!(f, "{} = ", value.expr)?;
            match &value.data {
                Json::String(s) => write!(f, "{s}")?,
                data => write!(f, "{data}")?,
            }
            writeln!(f, " ({})", value.r#type)?;
        }
        for note in &self.notes {
            writeln!(f, "{}", note.text)?;
        }
        for item in &self.evidence {
            writeln!(f, "Evidence from report {}", item["pointer"].as_str().unwrap_or_default())?;
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn no_disk_fallback_or_invented_input() {
        let spec = "absent.spock";
        let source = include_str!("../../../specs/lost_update.spock");
        let mut p = spock_types::load(spec, source, Some("two_procs")).unwrap();
        let root = SourceRoot::infer(spec);
        p.files[0] = "gone.spock".into();
        let src = Sources { spec, source, program: &p, files: &crate::Disk, color: false };
        let check = Finding::Invariant("State::no_lost_update", &[]).diagnostic(
            &src,
            Some(&root),
            None,
            None,
        );
        assert!(check.span.is_none() && check.values.is_empty());
        assert!(check.to_string().contains("gone.spock"));
        let failure = |target: &str| Failure {
            kind: ObligationKind::WellDefined,
            target: target.into(),
            label: "integer overflow".into(),
            action: None,
            cti: spock_smt::Cti { pre: None, post: None },
            smt: None,
        };
        let outcome = ProveOutcome::Failed {
            failures: vec![failure("division by zero"), failure("integer overflow")],
        };
        let d = Finding::proof(&outcome).next().unwrap().diagnostic(&src, Some(&root), None, None);
        let text = d.to_string();
        assert!(text.contains("/failures/1") && text.contains("No concrete pre-state"));
        assert!(d.span.is_none() && d.values.is_empty() && d.claim.is_null());
    }
}
