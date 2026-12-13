//! What each half of the effect checks decides on every case program (`tests/typed_cases`,
//! Fable's rev 2.7 set, and `tests/effect_cases`, the gaps paper A's mutation run found).
//!
//! Each case loads three times: with every check on, with the syntactic walk alone (the typed
//! checks off), and with the typed checks alone (the walk off). `tests/effect_cases/VERDICTS`
//! pins the three results, `ok` or the refusal's message, one line per case, so a change to
//! either half that changes what it accepts or which rule refuses shows up here. To accept a
//! deliberate change, run with `SPOCK_BLESS=1` and review the diff of `VERDICTS`.

use std::{fmt::Write, path::Path};

use spock_syntax::{
    Files, SourceRoot,
    ast::{ImplItem, Item},
};

use super::{SKIP_SYNTACTIC, SKIP_TYPED};
use crate::{Constants, Entry};

const DIRS: [&str; 2] = ["tests/typed_cases", "tests/effect_cases"];
const VERDICTS: &str = "tests/effect_cases/VERDICTS";

/// `ok`, or the first line of the refusal.
fn verdict(source: &str, walk: bool, typed: bool) -> String {
    SKIP_SYNTACTIC.with(|s| s.set(!walk));
    SKIP_TYPED.with(|s| s.set(!typed));
    let r = crate::load("t.spock", source, Some("m"));
    SKIP_SYNTACTIC.with(|s| s.set(false));
    SKIP_TYPED.with(|s| s.set(false));
    match r {
        Ok(_) => "ok".into(),
        Err(d) => d.message.lines().next().unwrap_or("").to_string(),
    }
}

#[test]
fn each_half_decides_each_case_as_pinned() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let mut cases = Vec::new();
    for dir in DIRS {
        for entry in std::fs::read_dir(root.join(dir)).unwrap() {
            let path = entry.unwrap().path();
            if path.extension().is_some_and(|e| e == "spock") {
                cases.push(path);
            }
        }
    }
    cases.sort_by_key(|p| p.file_name().unwrap().to_owned());
    let mut got = String::new();
    for path in &cases {
        let source = std::fs::read_to_string(path).unwrap();
        let name = path.file_stem().unwrap().to_str().unwrap();
        for (half, walk, typed) in
            [("both", true, true), ("walk", true, false), ("typed", false, true)]
        {
            writeln!(got, "{name}\t{half}\t{}", verdict(&source, walk, typed)).unwrap();
        }
    }
    let path = root.join(VERDICTS);
    if std::env::var_os("SPOCK_BLESS").is_some() {
        std::fs::write(&path, &got).unwrap();
        return;
    }
    let want = std::fs::read_to_string(&path).unwrap_or_default();
    let diff: Vec<String> = want
        .lines()
        .zip(got.lines())
        .filter(|(w, g)| w != g)
        .map(|(w, g)| format!("- {w}\n+ {g}"))
        .collect();
    assert!(
        diff.is_empty() && want.lines().count() == got.lines().count(),
        "verdicts changed (SPOCK_BLESS=1 to accept):\n{}",
        diff.join("\n")
    );
}

/// The pinned verdicts agree with the design: every case is refused with both halves on unless
/// its name starts with `ok_`, or it is one of the cases the design accepts.
#[test]
fn both_halves_together_accept_exactly_the_allowed_cases() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let pinned = std::fs::read_to_string(root.join(VERDICTS)).unwrap();
    let mut wrong = Vec::new();
    for line in pinned.lines() {
        let mut parts = line.splitn(3, '\t');
        let (name, half, v) = (parts.next().unwrap(), parts.next().unwrap(), parts.next().unwrap());
        if half != "both" {
            continue;
        }
        // `q11_any_dup`, `s_ok`: allowed forms; `r_enabled_op_inv`: an invariant no action
        // calls may read handler state.
        let ok =
            name.starts_with("ok_") || ["q11_any_dup", "s_ok", "r_enabled_op_inv"].contains(&name);
        if (v == "ok") != ok {
            wrong.push(format!("{name}: {v}"));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// Each case again, with the traits its fields hold generic (`effect Net<Ph>`, `any Net<Ph>`),
/// and with its traits and their implementations in a module the case imports (`use fx::*;`):
/// the traits lowering binds itself, which [`super::traits::lift`] does not lift. Both twins
/// load as the case does, `ok` or refused, but for the differences [`TWIN_DIFFERENCES`] lists.
/// `SPOCK_TWINS=1` prints each twin's verdict.
#[test]
fn generic_and_imported_twins_decide_as_the_case() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let mut wrong = Vec::new();
    for dir in DIRS {
        let mut paths: Vec<_> = std::fs::read_dir(root.join(dir))
            .unwrap()
            .map(|e| e.unwrap().path())
            .filter(|p| p.extension().is_some_and(|e| e == "spock"))
            .collect();
        paths.sort();
        for path in paths {
            let source = std::fs::read_to_string(&path).unwrap();
            let name = path.file_stem().unwrap().to_str().unwrap();
            let want = verdict(&source, true, true) == "ok";
            let nominal = nominal(&source);
            let twins =
                [("generic", generic_verdict(&nominal)), ("imported", imported_verdict(&nominal))];
            for (twin, got) in twins {
                if std::env::var_os("SPOCK_TWINS").is_some() {
                    eprintln!("{twin} {name}: {got}");
                }
                let differs = (got == "ok") != want;
                let known = TWIN_DIFFERENCES.contains(&(twin, name));
                if differs != known {
                    wrong.push(format!(
                        "{twin} {name}: case {}, twin {got}",
                        if want { "ok" } else { "refused" }
                    ));
                }
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// The twins that decide otherwise than their case, and why: `c_any_range`, where the source
/// walk refuses `any k: 0..3` after an operation, as a range that may be empty, and the commit
/// check on the typed program sees that this one isn't; and `ok_t_const_set_iface`, a constant
/// `Set<any Net>` no model reads, which lowering refuses for a trait it binds wherever it is
/// declared (`any Net` inside a `Set`), and the effect checks only where a model reaches it.
const TWIN_DIFFERENCES: [(&str, &str); 4] = [
    ("generic", "c_any_range"),
    ("imported", "c_any_range"),
    ("generic", "ok_t_const_set_iface"),
    ("imported", "ok_t_const_set_iface"),
];

/// The case with an `impl Net2 for Bag` for each `type Net2 = Bag;` that has none: the lift
/// reads a binding by the handler's actions, lowering by the trait it implements. The new
/// implementation is a copy of the one of `Bag`'s that has every method of `Net2`.
fn nominal(source: &str) -> String {
    let Ok(file) = spock_syntax::parse(source) else { return source.to_owned() };
    let mut out = source.to_owned();
    let traits: Vec<_> = file
        .items
        .iter()
        .filter_map(|i| match i {
            Item::Trait(t) => Some(t),
            _ => None,
        })
        .collect();
    let impls: Vec<_> = file
        .items
        .iter()
        .filter_map(|i| match i {
            Item::Impl(i) => i.trait_path.as_ref().map(|t| (t.text(), i)),
            _ => None,
        })
        .collect();
    let mut added: Vec<(String, String)> = Vec::new();
    for item in &file.items {
        let Item::Model(m) = item else { continue };
        for (tr, h) in m.entries.iter().filter_map(|e| e.handler()) {
            let (tr, h) = (tr.text.clone(), h.text.clone());
            let Some(decl) = traits.iter().find(|t| t.name.text == tr) else { continue };
            if added.contains(&(tr.clone(), h.clone()))
                || impls.iter().any(|(t, i)| *t == tr && i.ty.text == h)
            {
                continue;
            }
            let has = |i: &ImplItem| {
                decl.items.iter().all(|m| i.items.iter().any(|f| f.name.text == m.name.text))
            };
            let Some((_, i)) = impls.iter().find(|(_, i)| i.ty.text == h && has(i)) else {
                continue;
            };
            let text = &source[i.span.lo as usize..i.span.hi as usize];
            let body = &text[text.find('{').expect("an impl has a body")..];
            out.push_str(&format!("\nimpl {tr} for {h} {body}\n"));
            added.push((tr, h));
        }
    }
    out
}

/// The case's traits declared, implemented, held and pinned with a type parameter.
fn generic_verdict(source: &str) -> String {
    let file = match spock_syntax::parse(source) {
        Ok(file) => file,
        Err(d) => return d.message, // A case that doesn't parse has no twin.
    };
    // The traits some field holds: a generic trait's methods are lowered for its instances.
    let traits: Vec<&str> = file
        .items
        .iter()
        .filter_map(|i| match i {
            Item::Trait(t) if source.contains(&format!("any {}", t.name.text)) => {
                Some(t.name.text.as_str())
            }
            _ => None,
        })
        .collect();
    let mut out = String::from("type Ph = 0..1;\n");
    let mut prev = String::new();
    let mut rest = source;
    while let Some(c) = rest.chars().next() {
        if rest.starts_with("//") {
            let end = rest.find('\n').unwrap_or(rest.len());
            out.push_str(&rest[..end]);
            rest = &rest[end..];
            continue;
        }
        if !(c.is_alphabetic() || c == '_') {
            out.push(c);
            if !c.is_whitespace() {
                prev = c.to_string();
            }
            rest = &rest[c.len_utf8()..];
            continue;
        }
        let end = rest.find(|c: char| !(c.is_alphanumeric() || c == '_')).unwrap_or(rest.len());
        let word = &rest[..end];
        rest = &rest[end..];
        out.push_str(word);
        if traits.contains(&word) {
            let next = rest.trim_start();
            if matches!(prev.as_str(), "trait" | "effect" | "impl" | "any")
                && !next.starts_with('<')
            {
                out.push_str("<Ph>");
            } else if prev != ":" && rest.starts_with("::") && !rest.starts_with("::<") {
                out.push_str("::<Ph>");
            }
        }
        prev = word.to_owned();
    }
    load_twin(&[("mem/t.spock", out)])
}

/// The case's types, traits, and implementations of them in `fx.spock`, which the rest uses.
fn imported_verdict(source: &str) -> String {
    let file = match spock_syntax::parse(source) {
        Ok(file) => file,
        Err(d) => return d.message, // A case that doesn't parse has no twin.
    };
    let impls: Vec<&str> = file
        .items
        .iter()
        .filter_map(|i| match i {
            Item::Impl(i) if i.trait_path.is_some() => Some(i.ty.text.as_str()),
            _ => None,
        })
        .collect();
    // A type alias that names a struct the entry keeps (`type Box = | Full(State)`) stays too.
    let kept: Vec<&str> = file
        .items
        .iter()
        .filter_map(|i| match i {
            Item::Struct(s) if !impls.contains(&s.name.text.as_str()) => Some(s.name.text.as_str()),
            _ => None,
        })
        .collect();
    let names_kept = |text: &str| {
        text.split(|c: char| !c.is_alphanumeric() && c != '_').any(|w| kept.contains(&w))
    };
    let (mut module, mut entry) = (String::new(), String::from("use fx::*;\n"));
    for item in &file.items {
        let span = item.span();
        let text = &source[span.lo as usize..span.hi as usize];
        let moved = match item {
            Item::Type(_) => !names_kept(text),
            Item::Trait(_) => true,
            Item::Struct(s) => impls.contains(&s.name.text.as_str()),
            Item::Impl(i) => i.trait_path.is_some(),
            _ => false,
        };
        let to = if moved { &mut module } else { &mut entry };
        to.push_str(text);
        to.push('\n');
    }
    load_twin(&[("mem/t.spock", entry), ("mem/fx.spock", module)])
}

/// `ok`, or the first line of the refusal, of model `m` of the first file.
fn load_twin(files: &[(&str, String)]) -> String {
    struct Mem<'a>(&'a [(&'a str, String)]);
    impl Files for Mem<'_> {
        fn read(&self, path: &str) -> Result<String, String> {
            self.0.iter().find(|(p, _)| *p == path).map(|(_, s)| s.clone()).ok_or(path.to_owned())
        }
    }
    let root = SourceRoot::new("mem");
    let entry = Entry { path: files[0].0, source: &files[0].1, root: &root, files: &Mem(files) };
    match crate::load_entry(entry, Some("m"), Constants::Bound) {
        Ok(_) => "ok".into(),
        Err(d) => d[0].message.lines().next().unwrap_or("").to_string(),
    }
}
