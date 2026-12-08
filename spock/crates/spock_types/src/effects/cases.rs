//! What each half of the effect checks decides on every case program (`tests/typed_cases`,
//! Fable's rev 2.7 set, and `tests/effect_cases`, the gaps paper A's mutation run found).
//!
//! Each case loads three times: with every check on, with the syntactic walk alone (the typed
//! checks off), and with the typed checks alone (the walk off). `tests/effect_cases/VERDICTS`
//! pins the three results, `ok` or the refusal's message, one line per case, so a change to
//! either half that changes what it accepts or which rule refuses shows up here. To accept a
//! deliberate change, run with `SPOCK_BLESS=1` and review the diff of `VERDICTS`.

use std::{fmt::Write, path::Path};

use super::{SKIP_SYNTACTIC, SKIP_TYPED};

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
        // Forms the design allows that the walk refuses, stricter than the typed check (found
        // by pinning both halves, Dec 2026; open): an alias of a bound state, `let s3 = s2`,
        // and a carrier that is also the handler of another interface (its `new` reads as a
        // second constructor).
        let walk_refuses = ["ok_alias_bind", "s_ok"].contains(&name);
        if (v == "ok") != (ok && !walk_refuses) {
            wrong.push(format!("{name}: {v}"));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}
