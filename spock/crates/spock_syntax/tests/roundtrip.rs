//! Parser round trips: every `.spock` file in the repository, and token-level mutants of them,
//! parse to the same tree (modulo spans and formatter migrations) after formatting and printing
//! with an independent AST printer (`roundtrip/unparse.rs`).
//!
//! `SPOCK_ROUNDTRIP_MUTANTS` sets the number of mutants (default 3000) and
//! `SPOCK_ROUNDTRIP_SEED` their seed; `SPOCK_ROUNDTRIP_DIRS` (`:`-separated) adds directories
//! of `.spock` files to the corpus, as generated fuzz mutants.

#[path = "roundtrip/generate.rs"]
mod generate;
// Use the same independent AST printer for all comparisons. The normal round
// trip must preserve even legacy syntax. Only the formatter migrates pipes.
#[path = "roundtrip"]
mod original {
    const FLATTEN: bool = false;
    const MIGRATE: bool = false;
    pub mod unparse;
}
#[path = "roundtrip"]
mod migrated {
    const FLATTEN: bool = true;
    const MIGRATE: bool = true;
    pub mod unparse;
}
#[path = "roundtrip"]
mod formatted {
    const FLATTEN: bool = true;
    const MIGRATE: bool = false;
    pub mod unparse;
}
use original::unparse;

use spock_syntax::{format, parse};
use std::{
    env, fs,
    path::{Path, PathBuf},
};

/// The first place two shapes differ, with some context.
fn first_difference(a: &str, b: &str) -> String {
    let i = a.bytes().zip(b.bytes()).take_while(|(x, y)| x == y).count();
    let from = i.saturating_sub(160);
    let a = &a[from..(i + 160).min(a.len())];
    let b = &b[from..(i + 160).min(b.len())];
    format!("before: ..{a}..\nafter:  ..{b}..")
}

#[derive(Default)]
struct Tally {
    files: usize,
    parsed: usize,
    printed: usize,
    formatted: usize,
    format_refused: usize,
    unprintable: Vec<String>,
    mismatches: Vec<String>,
}

impl Tally {
    /// Both round trips of one source.
    fn check(&mut self, name: &str, source: &str) {
        self.files += 1;
        let Ok(tree) = parse(source) else { return };
        self.parsed += 1;
        let before = tree.shape();
        match unparse::file(&tree) {
            Err(unparse::Unprintable(why)) => self.unprintable.push(format!("{name}: {why}")),
            Ok(printed) => match parse(&printed) {
                Err(e) => self.mismatches.push(format!(
                    "{name}: printed source doesn't parse: {} at {:?}\n{}",
                    e.message,
                    e.span,
                    excerpt(&printed, e.span.lo as usize)
                )),
                Ok(again) => {
                    let after = again.shape();
                    if after == before {
                        self.printed += 1;
                    } else {
                        self.mismatches.push(format!(
                            "{name}: printer round trip changed the tree\n{}",
                            first_difference(&before, &after)
                        ));
                    }
                }
            },
        }
        match format(source) {
            Err(_) => self.format_refused += 1,
            Ok(formatted) => match parse(&formatted) {
                Err(e) => self
                    .mismatches
                    .push(format!("{name}: formatted source doesn't parse: {}", e.message)),
                Ok(again) => {
                    let after = again.shape();
                    if before == after || formatter_matches(&tree, &again) {
                        self.formatted += 1;
                    } else {
                        self.mismatches.push(format!(
                            "{name}: formatter changed the tree\n{}",
                            first_difference(&before, &after)
                        ));
                    }
                }
            },
        }
    }

    fn report(&self, what: &str) {
        eprintln!(
            "{what}: {} files, {} parse, {} print back to the same tree, {} format back to it \
             ({} the formatter refuses), {} unprintable, {} mismatches",
            self.files,
            self.parsed,
            self.printed,
            self.formatted,
            self.format_refused,
            self.unprintable.len(),
            self.mismatches.len()
        );
        for u in self.unprintable.iter().take(10) {
            eprintln!("  unprintable: {u}");
        }
        for m in self.mismatches.iter().take(20) {
            eprintln!("--- {m}");
        }
    }
}

// Spock 0.18 migrates pipes and may flatten choices in the same file.
// Canonicalize both trees independently of fmt: a comment can keep a
// redundant choice intact. Compare the full print, including every arm.
fn formatter_matches(tree: &spock_syntax::ast::File, formatted: &spock_syntax::ast::File) -> bool {
    match (migrated::unparse::file(tree), formatted::unparse::file(formatted)) {
        (Ok(expected), Ok(actual)) => actual == expected,
        (Err(migrated::unparse::Unprintable(reason)), _)
        | (_, Err(formatted::unparse::Unprintable(reason))) => {
            eprintln!("could not print canonical tree: {reason}");
            false
        }
    }
}

#[test]
fn pipe_migration_preserves_parameters_blocks_and_context() {
    let tree = parse("fn f() -> Bool { ok && test(|x: Int| || { let y = x; y > 0 }) }").unwrap();
    let migrated = "fn f() -> Bool { ok && test(fn(x: Int) { fn() { let y = x; y > 0 } }) }";
    let matches = |s: &str| formatter_matches(&tree, &parse(s).unwrap());
    assert!(matches(migrated));
    assert!(!formatter_matches(&parse(migrated).unwrap(), &tree));
    for (from, to) in [
        ("Int", "Bool"),
        ("y > 0", "y > 1"),
        ("ok", "false"),
        ("&&", "||"),
        ("let y = x; y > 0", "x > 0"),
    ] {
        assert!(!matches(&migrated.replace(from, to)), "accepted {from} changed to {to}");
    }
}

#[test]
fn migration_can_flatten_a_choice_without_changing_its_arms() {
    let input = "action f() -> State { any x: Int { any { run(|n| n + x), stop() } } }";
    let tree = parse(input).unwrap();
    let flat = "action f() -> State { any x: Int { run(fn(n) { n + x }), stop() } }";
    let matches = |s: &str| formatter_matches(&tree, &parse(s).unwrap());
    assert!(matches(flat));
    assert!(!matches(&flat.replace("stop()", "skip()")));
    assert!(!matches(&flat.replace("n + x", "n - x")));
}

fn excerpt(s: &str, at: usize) -> String {
    let at = at.min(s.len());
    let from = s[..at].char_indices().rev().nth(120).map_or(0, |(i, _)| i);
    let to = s[at..].char_indices().nth(120).map_or(s.len(), |(i, _)| at + i);
    format!("..{}<HERE>{}..", &s[from..at], &s[at..to])
}

fn spock_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(entries) = fs::read_dir(dir) else { return };
    let mut entries: Vec<_> = entries.flatten().map(|e| e.path()).collect();
    entries.sort();
    for p in entries {
        let name = p.file_name().and_then(|n| n.to_str()).unwrap_or("");
        if p.is_dir() {
            if !matches!(name, "target" | ".git" | "node_modules" | ".lake") {
                spock_files(&p, out);
            }
        } else if name.ends_with(".spock") {
            out.push(p);
        }
    }
}

fn corpus() -> Vec<(String, String)> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let mut dirs = vec![root.clone()];
    if let Ok(extra) = env::var("SPOCK_ROUNDTRIP_DIRS") {
        dirs.extend(extra.split(':').filter(|d| !d.is_empty()).map(PathBuf::from));
    }
    let mut paths = Vec::new();
    for d in &dirs {
        spock_files(d, &mut paths);
    }
    paths
        .into_iter()
        .filter_map(|p| {
            let source = fs::read_to_string(&p).ok()?;
            let name = p.strip_prefix(&root).unwrap_or(&p).display().to_string();
            Some((name, source))
        })
        .collect()
}

/// Splitmix64: deterministic and dependency-free.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }

    fn chance(&mut self, p: f64) -> bool {
        (self.next() >> 11) as f64 / (1u64 << 53) as f64 <= p
    }
}

/// `redteam/frontend/parser_mutate.py`'s tokens, and more operators and keywords, so that
/// mutants reach every precedence level and every contextual keyword.
const TOKENS: &[&str] = &[
    "{",
    "}",
    "(",
    ")",
    "[",
    "]",
    ",",
    ";",
    "::",
    "..",
    "..=",
    "->",
    "=>",
    "==>",
    "|",
    "&",
    "+",
    "-",
    "*",
    "/",
    "%",
    "!",
    "_",
    "0",
    "9223372036854775807",
    "9223372036854775808",
    "self",
    "any",
    "exists",
    "all",
    "choose",
    "let",
    "require",
    "match",
    "if",
    "else",
    "fn",
    "action",
    "model",
    "..base;",
    "State",
    "Int",
    "Set<Int>",
    "Map<Int, Int>",
    "x",
    "None",
    "Some(",
    "true",
    "in",
    "for",
    "enabled(",
    "always(",
    "eventually(",
    "|s: State|",
    "..self",
    "^",
    "<<",
    ">>",
    "++",
    "&&",
    "||",
    "==",
    "!=",
    "<",
    "<=",
    ">",
    ">=",
    "5u8",
    "-3i8",
    "sum",
    "random",
    "within(2)",
    "|| x",
    "| |",
    ".0",
    ".len()",
    "[0]",
    "as",
    "use",
    "struct",
    "type",
    "const",
    "spec",
    "interface",
    "via",
    "x: Int",
    ",)",
    "S { x: 1 }",
    "{ let y = 1; y }",
    "-9223372036854775808",
];

/// One mutant of `source`: `parser_mutate.py`'s edits (delete, replace or insert a
/// whitespace-separated piece, sometimes duplicate a region), one to four of them.
fn mutate(source: &str, rng: &mut Rng) -> String {
    let mut pieces: Vec<String> = Vec::new();
    let mut word = String::new();
    let mut space = false;
    for c in source.chars() {
        if c.is_whitespace() != space && !word.is_empty() {
            pieces.push(std::mem::take(&mut word));
        }
        space = c.is_whitespace();
        word.push(c);
    }
    if !word.is_empty() {
        pieces.push(word);
    }
    if pieces.is_empty() {
        return String::new();
    }
    for _ in 0..1 + rng.below(4) {
        let j = rng.below(pieces.len());
        let c = rng.below(3);
        let tok = TOKENS[rng.below(TOKENS.len())].to_string();
        match c {
            0 => pieces[j].clear(),
            1 => pieces[j] = tok,
            _ => pieces.insert(j, tok + " "),
        }
        if rng.chance(0.2) && pieces.len() > 4 {
            let a = rng.below(pieces.len() - 2);
            let b = pieces.len().min(a + 1 + rng.below(30));
            let region: Vec<_> = pieces[a..b].to_vec();
            pieces.splice(a..a, region);
        }
    }
    pieces.concat()
}

fn env_number(name: &str, default: u64) -> u64 {
    env::var(name).ok().and_then(|v| v.parse().ok()).unwrap_or(default)
}

fn run_on_big_stack(f: impl FnOnce() + Send + 'static) {
    std::thread::Builder::new()
        .stack_size(256 << 20)
        .spawn(f)
        .expect("a thread")
        .join()
        .expect("the round trip panicked");
}

#[test]
fn every_corpus_file_round_trips() {
    run_on_big_stack(|| {
        let files = corpus();
        let mut tally = Tally::default();
        for (name, source) in &files {
            tally.check(name, source);
        }
        tally.report("corpus");
        assert!(tally.parsed > 100, "the corpus walk found only {} parsing files", tally.parsed);
        assert!(tally.mismatches.is_empty(), "{} mismatches", tally.mismatches.len());
    });
}

#[test]
fn mutants_of_the_corpus_round_trip() {
    run_on_big_stack(|| {
        let files: Vec<_> = corpus().into_iter().filter(|(_, s)| parse(s).is_ok()).collect();
        let count = env_number("SPOCK_ROUNDTRIP_MUTANTS", 3000);
        let seed = env_number("SPOCK_ROUNDTRIP_SEED", 1);
        let mut rng = Rng(seed);
        let mut tally = Tally::default();
        for i in 0..count {
            let (name, source) = &files[rng.below(files.len())];
            let mutant = mutate(source, &mut rng);
            tally.check(&format!("mutant {seed}/{i} of {name}"), &mutant);
        }
        tally.report("mutants");
        assert!(tally.mismatches.is_empty(), "{} mismatches", tally.mismatches.len());
    });
}

/// Random trees, printed and parsed back. A tree the printer can't write is skipped: the
/// generator makes some shapes the parser never builds.
#[test]
fn generated_trees_round_trip() {
    run_on_big_stack(|| {
        let count = env_number("SPOCK_ROUNDTRIP_TREES", 3000);
        let seed = env_number("SPOCK_ROUNDTRIP_SEED", 1);
        let mut rng = Rng(seed);
        let (mut printed, mut formatted, mut mismatches) = (0, 0, Vec::new());
        let mut unprintable = std::collections::BTreeMap::<String, usize>::new();
        for i in 0..count {
            let tree = generate::Gen { rng: &mut rng }.file();
            let source = match unparse::file(&tree) {
                Ok(source) => source,
                Err(unparse::Unprintable(why)) => {
                    *unprintable.entry(why).or_default() += 1;
                    continue;
                }
            };
            printed += 1;
            let before = tree.shape();
            match parse(&source) {
                Err(e) => mismatches.push(format!(
                    "tree {seed}/{i}: printed source doesn't parse: {}\n{}",
                    e.message,
                    excerpt(&source, e.span.lo as usize)
                )),
                Ok(again) if again.shape() != before => mismatches.push(format!(
                    "tree {seed}/{i}: parsed back to another tree\n{source}\n{}",
                    first_difference(&before, &again.shape())
                )),
                Ok(_) => {}
            }
            // The formatter lays the printed source out again; the tree stays.
            match format(&source).map(|f| parse(&f)) {
                Ok(Ok(after)) if after.shape() == before || formatter_matches(&tree, &after) => {
                    formatted += 1
                }
                Ok(Ok(after)) => mismatches.push(format!(
                    "tree {seed}/{i}: formatter changed the tree\n{source}\n{}",
                    first_difference(&before, &after.shape())
                )),
                Ok(Err(e)) => mismatches.push(format!(
                    "tree {seed}/{i}: formatted source doesn't parse: {}\n{source}",
                    e.message
                )),
                Err(e) => mismatches
                    .push(format!("tree {seed}/{i}: formatter refused: {}\n{source}", e.message)),
            }
        }
        eprintln!(
            "trees: {count} generated, {printed} printed, {formatted} formatted, {} mismatches; \
             unprintable: {unprintable:?}",
            mismatches.len()
        );
        for m in mismatches.iter().take(30) {
            eprintln!("--- {m}");
        }
        assert!(mismatches.is_empty(), "{} mismatches", mismatches.len());
    });
}
