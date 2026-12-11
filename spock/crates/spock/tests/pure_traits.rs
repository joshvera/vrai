//! Pure traits: `fn`s and laws, impls on built-in and generic types with bounds, and the
//! generated `<model>_laws` models that check every law on every instance.

use std::process::Command;

const GARAGE: &str = include_str!("fixtures/pure_traits/garage.spock");

fn temp_dir(name: &str) -> std::path::PathBuf {
    let dir = std::env::temp_dir().join(format!("spock_pure_{name}_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("mkdir");
    dir
}

/// `spock check` on `source`, with extra arguments: (success, stdout + stderr).
fn check(name: &str, source: &str, args: &[&str]) -> (bool, String) {
    let dir = temp_dir(name);
    let path = dir.join(format!("{name}.spock"));
    std::fs::write(&path, source).expect("write");
    let out = Command::new(env!("CARGO_BIN_EXE_spock"))
        .arg("check")
        .arg(&path)
        .args(args)
        .output()
        .expect("run spock");
    let text =
        format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    (out.status.success(), text)
}

#[test]
fn garage_checks_its_model_and_its_laws() {
    let (ok, out) = check("garage", GARAGE, &[]);
    assert!(ok, "{out}");
    assert!(out.contains("mc: ok, 61,952 distinct states"), "{out}");
    assert!(out.contains("mc_laws: ok, 433,483 distinct states"), "{out}");
    // Associativity over a whole row has too many inputs to enumerate: a warning says so.
    assert!(
        out.contains("law associative isn't checked for Params in model mc_laws: 54010152 inputs"),
        "{out}"
    );
}

#[test]
fn a_law_broken_by_one_impl_fails_the_laws_model() {
    // A timestamp tie keeps the local value instead of merging: not commutative.
    let broken = GARAGE.replace("Lww { ts: self.ts, v: self.v.merge(o.v) }", "self");
    assert_ne!(broken, GARAGE);
    let (ok, out) = check("garage_tie", &broken, &["--model", "mc_laws"]);
    assert!(!ok, "{out}");
    assert!(out.contains("invariant Laws::Crdt_commutative_"), "{out}");
    assert!(out.contains("law commutative(a: Self, b: Self)"), "{out}");
}

const BASE: &str = "
trait Crdt {
    fn merge(self, o: Self) -> Self;
}

impl Crdt for Bool {
    fn merge(self, o: Bool) -> Bool { self || o }
}

struct Lww<T> { ts: 0..=1, v: T }

impl<T: Crdt> Crdt for Lww<T> {
    fn merge(self, o: Lww<T>) -> Lww<T> {
        if o.ts > self.ts { o } else { if o.ts < self.ts { self } else { Lww { ts: self.ts, v: self.v.merge(o.v) } } }
    }
}
";

fn with_state(items: &str, field: &str, init: &str, next: &str) -> String {
    format!(
        "{BASE}{items}
struct State {{ x: {field} }}
impl State {{
    action init() -> State {{ State {{ x: {init} }} }}
    action next(self) -> State {{ State {{ x: {next} }} }}
}}
model mc {{ init = State::init; next = State::next; }}
"
    )
}

#[test]
fn an_instance_that_misses_a_bound_has_no_method() {
    let src = with_state("", "Lww<Int>", "Lww::<Int> { ts: 0, v: 0 }", "self.x.merge(self.x)");
    let (ok, out) = check("bound", &src, &[]);
    assert!(!ok, "{out}");
    assert!(
        out.contains(
            "`Lww<Int>` has no method merge: the impl for Lww<T> needs T: Crdt, and `Int` has no impl of Crdt"
        ),
        "{out}"
    );
}

#[test]
fn an_instance_that_meets_its_bounds_merges() {
    let src = with_state(
        "",
        "Lww<Bool>",
        "Lww::<Bool> { ts: 0, v: false }",
        "self.x.merge(Lww::<Bool> { ts: 0, v: true })",
    );
    let (ok, out) = check("meets", &src, &[]);
    assert!(ok, "{out}");
    assert!(out.contains("mc: ok, 2 distinct states"), "{out}");
}

fn refused(name: &str, src: &str, message: &str) {
    let (ok, out) = check(name, src, &[]);
    assert!(!ok, "{out}");
    assert!(out.contains(message), "expected {message:?} in:\n{out}");
}

#[test]
fn an_impl_must_match_the_trait() {
    let src = with_state(
        "impl Crdt for Int { fn merge(self, o: Bool) -> Int { self } }",
        "Bool",
        "false",
        "self.x",
    );
    refused("sig", &src, "Crdt::merge for Int: o is a Int in the trait");
    let src = with_state(
        "impl Crdt for Int { fn other(self) -> Int { self } }",
        "Bool",
        "false",
        "self.x",
    );
    refused("extra", &src, "other is not a member of Crdt");
}

#[test]
fn a_type_has_one_impl_of_a_trait() {
    let src = with_state(
        "impl Crdt for Bool { fn merge(self, o: Bool) -> Bool { self && o } }",
        "Bool",
        "false",
        "self.x",
    );
    refused("twice", &src, "a second impl of Crdt for Bool");
}

#[test]
fn a_pure_trait_is_a_bound_not_a_value() {
    let src = with_state("", "any Crdt", "false", "self.x");
    refused(
        "any",
        &src,
        "Crdt is a pure trait: a bound (`impl<T: Crdt> ..`), not a value type (`any Crdt`)",
    );
}

#[test]
fn a_law_takes_self_first_and_makes_the_trait_pure() {
    let src = "trait Crdt { fn merge(self, o: Self) -> Self; law odd(x: Int, a: Self) { true } }
impl Crdt for Bool { fn merge(self, o: Bool) -> Bool { self || o } }
struct State { x: Bool }
impl State { action init() -> State { State { x: false } } action next(self) -> State { self } }
model mc { init = State::init; next = State::next; }";
    refused("law_self", src, "law odd: its first parameter is a `Self`");
    let src = "trait Net { action send(self) -> Self; law l(a: Self) { true } }
struct State { x: Bool }
impl State { action init() -> State { State { x: false } } action next(self) -> State { self } }
model mc { init = State::init; next = State::next; }";
    refused("law_effect", src, "Net has laws, so it is pure");
}

#[test]
fn laws_of_an_infinite_type_are_not_enumerated() {
    // `Bool` is finite and checked; `Int` is infinite and has no case in the laws model.
    let src = "trait Max { fn max(self, o: Self) -> Self; law idem(a: Self) { a.max(a) == a } }
impl Max for Int { fn max(self, o: Int) -> Int { if o > self { o } else { self } } }
impl Max for Bool { fn max(self, o: Bool) -> Bool { self || o } }
struct State { x: Int, y: Bool }
impl State {
    action init() -> State { State { x: 0, y: false } }
    action next(self) -> State { require self.x < 2; State { x: self.x.max(self.x + 1), y: self.y.max(true) } }
}
model mc { init = State::init; next = State::next; deadlock = false; }";
    let (ok, out) = check("infinite", src, &[]);
    assert!(ok, "{out}");
    assert!(out.contains("mc_laws: ok, 2 distinct states"), "{out}");
}
