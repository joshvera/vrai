//! F0027. The same effect is observable or ghost according to its carrier.
use spock_types::load;

const SOURCE: &str = "
type Key = 0..2;
effect Journal {
    action new() -> Self;
    action record(self, x: Int) -> (Self, Int);
}
struct Book { last: Int }
impl Journal for Book {
    action new() -> Book { Book { last: 0 } }
    action record(self, x: Int) -> (Book, Int) { (Book { last: x }, self.last) }
}
struct State { n: Int, #seen: Int, #books: Map<Key, any Journal> }
impl State {
    action init() -> State {
        let b = Journal::new();
        State { n: 0, #seen: 0, #books: { k -> b for k: Key } }
    }
    action tick(self, k: Key) -> State {
        let (b, old) = self.#books[k].record(self.n);
        let previous = old;
        let (next, value) = b.record(previous);
        require self.n < 2;
        State { ..self, n: self.n + 1, #seen: value, #books: self.#books.update(k, next) }
    }
    action step(self) -> State { any k: Key { self.tick(k) } }
}
model m { type Journal = Book; init = State::init; next = State::step; deadlock = false; }
";

fn refuses(source: &str, reason: &str) {
    let d = load("ghost.spock", source, Some("m")).unwrap_err();
    assert!(d.message.contains(reason), "expected {reason}, got {}", d.message);
}

#[test]
fn keyed_results_can_feed_ghost_updates_without_committing() {
    if !cfg!(feature = "experimental-ghost-carriers") {
        refuses(SOURCE, "unsupported ghost fields");
        return;
    }
    let program = load("ghost.spock", SOURCE, Some("m")).unwrap();
    assert!(!program.has_ops());
    assert_eq!(program.validate(), Ok(()));
}

#[cfg(feature = "experimental-ghost-carriers")]
#[test]
fn ghost_results_cannot_escape_through_aliases_or_choices() {
    for (from, to, reason) in [
        ("require self.n < 2;", "require previous < 2;", "guard"),
        ("self.n + 1", "previous", "non-ghost"),
        ("self.n + 1", "value", "non-ghost"),
        ("require self.n < 2;", "let x = one_of({previous});", "domain"),
        ("self.n + 1", "if previous == 0 { 0 } else { 1 }", "non-ghost"),
    ] {
        refuses(&SOURCE.replace(from, to), reason);
    }
    let branch = SOURCE.replace("require self.n < 2;", "if previous == 0 {")
        .replace("    }\n    action step", "        } else { State { ..self, #books: self.#books.update(k, next) } }\n    }\n    action step");
    refuses(&branch, "condition");
}

#[cfg(feature = "experimental-ghost-carriers")]
#[test]
fn a_monitor_cannot_block_the_workload() {
    refuses(&SOURCE.replace("{ (Book", "{ require self.last == 0; (Book"), "ghost operation");
}

#[cfg(feature = "experimental-ghost-carriers")]
#[test]
fn a_shared_real_carrier_cannot_lose_its_commit_mark() {
    let mixed = SOURCE
        .replace("n: Int, #seen", "n: Int, live: any Journal, #seen")
        .replace("State { n: 0", "let l = Journal::new(); State { live: l, n: 0");
    refuses(&mixed, "both ghost and real");
}

#[cfg(feature = "experimental-ghost-carriers")]
#[test]
fn generic_ghost_calls_follow_the_same_rules_before_handler_substitution() {
    let source = SOURCE
        .replace("effect Journal", "effect Journal<T>")
        .replace("impl Journal", "impl Journal<Key>")
        .replace("any Journal", "any Journal<Key>")
        .replace("Journal::", "Journal::<Key>::");
    let program = load("ghost.spock", &source, Some("m")).unwrap();
    assert!(!program.has_ops());
    refuses(&source.replace("self.n + 1", "previous"), "non-ghost");
}

#[cfg(feature = "experimental-ghost-carriers")]
#[test]
fn scalar_ghost_handler_can_read_its_own_ghost_fields() {
    let source = SOURCE
        .replace("last", "#last")
        .replace("Map<Key, any Journal>", "any Journal")
        .replace("{ k -> b for k: Key }", "b")
        .replace("self.#books[k]", "self.#books")
        .replace("self.#books.update(k, next)", "next");
    let program = load("ghost.spock", &source, Some("m")).unwrap();
    assert!(!program.has_ops());
}
