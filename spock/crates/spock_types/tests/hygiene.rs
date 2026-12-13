//! Hygiene of the effect rewrite. The effect checks and the handler substitution match type
//! names by their text; a type parameter that spells a trait's, a handler's or a carrier's name
//! must still mean the parameter. Renaming a bound type parameter (alpha-equivalence) changes
//! no program.

use spock_ir::Program;
use spock_types::load;

/// A model with an effect trait `Net`, its handler `Bag`, the carrier `State`, and a type
/// parameter `T` bound by a struct, an inherent impl, an alias, a variant type, a generic
/// trait and its impl.
const SPEC: &str = "
type Node = 0..3;
effect Net {
    action new() -> Self;
    action send(self, to: Node) -> Self;
}
struct Bag { flight: Set<Node> }
impl Net for Bag {
    action new() -> Bag { Bag { flight: {} } }
    action send(self, to: Node) -> Bag { Bag { flight: self.flight | {to} } }
}
struct Cell<T> { v: T, seen: Set<T> }
impl<T> Cell<T> {
    fn get(self) -> T { let x: T = self.v; x }
    fn put(self, x: T) -> Cell<T> { Cell { v: x, seen: self.seen | {x} } }
}
type Pair<T> = (T, Int);
type Opt<T> = | Nothing | Just(T) | Named { it: T };
trait Show<T> { fn show(self) -> T; }
impl<T> Show<T> for Cell<T> { fn show(self) -> T { self.v } }
struct State { c: Cell<Int>, p: Pair<Bool>, o: Opt<Node>, net: any Net }
impl State {
    action init() -> State {
        let net = Net::new();
        State { c: Cell { v: 0, seen: {} }, p: (true, 0), o: Opt::Nothing, net }
    }
    action step(self) -> State {
        require self.c.get() < 2;
        let n2 = self.net.send(1);
        State { c: self.c.put(self.c.get() + 1), p: (false, self.p.1 + 1), o: Opt::Just(1), net: n2 }
    }
    fn small(self) -> Bool { self.c.get() <= 2 }
}
model m { type Net = Bag; init = State::init; next = State::step; invariants = [State::small]; deadlock = false; }
";

/// `SPEC` with the type parameter `T` spelled `name`.
fn renamed(name: &str) -> String {
    let mut out = String::new();
    let mut word = String::new();
    for c in SPEC.chars().chain(std::iter::once(' ')) {
        if c.is_ascii_alphanumeric() || c == '_' {
            word.push(c);
            continue;
        }
        out.push_str(if word == "T" { name } else { &word });
        word.clear();
        out.push(c);
    }
    out.pop();
    out
}

fn lower(source: &str) -> Program {
    load("hygiene.spock", source, None)
        .unwrap_or_else(|e| panic!("{}", e.render("hygiene.spock", source)))
}

/// The program as JSON with every source span zeroed: renamings of different lengths lower to
/// the same program when only their spans differ.
fn without_spans(program: &Program) -> serde_json::Value {
    fn zero(value: &mut serde_json::Value) {
        match value {
            serde_json::Value::Object(map) => {
                if map.len() == 3 && ["file", "lo", "hi"].iter().all(|k| map.contains_key(*k)) {
                    map.insert("lo".into(), 0.into());
                    map.insert("hi".into(), 0.into());
                }
                map.values_mut().for_each(zero);
            }
            serde_json::Value::Array(items) => items.iter_mut().for_each(zero),
            _ => {}
        }
    }
    let mut value = serde_json::to_value(program).expect("a program is JSON");
    zero(&mut value);
    value
}

#[test]
fn a_type_parameter_named_as_an_item_means_the_parameter() {
    let want = without_spans(&lower(SPEC));
    // The trait, its handler and the carrier were captured before the fix; the rest are
    // items the rewrite does not match, renamed to show the renaming is uniform.
    for name in ["Net", "Bag", "State", "Node", "Cell", "Pair", "Opt", "Show", "U"] {
        let source = renamed(name);
        assert_ne!(source, SPEC);
        assert_eq!(without_spans(&lower(&source)), want, "T renamed to {name}");
    }
}

#[test]
fn a_free_trait_name_is_still_the_trait() {
    // Only a bound name is renamed: an interface typed field of a struct that does not bind
    // `Net` is still refused as a second carrier of the trait's value.
    let source = SPEC.replace("struct Cell<T> { v: T,", "struct Cell<T> { w: Net, v: T,");
    let message = load("hygiene.spock", &source, None).expect_err("refused").message;
    assert!(message.contains("Cell holds a Net in w"), "{message}");
}
