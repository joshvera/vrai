//! User-defined effects (F0014 §1): an interface's handler is bound per model, and the front
//! end's opacity, linearity and commit checks hold of the file before any handler is put in.

use spock_types::load;

const BASE: &str = "
type Node = 0..3;
type Sent = | Delivered | Lost;

interface Net {
    action new() -> Net;
    action send(self, to: Node) -> (Net, Sent);
}

struct Bag { flight: Set<Node> }

impl Bag {
    action new() -> Bag { Bag { flight: {} } }
    action send(self, to: Node) -> (Bag, Sent) { (Bag { flight: self.flight | {to} }, Sent::Delivered) }
}

struct State { n: Int, net: Net }

impl State {
    action init() -> State {
        INIT
    }
    action step(self) -> State {
        STEP
    }
    FNS
}

model m {
    BIND
    init = State::init;
    next = State::step;
}
";

const INIT: &str = "let net = Net::new(); State { n: 0, net }";
const STEP: &str = "let (net, s) = self.net.send(1); State { ..self, net }";

fn spec(init: &str, step: &str, fns: &str, bind: &str) -> String {
    BASE.replace("INIT", init).replace("STEP", step).replace("FNS", fns).replace("BIND", bind)
}

fn error(init: &str, step: &str, fns: &str) -> String {
    match load("effects.spock", &spec(init, step, fns, "type Net = Bag;"), None) {
        Ok(_) => panic!("loaded:\n{step}"),
        Err(d) => d.message,
    }
}

fn step_error(step: &str) -> String {
    error(INIT, step, "")
}

#[test]
fn a_bound_interface_loads_as_its_handler() {
    let program = load("effects.spock", &spec(INIT, STEP, "", "type Net = Bag;"), None)
        .unwrap_or_else(|d| panic!("{}", d.message));
    assert!(program.actions.iter().any(|a| a.name == "Bag::send"));
    let shown = format!("{:?}", program.types);
    assert!(!shown.contains("\"Net\""), "{shown}");
}

#[test]
fn a_model_must_bind_the_interface() {
    let message = load("effects.spock", &spec(INIT, STEP, "", ""), None).unwrap_err().message;
    assert!(message.contains("gives no handler for Net"), "{message}");
}

#[test]
fn the_handler_has_each_operation_with_its_signature() {
    let source = spec(INIT, STEP, "", "type Net = Bag;").replace(
        "action send(self, to: Node) -> (Bag, Sent)",
        "action send(self, to: Int) -> (Bag, Sent)",
    );
    let message = load("effects.spock", &source, None).unwrap_err().message;
    assert!(message.contains("Bag::send must be the action send of Net"), "{message}");
}

#[test]
fn an_interface_value_is_opaque() {
    let message = step_error("require self.net == self.net; self");
    assert!(message.contains("interface"), "{message}");
    let message = error(
        INIT,
        "require self.peek(); self",
        "fn peek(self) -> Bool { self.net.flight.len() == 0 }",
    );
    assert!(message.contains("interface"), "{message}");
}

#[test]
fn an_operation_takes_the_handler_the_last_one_returned() {
    let message = step_error(
        "let (a, s) = self.net.send(1); let (b, t) = self.net.send(2); State { ..self, net: b }",
    );
    assert!(message.contains("already used"), "{message}");
    let message = step_error(
        "let (a, s) = self.net.send(1); let (b, t) = a.send(2); State { ..self, net: a }",
    );
    assert!(message.contains("must get the Net the last operation"), "{message}");
    // Chained through the local: fine.
    let ok = spec(
        INIT,
        "let (a, s) = self.net.send(1); let (b, t) = a.send(2); State { ..self, net: b }",
        "",
        "type Net = Bag;",
    );
    load("effects.spock", &ok, None).unwrap_or_else(|d| panic!("{}", d.message));
}

#[test]
fn a_handler_is_not_dropped() {
    let message = step_error("let (a, s) = self.net.send(1); self");
    assert!(message.contains("dropped"), "{message}");
    let message = step_error("let (a, s) = self.net.send(1); State { ..self, n: 1 }");
    assert!(message.contains("dropped"), "{message}");
    let message = step_error("let (a, s) = self.net.send(1); State { ..self, net: self.net }");
    assert!(message.contains("must get"), "{message}");
}

#[test]
fn no_guard_after_the_first_operation() {
    let message =
        step_error("let (a, s) = self.net.send(1); require self.n == 0; State { ..self, net: a }");
    assert!(message.contains("after an operation"), "{message}");
    let message = step_error(
        "let (a, s) = self.net.send(1); let x = one_of({ n for n: Node if n > self.n }); State { ..self, net: a, n: x }",
    );
    assert!(message.contains("after an operation"), "{message}");
    // A result matched with `match`, and a guard before the operation, are fine.
    let ok = spec(
        INIT,
        "require self.n == 0; let (a, s) = self.net.send(1); match s { Sent::Delivered => State { ..self, net: a }, Sent::Lost => State { ..self, n: 1, net: a } }",
        "",
        "type Net = Bag;",
    );
    load("effects.spock", &ok, None).unwrap_or_else(|d| panic!("{}", d.message));
}

#[test]
fn only_init_constructs() {
    let message = step_error("let h = Net::new(); State { ..self, net: h }");
    assert!(message.contains("only the model's `init` makes a Net"), "{message}");
    let message = error("State { n: 0, net: Bag { flight: {} } }", STEP, "");
    assert!(!message.is_empty());
}

#[test]
fn the_token_ring_example_loads_under_every_handler() {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../examples/effects/token_ring.spock");
    let source = std::fs::read_to_string(path).unwrap();
    for model in ["bag", "fifo", "lossy"] {
        load(path, &source, Some(model)).unwrap_or_else(|d| panic!("{model}: {}", d.message));
    }
}
