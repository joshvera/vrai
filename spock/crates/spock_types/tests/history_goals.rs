//! F0027. A ladder selects reads of the model's bound ghost handler.
use spock_types::load;

fn refuses(source: &str, reason: &str) {
    let d = load("history.spock", source, Some("m")).unwrap_err();
    assert!(d.message.contains(reason), "expected {reason}, got {}", d.message);
}

#[cfg(not(feature = "experimental-ghost-carriers"))]
#[test]
fn setting_requires_experimental_feature_even_when_empty() {
    refuses(
        "struct State { n: Int }
        impl State {
            action init() -> State { State { n: 0 } }
            action step(self) -> State { self }
        }
        model m { init = State::init; next = State::step; covers = []; }",
        "experimental-ghost-carriers",
    );
}

#[cfg(feature = "experimental-ghost-carriers")]
mod enabled {
    use super::*;
    use spock_ir::{CarrierPath, Program};

    const SOURCE: &str = "
type Key = 0..2;
effect Reads {
    action new() -> Self;
    spec fn pending(&self) -> Bool;
    spec fn full(&self) -> Bool;
}
struct Book { #count: Int }
impl Reads for Book {
    action new() -> Book { Book { #count: 0 } }
    spec fn pending(&self) -> Bool { self.#count > 0 }
    spec fn full(&self) -> Bool { self.#count == 2 }
}
struct State { n: Int, #reads: any Reads }
impl State {
    action init() -> State {
        let h = Reads::new();
        State { n: 0, #reads: h }
    }
    action step(self) -> State { State { ..self, n: self.n + 1 } }
}
model m {
    type Reads = Book;
    init = State::init;
    next = State::step;
    covers = [Reads::pending, Reads::full];
}
";

    fn program(source: &str) -> Program {
        let p = load("history.spock", source, Some("m"))
            .unwrap_or_else(|d| panic!("{}", d.render("history.spock", source)));
        p.validate().unwrap();
        p
    }

    #[test]
    fn ladder_resolves_in_source_order() {
        let p = program(SOURCE);
        assert_eq!(p.model.covers.len(), 2);
        for (goal, method) in p.model.covers.iter().zip(["pending", "full"]) {
            assert_eq!(goal.name, format!("Reads::{method}"));
            assert_eq!(&SOURCE[goal.span.lo as usize..goal.span.hi as usize], goal.name);
            assert_eq!(goal.carrier, CarrierPath::Field(1));
            assert_eq!(p.fns[goal.pred.index()].name, format!("Book::{method}"));
        }
        let json = serde_json::to_string(&p).unwrap();
        assert_eq!(serde_json::from_str::<Program>(&json).unwrap().model, p.model);
    }

    #[test]
    fn keyed_and_generic_carriers_bind_the_value_type() {
        let keyed = SOURCE
            .replace("any Reads", "Map<Key, any Reads>")
            .replace("#reads: h", "#reads: { k -> h for k: Key }");
        let generic = keyed
            .replace("effect Reads", "effect Reads<T>")
            .replace("impl Reads", "impl Reads<Key>")
            .replace("any Reads", "any Reads<Key>")
            .replace("Reads::", "Reads::<Key>::");
        for source in [keyed, generic] {
            let p = program(&source);
            assert_eq!(p.model.covers[0].carrier, CarrierPath::Keyed(1));
        }
    }

    #[test]
    fn inherited_goals_follow_the_selected_binding() {
        let second =
            SOURCE.split("struct Book").nth(1).unwrap().split("struct State").next().unwrap();
        let source = SOURCE.replace("model m", "model base")
            + &format!(
                "struct Other{} model m {{ ..base; type Reads = Other; }}",
                second.replace("Book", "Other")
            );
        let p = program(&source);
        assert_eq!(p.fns[p.model.covers[0].pred.index()].name, "Other::pending");
    }

    #[test]
    fn accepts_a_spec_read_defined_on_the_handler() {
        let source = SOURCE
            .replace("spec fn full(&self) -> Bool;", "")
            .replace("    spec fn full", "} impl Book { spec fn full");
        let p = program(&source);
        assert_eq!(p.fns[p.model.covers[1].pred.index()].name, "Book::full");
    }

    #[test]
    fn rejects_wrong_shape_or_missing_spec_read() {
        for source in [
            SOURCE.replace("pending(&self)", "pending(&self, k: Int)"),
            SOURCE
                .replace("pending(&self) -> Bool", "pending(&self) -> Int")
                .replace("self.#count > 0", "self.#count"),
            SOURCE.replace("spec fn pending", "fn pending").replace("self.#count > 0", "true"),
            SOURCE.replace("Reads::pending", "Reads::absent"),
            SOURCE.replace("Reads::pending", "Reads::new"),
        ] {
            refuses(&source, "requires a bound spec fn");
        }
        refuses(&SOURCE.replace("Reads::pending", "true"), "Interface::goal");
        refuses(&SOURCE.replace("Reads::pending", "State::pending"), "no bound effect carrier");
    }

    #[test]
    fn rejects_real_unbound_or_ambiguous_carriers() {
        refuses(&SOURCE.replace("#reads", "reads"), "requires a ghost carrier");
        refuses(&SOURCE.replace("type Reads = Book;", ""), "gives no handler for Reads");
        let two =
            SOURCE.replace("#reads: any Reads", "#reads: any Reads, #other: any Reads").replace(
                "State { n: 0, #reads: h }",
                "let h2 = Reads::new(); State { n: 0, #reads: h, #other: h2 }",
            );
        refuses(&two, "ambiguous cover Reads::pending");
    }

    #[test]
    fn empty_ladder_round_trips_through_legacy_ir() {
        let p = program(&SOURCE.replace("[Reads::pending, Reads::full]", "[]"));
        let json = serde_json::to_string(&p).unwrap();
        assert!(!json.contains("\"covers\""));
        assert!(serde_json::from_str::<Program>(&json).unwrap().model.covers.is_empty());
    }

    #[test]
    fn invalid_ir_cannot_target_another_field_or_function_shape() {
        let mut p = program(
            &SOURCE
                .replace("action step(self)", "fn real(self) -> Bool { true } action step(self)"),
        );
        for path in [CarrierPath::Field(0), CarrierPath::Field(99), CarrierPath::Keyed(1)] {
            p.model.covers[0].carrier = path;
            assert!(p.validate().unwrap_err().message.contains("invalid ghost carrier"));
        }
        p.model.covers[0].carrier = CarrierPath::Field(1);
        p.model.covers[0].pred =
            spock_ir::FnId(p.fns.iter().position(|f| f.name == "State::real").unwrap() as u32);
        assert!(p.validate().unwrap_err().message.contains("fn(handler) -> Bool"));
    }
}
