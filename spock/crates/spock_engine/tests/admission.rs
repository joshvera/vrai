//! P0. Compiling the history family in must not admit unrelated upstream syntax.
use spock_types::load;

#[cfg(feature = "experimental-history-goals")]
#[test]
fn history_admits_ghost_carriers_and_nothing_else() {
    let guarded = "struct State { x: (Int, Int) }
        impl State {
            action init() -> State { State { x: (0, 1) } }
            action next(self) -> State { match self.x.0 { n if n == 0 => self, _ => self } }
        }
        model m { init = State::init; next = State::next; }";
    let d = load("m.spock", guarded, Some("m")).unwrap_err();
    assert_eq!(d.message, "unsupported action match guards");

    let covers = "struct State { x: Int }
        impl State {
            action init() -> State { State { x: 0 } }
            action next(self) -> State { self }
        }
        model m { init = State::init; next = State::next; covers = []; }";
    load("m.spock", covers, Some("m")).unwrap();
}

#[cfg(not(feature = "experimental-history-goals"))]
#[test]
fn history_syntax_is_refused_without_the_feature() {
    let covers = "struct State { x: Int }
        impl State {
            action init() -> State { State { x: 0 } }
            action next(self) -> State { self }
        }
        model m { init = State::init; next = State::next; covers = []; }";
    assert!(load("m.spock", covers, Some("m")).is_err());
}
