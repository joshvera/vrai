//! Concrete impl patterns refer to aliases in the declaration, even on a cache miss
//! nested in a different generic impl.
mod common;

use common::{check_both, load};
use spock_engine::{Outcome, Value};

const MODEL: &str = r#"
type X = Bool;
type Y = Int;

struct H<T> { v: T }
impl H<X> { fn pick() -> Int { 0 } }
impl H<Y> { fn pick() -> Int { 1 } }

struct G<X, Y> { a: X, b: Y }
impl<X, Y> G<X, Y> {
    action make() -> State {
        State { x: H::<Int>::pick() }
    }
}
struct State { x: Int }
impl State {
    action next(self) -> State { self }
    fn is_zero(self) -> Bool { self.x == 0 }
}
model demo {
    init = G::<Int, Bool>::make;
    next = State::next;
    invariants = [State::is_zero];
}
"#;

fn initial_violation(source: &str) {
    let report = check_both(&load(source, "demo"));
    let Outcome::InvariantViolated { name, trace } = report.outcome else {
        panic!("expected an initial violation at x = 1, got {:?}", report.outcome);
    };
    assert_eq!(name, "State::is_zero");
    assert_eq!(trace.len(), 1);
    assert_eq!(trace[0].fields, [Value::Int(1)]);
}

#[test]
fn first_use_in_generic_action_selects_the_int_impl() {
    initial_violation(MODEL);
}

#[test]
fn ordinary_first_use_warms_only_the_requested_specialization() {
    let warm = format!("{MODEL}\nfn warm() -> Int {{ H::<Int>::pick() }}");
    initial_violation(&warm);
    // H<Int> is already cached. The first call to H<Bool> is still inside G.
    initial_violation(
        &warm.replace("x: H::<Int>::pick()", "x: H::<Int>::pick() - H::<Bool>::pick()"),
    );
}

#[test]
fn bool_result_cannot_initialize_an_int_field_in_either_order() {
    let invalid = MODEL.replace("pick() -> Int { 1 }", "pick() -> Bool { true }");
    for helper in ["fn warm() -> Int { let unused = H::<Int>::pick(); 0 }", ""] {
        let src = format!("{invalid}\n{helper}");
        let error = spock_types::load("test.spock", &src, Some("demo"))
            .expect_err("accepted Bool in State.x: Int");
        assert_eq!(error.message, "expected `Int`, found `Bool`");
        assert_eq!(error.span.lo as usize, src.find("H::<Int>::pick()").unwrap());
    }
}

#[test]
fn builtin_receiver_patterns_use_their_own_aliases() {
    let source = MODEL
        .replace("impl H<X>", "impl Seq<X>")
        .replace("impl H<Y>", "impl Seq<Y>")
        .replace("fn pick()", "fn pick(self)")
        .replace("H::<Int>::pick()", "[1].pick()");
    initial_violation(&source);
}

#[test]
fn later_patterns_see_parameters_bound_by_the_same_impl() {
    let source = r#"
trait Cell<A, B> { action new() -> Self; }
struct Bit { v: Bool }
impl<T> Cell<T, Seq<T>> for Bit { action new() -> Self { Bit { v: false } } }

struct S { a: any Cell<Int, Seq<Int>> }
impl S {
    action init() -> S { let a = Cell::<Int, Seq<Int>>::new(); S { a } }
    action next(self) -> S { self }
}
model m { init = S::init; next = S::next; }
"#;
    let names = spock_types::models(&spock_syntax::parse(source).unwrap());
    assert_eq!(names, ["m[Cell<Int, Seq<Int>>=Bit]"]);
    let program = load(source, &names[0]);
    assert_eq!(program.model.name, names[0]);
    assert!(matches!(check_both(&program).outcome, Outcome::Ok));
}
