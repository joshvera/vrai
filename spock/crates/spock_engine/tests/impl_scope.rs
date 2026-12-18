//! Concrete impl patterns refer to aliases in the declaration, even on a cache miss
//! nested in a different generic impl.
mod common;

use common::{check_both, load};
use spock_engine::{Outcome, Value};
use spock_types::{Constants, Entry, Files, SourceRoot, load_entry, models_in_entry};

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

const CELL: &str = r#"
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

#[test]
fn later_patterns_see_parameters_bound_by_the_same_impl() {
    let source = CELL;
    let names = spock_types::models(&spock_syntax::parse(source).unwrap());
    assert_eq!(names, ["m[Cell<Int, Seq<Int>>=Bit]"]);
    let program = load(source, &names[0]);
    assert_eq!(program.model.name, names[0]);
    assert!(matches!(check_both(&program).outcome, Outcome::Ok));
}

fn nested_model(element: &str) -> String {
    let mut source = MODEL.to_owned();
    let head = source.find("struct H").unwrap()..source.find("struct G").unwrap();
    source.replace_range(
        head,
        r#"struct H<A, B> { a: A, b: B }
impl<X> H<Seq<X>, X> { fn pick() -> Int { 1 } }

"#,
    );
    source.replace("H::<Int>", &format!("H::<Seq<{element}>, Int>"))
}

#[test]
fn nested_binding_rejects_a_conflicting_second_argument() {
    let source = nested_model("Bool");
    let error = spock_types::load("test.spock", &source, Some("demo"))
        .expect_err("selected impl<X> H<Seq<X>, X> for H<Seq<Bool>, Int>");
    assert_eq!(error.message, "there's no function H::<..>::pick");
    assert_eq!(error.span.lo as usize, source.find("H::<Seq<Bool>, Int>::pick").unwrap());
}

#[test]
fn nested_binding_shadows_the_alias_and_matches_the_second_argument() {
    initial_violation(&nested_model("Int"));
}

const NESTED_CELL: &str = r#"
type X = Bool;
trait Cell<A, B> { action new() -> Self; }
struct Bit { v: Bool }
impl<X> Cell<Seq<X>, X> for Bit { action new() -> Self { Bit { v: false } } }
struct S { a: any Cell<Seq<Int>, Int> }
impl S {
    action init() -> S { let a = Cell::<Seq<Int>, Int>::new(); S { a } }
    action next(self) -> S { self }
}
model m { init = S::init; next = S::next; }
"#;

#[test]
fn trait_discovery_and_lowering_agree_on_nested_bindings() {
    let source = NESTED_CELL;
    let names = spock_types::models(&spock_syntax::parse(source).unwrap());
    assert_eq!(names, ["m[Cell<Seq<Int>, Int>=Bit]"]);
    let program = load(source, &names[0]);
    assert!(matches!(check_both(&program).outcome, Outcome::Ok));

    let conflict = source.replace("Seq<Int>", "Seq<Bool>");
    assert_eq!(spock_types::models(&spock_syntax::parse(&conflict).unwrap()), ["m"]);
    assert!(spock_types::load("test.spock", &conflict, Some("m")).is_err());
}

#[test]
fn tuple_components_bind_before_the_next_impl_argument() {
    let tuple = |element: &str| {
        nested_model(element)
            .replace("Seq<X>", "(X, Bool)")
            .replace(&format!("Seq<{element}>"), &format!("({element}, Bool)"))
    };
    let conflict = tuple("Bool");
    let error = spock_types::load("test.spock", &conflict, Some("demo"))
        .expect_err("selected impl<X> H<(X, Bool), X> for H<(Bool, Bool), Int>");
    assert_eq!(error.message, "there's no function H::<..>::pick");
    initial_violation(&tuple("Int"));
}

#[test]
fn tuple_bindings_agree_in_trait_discovery_and_lowering() {
    let source = NESTED_CELL.replace("Seq<X>", "(X, Bool)").replace("Seq<Int>", "(Int, Bool)");
    let conflict = source.replace("(Int, Bool)", "(Bool, Bool)");
    assert_eq!(spock_types::models(&spock_syntax::parse(&conflict).unwrap()), ["m"]);
    assert!(spock_types::load("test.spock", &conflict, Some("m")).is_err());
    let names = spock_types::models(&spock_syntax::parse(&source).unwrap());
    assert_eq!(names, ["m[Cell<(Int, Bool), Int>=Bit]"]);
    assert!(matches!(check_both(&load(&source, &names[0])).outcome, Outcome::Ok));
}

#[test]
fn bound_alias_matches_its_expansion_in_trait_discovery_and_lowering() {
    let source =
        CELL.replace("impl<T> Cell<T, Seq<T>>", "type Row<U> = Seq<U>;\nimpl<T> Cell<T, Row<T>>");
    let names = spock_types::models(&spock_syntax::parse(&source).unwrap());
    assert_eq!(names, ["m[Cell<Int, Seq<Int>>=Bit]"]);
    assert!(matches!(check_both(&load(&source, &names[0])).outcome, Outcome::Ok));
    let conflict = source.replace("Seq<Int>", "Seq<Bool>");
    assert_eq!(spock_types::models(&spock_syntax::parse(&conflict).unwrap()), ["m"]);
    assert!(spock_types::load("test.spock", &conflict, Some("m")).is_err());
}

struct Library;

impl Files for Library {
    fn read(&self, path: &str) -> Result<String, String> {
        match path {
            "/proj/lib.spock" => Ok("type R = Bool;".into()),
            _ => Err(format!("unexpected module {path}")),
        }
    }
}

fn with_import_twins(body: &str, check: impl Fn(Entry<'_>)) {
    let root = SourceRoot::new("/proj");
    for alias in ["Other", "X"] {
        let source = format!("use lib::{{R as {alias}}};\n{body}");
        check(Entry { path: "/proj/app.spock", source: &source, root: &root, files: &Library });
    }
}

const REPEATED: &str = r#"
struct H<A, B> { a: A, b: B }
impl<X> H<X, X> { fn pick() -> Int { 1 } }
struct State { x: Int }
impl State {
    action init() -> State { State { x: H::<Int, Int>::pick() } }
    action next(self) -> State { self }
    fn is_zero(self) -> Bool { self.x == 0 }
}
model demo { init = State::init; next = State::next; invariants = [State::is_zero]; }
"#;

#[test]
fn repeated_parameter_accepts_the_bound_type_despite_a_selective_import() {
    with_import_twins(REPEATED, |entry| {
        let loaded = load_entry(entry, Some("demo"), Constants::Bound).unwrap();
        let Outcome::InvariantViolated { trace, .. } = check_both(&loaded.program).outcome else {
            panic!("expected H<Int, Int>::pick to return 1");
        };
        assert_eq!(trace[0].fields, [Value::Int(1)]);
    });
}

#[test]
fn repeated_parameter_rejects_the_imported_type() {
    let conflict = REPEATED.replace("H::<Int, Int>", "H::<Int, Bool>");
    with_import_twins(&conflict, |entry| {
        let errors = load_entry(entry, Some("demo"), Constants::Bound)
            .expect_err("selected impl<X> H<X, X> for H<Int, Bool>");
        assert_eq!(errors[0].message, "there's no function H::<..>::pick");
    });
}

fn check_imported_cell(pattern: &str, actual: &str, conflict: &str) {
    let source = CELL
        .replace(
            "impl<T> Cell<T, Seq<T>>",
            &format!("type Row<U> = Seq<U>;\nimpl<X> Cell<X, {pattern}>"),
        )
        .replace("Seq<Int>", actual);
    with_import_twins(&source, |entry| {
        let names = models_in_entry(&spock_syntax::parse(entry.source).unwrap(), entry);
        assert_eq!(names, [format!("m[Cell<Int, {actual}>=Bit]")]);
        let loaded = load_entry(entry, Some(&names[0]), Constants::Bound).unwrap();
        assert!(matches!(check_both(&loaded.program).outcome, Outcome::Ok));
    });
    let invalid = source.replace(&format!("Int, {actual}>"), &format!("Int, {conflict}>"));
    with_import_twins(&invalid, |entry| {
        assert_eq!(models_in_entry(&spock_syntax::parse(entry.source).unwrap(), entry), ["m"]);
        assert!(load_entry(entry, Some("m"), Constants::Bound).is_err());
    });
}

#[test]
fn selective_import_preserves_repeated_trait_parameters() {
    check_imported_cell("X", "Int", "Bool");
}

#[test]
fn selective_import_preserves_bindings_inside_fully_bound_patterns() {
    check_imported_cell("Row<X>", "Seq<Int>", "Seq<Bool>");
    check_imported_cell("(X, Bool)", "(Int, Bool)", "(Bool, Bool)");
}

#[test]
fn an_alias_body_keeps_its_own_import_when_an_impl_parameter_shadows_it() {
    let source = CELL
        .replace("trait Cell", "use lib::{R as X};\ntype Fixed = Seq<X>;\ntrait Cell")
        .replace("impl<T> Cell<T, Seq<T>>", "impl<X> Cell<X, Fixed>")
        .replace("Seq<Int>", "Seq<Bool>");
    let root = SourceRoot::new("/proj");
    let entry = Entry { path: "/proj/app.spock", source: &source, root: &root, files: &Library };
    let names = models_in_entry(&spock_syntax::parse(&source).unwrap(), entry);
    assert_eq!(names, ["m[Cell<Int, Seq<Bool>>=Bit]"]);
    let loaded = load_entry(entry, Some(&names[0]), Constants::Bound).unwrap();
    assert!(matches!(check_both(&loaded.program).outcome, Outcome::Ok));
}
