//! F0019. Distinguish a refused feature from a broken lowering or an ignored annotation.
use spock_ir::{Program, Temporal};
use spock_types::load;

fn check(next: &str, property: &str) -> Result<Program, String> {
    let source = format!(
        "struct State {{ x: (Int, Int) }}
         impl State {{
             action init() -> State {{ State {{ x: (0, 1) }} }}
             action next(self) -> State {{ {next} }}
             fn check() -> Temporal {{ {property} }}
         }}
         model m {{ init = State::init; next = State::next; properties = [State::check]; }}"
    );
    load("m.spock", &source, None).map_err(|err| err.message)
}

#[test]
fn predicate_return_annotation_must_be_boolean() {
    let error = check("self", "always(fn(s: State) -> Int { s.x.0 == 0 })").unwrap_err();
    assert_eq!(error, "expected `Bool`, found `Int`");
}

fn check_arity(program: &Program, states: usize, captures: usize) {
    let mut formula = &program.model.properties[0].formula;
    if let Temporal::All(_, _, inner) = formula {
        formula = inner;
    }
    let Temporal::Always(inner) = formula else { panic!("expected always") };
    let (id, args) = match inner.as_ref() {
        Temporal::State(id, args) if states == 1 => (id, args),
        Temporal::Step(id, args) if states == 2 => (id, args),
        other => panic!("expected a predicate of {states} states, got {other:?}"),
    };
    assert_eq!(args.len(), captures);
    assert_eq!(program.fns[id.index()].params as usize, states + captures);
}

#[test]
fn a_state_parameter_shadows_the_quantifier() {
    let program = check("self", "all s in 0..=1 { always(fn(s: State) { s.x.0 == 0 }) }").unwrap();
    check_arity(&program, 1, 0);
}

#[test]
fn predicate_patterns_bind_locals_after_states_and_captures() {
    for (property, states, captures) in [
        ("always(fn(State { x: (a, b) }) -> Bool { a + 1 == b })", 1, 0),
        ("always(fn(State { x: (a, b) }, t: State) { a == t.x.0 })", 2, 0),
        ("all k in 0..=1 { always(fn(State { x: (a, b) }) { a <= k }) }", 1, 1),
        ("all a in 0..=1 { always(fn(State { x: (a, b) }) { a <= b }) }", 1, 0),
    ] {
        let result = check("self", property);
        if cfg!(feature = "experimental-upstream") {
            check_arity(&result.unwrap(), states, captures);
        } else {
            assert_eq!(result.unwrap_err(), "unsupported predicate patterns");
        }
    }
}

#[test]
fn invalid_tuple_pattern_reports_the_pair_size_or_the_exclusion() {
    let error = check("self", "always(fn(State { x: (a, b, c) }) { true })").unwrap_err();
    if cfg!(feature = "experimental-upstream") {
        assert_eq!(error, "the tuple has 2 components");
    } else {
        assert_eq!(error, "unsupported predicate patterns");
    }
}

#[test]
fn even_a_shadowed_action_guard_must_be_boolean_or_explicitly_refused() {
    let next = "match self.x.0 { n if true => self, n if n + 1 => self, _ => self }";
    let error = check(next, "always(fn(s: State) { true })").unwrap_err();
    if cfg!(feature = "experimental-upstream") {
        assert_eq!(error, "expected `Bool`, found `Int`");
    } else {
        assert_eq!(error, "unsupported action match guards");
    }
}

#[cfg(feature = "experimental-upstream")]
#[test]
fn destructuring_does_not_expose_generated_state_names() {
    let error =
        check("self", "always(fn(State { x: (a, b) }) { __state_0.x.0 == a })").unwrap_err();
    assert!(error.contains("__state_0"), "{error}");
}

fn with_declarations(declarations: &str) -> Result<Program, String> {
    let src = format!(
        "{declarations}
         struct State {{ x: Int }}
         impl State {{
            action init() -> State {{ State {{ x: 0 }} }}
            action next(self) -> State {{ self }}
         }}
         model m {{ init = State::init; next = State::next; }}"
    );
    load("m.spock", &src, None).map_err(|e| e.message)
}

#[test]
fn rational_new_calls_the_user_function_with_the_original_arguments() {
    use spock_ir::{BinOp, ExprKind};
    let p = with_declarations(
        "struct Rational { x: Int }
         impl Rational { fn new(a: Int, b: Int) -> Int { a } }
         fn same() -> Bool { Rational::new(1, 2) == Rational::new(2, 4) }",
    )
    .unwrap();
    let same = p.fns.iter().find(|f| f.name == "same").unwrap();
    let ExprKind::Binary(BinOp::Eq, left, right) = &same.body.kind else {
        panic!("expected equality")
    };
    for (operand, first) in [(left, 1), (right, 2)] {
        let ExprKind::Call(id, args) = &operand.kind else { panic!("{:?}", operand.kind) };
        assert_eq!(p.fns[id.index()].name, "Rational::new");
        assert_eq!(args[0].kind, ExprKind::Int(first));
    }
}

#[test]
fn associated_builtins_do_not_override_user_constructors() {
    for (ty, name) in [
        ("Rational", "from_int"),
        ("String", "from_chars"),
        ("Char", "from_code"),
        ("f8", "nan"),
        ("f16", "inf"),
        ("f32", "neg_inf"),
        ("f64", "from_bits"),
        ("f32", "from_int"),
    ] {
        let src = format!(
            "struct {ty} {{ x: Int }}
             impl {ty} {{ fn {name}() -> Int {{ 17 }} }}
             fn user() -> Int {{ {ty}::{name}() }}"
        );
        let p = with_declarations(&src).unwrap_or_else(|e| panic!("{ty}::{name}: {e}"));
        let user = p.fns.iter().find(|f| f.name == "user").unwrap();
        let spock_ir::ExprKind::Call(id, _) = user.body.kind else { panic!("{ty}::{name}") };
        assert_eq!(p.fns[id.index()].name, format!("{ty}::{name}"));
    }
}

#[test]
fn unshadowed_constructors_still_lower_as_builtins() {
    let p = with_declarations(
        "fn ratio() -> Rational { Rational::new(1, 2) }
         fn as_string() -> String { String::from_chars(['a']) }
         fn as_char() -> Option<Char> { Char::from_code(97) }
         fn infinity() -> f32 { f32::inf() }",
    )
    .unwrap();
    p.validate().unwrap();
}

#[test]
fn action_guards_have_one_policy_in_steps_and_let_initializers() {
    let guarded = "match self.x.0 {
        n if n == 0 => State { x: (1, 2) },
        n if n <= 1 => State { x: (2, 3) },
        n if 1 / n == 1 => State { x: (3, 4) },
        _ => self,
    }";
    for next in [format!("let result = {guarded}; result"), guarded.to_owned()] {
        let result = check(&next, "always(fn(s: State) { true })");
        if cfg!(feature = "experimental-upstream") {
            result.unwrap().validate().unwrap();
            let bad = next.replace("n <= 1", "n + 1");
            assert_eq!(
                check(&bad, "always(fn(s: State) { true })").unwrap_err(),
                "expected `Bool`, found `Int`"
            );
        } else {
            assert_eq!(result.unwrap_err(), "unsupported action match guards");
        }
    }
}

#[test]
fn first_class_closure_temporaries_are_not_source_bindings() {
    let src = "fn user() -> Int { let f = fn(_: Int) -> Int { __arg_0 }; f(1) }";
    let error = with_declarations(src).unwrap_err();
    assert_eq!(error, "there's no __arg_0 here");
    with_declarations("fn user() -> Int { let f = fn(__arg_0: Int) -> Int { __arg_0 }; f(1) }")
        .unwrap();
}
