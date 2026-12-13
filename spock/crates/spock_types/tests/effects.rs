//! User-defined effects (F0014 §1): an interface's handler is bound per model, and the front
//! end's opacity, linearity and commit checks hold of the file before any handler is put in.

use spock_types::load;

const BASE: &str = "
type Node = 0..3;
type Sent = | Delivered | Lost;

trait Net {
    action new() -> Self;
    action send(self, to: Node) -> (Self, Sent);
}

struct Bag { flight: Set<Node> }

impl Net for Bag {
    action new() -> Bag { Bag { flight: {} } }
    action send(self, to: Node) -> (Bag, Sent) { (Bag { flight: self.flight | {to} }, Sent::Delivered) }
}

struct State { n: Int, net: any Net }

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

mod handler_selection {
    use super::{INIT, STEP, load, spec};
    use spock_ir::{Program, Type, TypeDefKind, TypeId};

    const FLAG: &str = "
        struct Flag { sent: Bool }
        impl Net for Flag {
            action new() -> Flag { Flag { sent: false } }
            action send(self, to: Node) -> (Flag, Sent) { (Flag { sent: true }, Sent::Delivered) }
        }
    ";

    fn field_type<'a>(p: &'a Program, owner: TypeId, name: &str) -> &'a Type {
        let def = p.def(owner);
        let TypeDefKind::Struct(fields) = &def.kind else { panic!("expected struct {}", def.name) };
        p.ty(fields.iter().find(|f| f.name == name).unwrap().ty)
    }

    #[test]
    fn expanded_names_select_the_concrete_state_and_operations() {
        // Put both implementations before State so either choice lowers successfully.
        let source = spec(INIT, STEP, "", "type Net = any Net;")
            .replace("struct State", &format!("{FLAG}struct State"));
        let models = spock_types::models(&spock_syntax::parse(&source).unwrap());
        assert_eq!(models, ["m[Net=Bag]", "m[Net=Flag]"]);
        for (model, handler) in models.iter().zip(["Bag", "Flag"]) {
            let p = load("effects.spock", &source, Some(model)).unwrap();
            assert_eq!(p.validate(), Ok(()));
            assert_eq!(&p.model.name, model);
            let Type::Def(id) = field_type(&p, p.state, "net") else { panic!("{model}") };
            assert_eq!(p.def(*id).name, handler, "{model}");
            if handler == "Bag" {
                assert!(matches!(field_type(&p, *id, "flight"), Type::Set(_)));
            } else {
                assert_eq!(field_type(&p, *id, "sent"), &Type::Bool);
            }
            let mut ops: Vec<_> = p
                .actions
                .iter()
                .filter_map(|a| {
                    let op = a.op.as_ref()?;
                    Some((a.name.clone(), op.interface.as_str(), op.op.as_str(), op.constructs()))
                })
                .collect();
            ops.sort_unstable();
            assert_eq!(
                ops,
                [
                    (format!("{handler}::new"), "Net", "new", true),
                    (format!("{handler}::send"), "Net", "send", false),
                ],
                "{model}"
            );
        }
    }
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
    assert!(message.contains("trait"), "{message}");
    let message = error(
        INIT,
        "require self.peek(); self",
        "fn peek(self) -> Bool { self.net.flight.len() == 0 }",
    );
    assert!(message.contains("trait"), "{message}");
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

// Pin the walk's refusal at the pattern. A later tuple or name error would also
// reject these steps, but would not establish that the state still has one owner.
#[track_caller]
fn check_binding(step: &str, methods: &str, valid: &str, invalid: &str, message: &str) {
    use spock_syntax::{Diagnostic, Span};

    let source =
        spec(INIT, step, methods, "type Net = Bag;") + "type Reply = | Data { status: Sent };";
    let lo = source.find("PATTERN").unwrap();
    let good = source.replace("PATTERN", valid);
    let program =
        load("effects.spock", &good, Some("m")).unwrap_or_else(|d| panic!("{}\n{good}", d.message));
    assert_eq!(program.validate(), Ok(()));

    let bad = source.replace("PATTERN", invalid);
    let expected = Diagnostic::new(Span::new(lo, lo + invalid.len()), message);
    assert_eq!(load("effects.spock", &bad, Some("m")).unwrap_err(), expected);
}

#[test]
fn a_handler_is_not_dropped() {
    let message = step_error("let (a, s) = self.net.send(1); self");
    assert!(message.contains("dropped"), "{message}");
    let message = step_error("let (a, s) = self.net.send(1); State { ..self, n: 1 }");
    assert!(message.contains("dropped"), "{message}");
    let message = step_error("let (a, s) = self.net.send(1); State { ..self, net: self.net }");
    assert!(message.contains("must get"), "{message}");

    check_binding(
        "let PATTERN = self.net.send(1); State { ..self, net: h }",
        "",
        "(h, result)",
        "(h, result, extra)",
        "bind send's result as `let (h, r) = ..`, naming the Net it returns",
    );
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

/// Fable's rev 2.4 counterexamples: every other name for the state, or for its handler, is
/// refused, so the checks above can't be gone round.
#[test]
fn the_state_has_no_second_name() {
    let other = "action other(self) -> State { self }";
    for (step, fns, says) in [
        // An alias of `self` moves the state: its handler stays opaque, and `self` is used up.
        ("let s = self; require s.net.flight.len() > 0; s", "", "trait"),
        ("let s = self; self", "", "moved to s"),
        // `self` compared, or passed to a function.
        ("require self == self; self", "", "use it only to read a field"),
        ("require peek(self); self", "fn peek(s: State) -> Bool { true }", "parameter's type"),
        // A bound action's state, read through, then the used-up `self`.
        ("let s2 = self.other(); require s2.net.flight == {}; s2", other, "trait"),
        (
            "let s2 = self.other(); let (net, r) = self.net.send(1); State { ..self, net }",
            other,
            "moved to s2",
        ),
        ("let s2 = self.other(); self", other, "moved to s2"),
        ("let s2 = self.other(); State { ..self, n: 1 }", other, "moved to s2"),
        // An action in a value's place.
        ("require self.other().n == 0; self", other, "is an action"),
        // A state built outside the step, or a handler named.
        ("let t = State { ..self, n: 1 }; t", "", "built only as the state"),
        ("require Bag { flight: {} }.flight == {}; self", "", "is a handler"),
        // A carrier or a handler in a written type.
        ("let t: Bag = Bag::new(); self", "", "is a handler"),
        ("require all s: State { s.n == 0 }; self", "", "local's type"),
    ] {
        let message = error(INIT, step, fns);
        assert!(message.contains(says), "{step}\n{message}");
    }
    let message = error("let net = Net::new(); let t = State { n: 0, net }; t", STEP, "");
    assert!(message.contains("built only as the state"), "{message}");

    let pair = "action pair(self) -> (State, Sent) {
        let (h, result) = self.net.send(1);
        (State { ..self, net: h }, result)
    }";
    check_binding(
        "let PATTERN = self.pair(); current",
        pair,
        "(current, result)",
        "(current, result, extra)",
        "bind an action's state to a name: `let s = ..;` or `let (s, r) = ..;`",
    );
    let rebinding = "current holds the state: rebinding it drops its handler";
    check_binding(
        "let current = self; let (fresh, PATTERN) = current.pair(); fresh",
        pair,
        "result",
        "current",
        rebinding,
    );
    check_binding(
        "let (current, result) = self.pair(); match (result, true) { PATTERN => current }",
        pair,
        "(status, flag)",
        "(current, flag)",
        rebinding,
    );
    check_binding(
        "let (current, result) = self.pair();
         let reply = Reply::Data { status: result };
         match reply { PATTERN => current }",
        pair,
        "Reply::Data { status: value }",
        "Reply::Data { status: current }",
        rebinding,
    );
}

#[test]
fn a_bound_state_carries_the_handler_on() {
    let other =
        "action other(self) -> State { let (h, r) = self.net.send(2); State { ..self, net: h } }";
    for step in [
        "let s2 = self.other(); s2",
        "let s2 = self.other(); let (net, r) = s2.net.send(1); State { ..s2, net, n: self.n }",
        "let s2 = self.other(); s2.other()",
    ] {
        let ok = spec(INIT, step, other, "type Net = Bag;");
        load("effects.spock", &ok, None).unwrap_or_else(|d| panic!("{step}\n{}", d.message));
    }
}

/// A type no model reaches is in no behaviour and is not refused (F0014 rev 2.12); the same
/// type, reached through a field of the state, is.
#[test]
fn no_type_holds_the_state() {
    let reach = |s: String, ty: &str| {
        s.replace(
            "struct State { n: Int, net: any Net }",
            &format!("struct State {{ n: Int, net: any Net, o: Set<{ty}> }}"),
        )
    };
    let unused = spec(INIT, STEP, "", "type Net = Bag;")
        .replace("struct State {", "struct Pair { s: State }\nstruct State {");
    load("effects.spock", &unused, None).unwrap_or_else(|d| panic!("{}", d.message));
    let message = load("effects.spock", &reach(unused, "Pair"), None).unwrap_err().message;
    assert!(message.contains("field's type"), "{message}");
    let unused = spec(INIT, STEP, "", "type Net = Bag;")
        .replace("type Node", "type Old = State;\ntype Node");
    let message = load("effects.spock", &reach(unused, "Old"), None).unwrap_err().message;
    assert!(message.contains("an alias"), "{message}");
}

mod reachability {
    use super::{INIT, STEP, load, spec};
    use spock_syntax::{Diagnostic, Span};

    const INTERFACE_ERROR: &str = "a trait's type is only a struct field's type: trait values in sets, \
        maps, sequences, parameters and results aren't supported (F0014 rev 1)";

    fn carrier(position: &str) -> String {
        format!(
            "State holds a Net in net, so it can't be {position}: a State is only the state its \
             own actions take as `self` and yield"
        )
    }

    // Only the combination of a forbidden type and a model that reaches it is an error.
    #[track_caller]
    fn check(decls: &str, use_site: &str, ty: &str, message: &str) {
        let source = |items: &str, step: &str| {
            let model =
                spec(INIT, step, "", "type Net = Bag;").replace("trait Net {", "effect Net {");
            format!("{items}\n{model}")
        };
        let step = format!("{use_site} {STEP}");
        for valid in [source(decls, STEP), source(&decls.replacen(ty, "Int", 1), &step)] {
            let program = load("effects.spock", &valid, Some("m"))
                .unwrap_or_else(|d| panic!("{}\n{valid}", d.message));
            assert_eq!(program.validate(), Ok(()));
            let mut ops: Vec<_> = program
                .actions
                .iter()
                .filter_map(|a| a.op.as_ref())
                .map(|op| (op.interface.as_str(), op.op.as_str(), op.constructs()))
                .collect();
            ops.sort_unstable();
            assert_eq!(ops, [("Net", "new", true), ("Net", "send", false)]);
        }
        // A later check may also reject the program. Pin the offending type itself.
        let lo = decls.find(ty).unwrap();
        let expected = Diagnostic::new(Span::new(lo, lo + ty.len()), message);
        let err = load("effects.spock", &source(decls, &step), Some("m")).unwrap_err();
        assert_eq!(err, expected);
    }

    #[test]
    fn struct_field_containing_an_interface() {
        check(
            "struct Cache { entries: Set<any Net> }",
            "let c = Cache { entries: {} }; require c.entries.len() == 0;",
            "any Net",
            INTERFACE_ERROR,
        );
    }

    #[test]
    fn free_function_returning_interfaces() {
        check(
            "fn nets() -> Set<any Net> { {} }",
            "require nets().len() == 0;",
            "any Net",
            INTERFACE_ERROR,
        );
    }

    #[test]
    fn free_function_returning_carriers() {
        check(
            "fn states() -> Set<State> { {} }",
            "require states().len() == 0;",
            "State",
            &carrier("a result type"),
        );
    }

    #[test]
    fn constant_containing_carriers() {
        check(
            "const STATES: Set<State> = {};",
            "require STATES.len() == 0;",
            "State",
            &carrier("a constant's type"),
        );
    }

    // Dependencies precede their users so a single pass from the model cannot reach them.
    #[test]
    fn carrier_alias_reached_through_a_variant_payload() {
        check(
            "type Hidden = State; type Wrapper = | Empty | Full(Hidden);",
            "require Wrapper::Empty == Wrapper::Empty;",
            "State",
            &carrier("an alias"),
        );
    }

    #[test]
    fn carrier_reached_through_a_constant_initializer() {
        check(
            "const STATES: Set<State> = {}; const COUNT: Int = STATES.len();",
            "require COUNT == 0;",
            "State",
            &carrier("a constant's type"),
        );
    }

    #[test]
    fn carrier_reached_through_a_free_function_body() {
        check(
            "const STATES: Set<State> = {}; fn ready() -> Bool { STATES.len() == 0 }",
            "require ready();",
            "State",
            &carrier("a constant's type"),
        );
    }
}

/// Two fields of one interface load (F0014 rev 2.16), and each instance goes back only into
/// its own field.
#[test]
fn several_fields_of_one_interface() {
    let source = spec(
        "let a = Net::new(); let b = Net::new(); State { n: 0, net: a, two: b }",
        STEP,
        "",
        "type Net = Bag;",
    )
    .replace("struct State { n: Int, net: any Net }", "struct State { n: Int, net: any Net, two: any Net }");
    load("effects.spock", &source, None).unwrap_or_else(|d| panic!("{}", d.message));
    let swapped = source.replace("net: a, two: b", "net: b, two: a");
    assert_ne!(swapped, source);
    load("effects.spock", &swapped, None).expect("two fresh instances, either order in a literal");
}

#[test]
fn no_second_state_by_path_and_derived_fields_close_over_their_calls() {
    for step in ["let s = State::init(); require s.n == 0; self", "State::init()"] {
        let message = step_error(step);
        assert!(message.contains("is an action of State"), "{step}\n{message}");
    }
    let source = spec(
        INIT,
        "require self.cnt > 0; self",
        "fn peek(self) -> Int { self.net.flight.len() }",
        "type Net = Bag;",
    )
    .replace(
        "struct State { n: Int, net: any Net }",
        "struct State { n: Int, net: any Net, cnt: Int = self.peek() }",
    );
    let message = load("effects.spock", &source, None).unwrap_err().message;
    assert!(message.contains("trait"), "{message}");
    let message =
        step_error("let (a, s) = self.net.send(1); any k: 5..3 { State { ..self, net: a, n: k } }");
    assert!(message.contains("range that may be empty"), "{message}");
}

/// `trait` and `effect` (F0014 rev 2.19): an effect written either way lowers to the same
/// program. The rename keeps every byte offset (one newline fewer before the longer word), so
/// the programs compare whole, spans included.
#[test]
fn an_effect_lowers_the_same_written_trait_or_effect() {
    let written_trait = spec(INIT, STEP, "", "type Net = Bag;");
    let written_effect = written_trait.replacen("\n\ntrait Net {", "\neffect Net {", 1);
    assert_ne!(written_trait, written_effect);
    assert_eq!(written_trait.len(), written_effect.len());
    let a = load("effects.spock", &written_trait, None).unwrap_or_else(|d| panic!("{}", d.message));
    let b =
        load("effects.spock", &written_effect, None).unwrap_or_else(|d| panic!("{}", d.message));
    assert_eq!(format!("{a:?}"), format!("{b:?}"));
}

#[test]
fn an_effect_has_no_laws_and_is_never_pure() {
    let lawful = spec(INIT, STEP, "", "type Net = Bag;").replacen(
        "trait Net {",
        "effect Net {\n    law always(a: Self) { true }",
        1,
    );
    let message = load("effects.spock", &lawful, None).unwrap_err().message;
    assert_eq!(message, "Net is an effect, which has no laws: a trait of `fn`s and laws is `trait Net`");
    // Members a pure trait would have are an effect's operations, and refused as such.
    let pure_shape = "effect Clock { fn tick(self) -> Self; }\nconst N: Int = 1;";
    let message = load("effects.spock", pure_shape, None).unwrap_err().message;
    assert!(message.contains("is an operation of Clock"), "{message}");
}

#[test]
fn spell_effects_rewrites_effects_and_keeps_pure_traits() {
    let source = "trait Crdt { fn merge(self, o: Self) -> Self; }\n\
                  trait Net { action new() -> Self; }\n\
                  effect Log { action new() -> Self; }\n\
                  const trait_count: Int = 2;\n";
    assert_eq!(
        spock_types::spell_effects(source).unwrap(),
        "trait Crdt { fn merge(self, o: Self) -> Self; }\n\
         effect Net { action new() -> Self; }\n\
         effect Log { action new() -> Self; }\n\
         const trait_count: Int = 2;\n"
    );
    let file = spock_syntax::parse(source).unwrap();
    let named: Vec<&str> =
        spock_types::effects_written_trait(&file).map(|t| t.name.text.as_str()).collect();
    assert_eq!(named, ["Net"]);
}
