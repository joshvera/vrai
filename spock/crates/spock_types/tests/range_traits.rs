//! The exact model names must round-trip through the public loader.
use spock_types::{load, models};

const SOURCE: &str = "
trait Cell<T> { action new() -> Self; }
struct Bit { v: Bool }
struct Other { v: Bool }
impl Cell<0..3> for Bit { action new() -> Self { Bit { v: false } } }
impl Cell<0..4> for Other { action new() -> Self { Other { v: true } } }
struct S { a: any Cell<0..3> }
impl S {
    action init() -> S { let a = Cell::<0..3>::new(); S { a } }
    action next(self) -> S { self }
}
model m { init = S::init; next = S::next; }";

fn enumerate(source: &str, expected: &[&str], marked: bool) {
    let names = models(&spock_syntax::parse(source).unwrap());
    assert_eq!(names, expected);
    for name in names {
        let program = load("ranges.spock", source, Some(&name)).unwrap();
        assert_eq!(program.model.name, name);
        assert_eq!(program.has_ops(), marked);
    }
}

#[test]
fn plain_expansion_excludes_the_other_range() {
    enumerate(SOURCE, &["m[Cell<0..=2>=Bit]"], false);
    let other = SOURCE.replace("any Cell<0..3>", "any Cell<0..4>").replace("::<0..3>", "::<0..4>");
    enumerate(&other, &["m[Cell<0..=3>=Other]"], false);
}

#[test]
fn enumeration_checks_both_endpoints_and_inclusivity() {
    for keyword in ["trait", "effect"] {
        for rhs in ["0..4", "1..3", "0..=3"] {
            let src = SOURCE
                .replace("trait Cell", &format!("{keyword} Cell"))
                .replace("model m {", &format!("model m {{ type Cell<0..3> = any Cell<{rhs}>;"));
            let err = load("ranges.spock", &src, Some("m")).unwrap_err();
            assert_eq!(
                err.message,
                "enumeration of Cell must name the same interface on both sides"
            );
        }
    }
}

#[test]
fn equivalent_ranges_select_only_matching_implementations() {
    for keyword in ["trait", "effect"] {
        let src = SOURCE
            .replace("trait Cell", &format!("{keyword} Cell"))
            .replace("model m {", "model m { type Cell<0..3> = any Cell<0..=2>;")
            .replace("impl Cell<0..4>", "impl Cell<0..=2>");
        enumerate(&src, &["m[Cell<0..=2>=Bit]", "m[Cell<0..=2>=Other]"], keyword == "effect");
    }
}

#[test]
fn two_ranges_of_one_trait_expand_independently() {
    let src = SOURCE
        .replace("struct S {", "struct S { b: any Cell<0..4>,")
        .replace("S { a }", "let b = Cell::<0..4>::new(); S { a, b }");
    enumerate(&src, &["m[Cell<0..=3>=Other, Cell<0..=2>=Bit]"], false);
}

#[test]
fn expression_bounds_are_not_placeholders() {
    for (first, second) in [
        ("0..N + 1", "0..N + 2"),
        ("0..(match true { true => 3, false => 1 })", "0..(match true { true => 4, false => 1 })"),
        ("0..(if true { 3 } else { 1 })", "0..(if true { 4 } else { 1 })"),
    ] {
        let src =
            format!("const N: Int = 2;\n{SOURCE}").replace("0..3", first).replace("0..4", second);
        let names = models(&spock_syntax::parse(&src).unwrap());
        let [name] = names.as_slice() else {
            panic!("expected only the matching implementation, got {names:?}")
        };
        let program = load("ranges.spock", &src, Some(name)).unwrap();
        assert_eq!(program.model.name, *name);
        let bad = src
            .replace("model m {", &format!("model m {{ type Cell<{first}> = any Cell<{second}>;"));
        assert_eq!(
            load("ranges.spock", &bad, Some("m")).unwrap_err().message,
            "enumeration of Cell must name the same interface on both sides"
        );
    }
}

/// A comma after a comparison must still separate two bindings. Both choices
/// for a are legal, so accepting the name without applying its pin is insufficient.
fn check_bound_bindings(bound: &str) {
    let src = SOURCE
        .replace("struct S {", "struct S { b: any Cell<0..4>,")
        .replace("S { a }", "let b = Cell::<0..4>::new(); S { a, b }")
        .replace("0..4", bound)
        .replace(
            "struct S {",
            "impl Cell<0..3> for Other { action new() -> Self { Other { v: true } } }
             struct S {",
        );
    let names = models(&spock_syntax::parse(&src).unwrap());
    assert_eq!(names.len(), 2);
    let (first, _) = names[0].rsplit_once(", Cell<0..=2>=").unwrap();
    for (name, expected) in names.iter().zip(["Bit", "Other"]) {
        assert_eq!(name, &format!("{first}, Cell<0..=2>={expected}]"));
        let program = load("ranges.spock", &src, Some(name)).unwrap();
        assert_eq!(&program.model.name, name);
        let spock_ir::TypeDefKind::Struct(fields) = &program.def(program.state).kind else {
            panic!("expected struct S")
        };
        let types: Vec<_> = fields
            .iter()
            .map(|field| {
                let spock_ir::Type::Def(id) = program.ty(field.ty) else {
                    panic!("expected a concrete struct for {}", field.name)
                };
                (field.name.as_str(), program.def(*id).name.as_str())
            })
            .collect();
        assert_eq!(types, [("b", "Other"), ("a", expected)]);
    }
}

#[test]
fn less_than_in_bound_preserves_following_binding() {
    check_bound_bindings("0..(if 1 < 2 { 4 } else { 1 })");
}

#[test]
fn greater_than_in_bound_preserves_following_binding() {
    check_bound_bindings("0..(if 2 > 1 { 4 } else { 1 })");
}

#[test]
fn nested_match_separators_in_bound_preserve_following_binding() {
    check_bound_bindings("0..(if 1 < 2 { match true { true => 4, false => 1 } } else { 1 })");
}

#[test]
fn matching_an_opaque_cell_cannot_reveal_its_fields() {
    for step in [
        "require match self.a { Bit { v } => v }; self",
        "require match self { S { a: Bit { v } } => v }; self",
        "require match (self.a, true) { (Bit { v }, _) => v }; self",
        "require match self.a { cell => cell.v }; self",
        "require match self { S { a } => a.v }; self",
        "require let Bit { v } = self.a; require v; self",
        "match self.a { Bit { v } => { require v; self } }",
    ] {
        let error = check_step(step).expect_err(step);
        assert!(error.contains("opaque"), "{step}: {error}");
    }
}

fn check_step(step: &str) -> Result<(), String> {
    let src = SOURCE.replace(
        "action next(self) -> S { self }",
        &format!("action next(self) -> S {{ {step} }}"),
    );
    load("ranges.spock", &src, Some("m[Cell<0..=2>=Bit]"))
        .map(|_| ())
        .map_err(|error| error.message)
}

fn rejects_private_pattern(step: &str) {
    let error = check_step(step).expect_err(step);
    assert!(error.contains("is opaque; its fields cannot be matched"), "{step}: {error}");
}

#[test]
fn opaque_cells_survive_block_bodies() {
    rejects_private_pattern("require match { let dummy = true; self.a } { Bit { v } => v }; self");
    rejects_private_pattern(
        "require match { let x = self.a; { let y = x; y } } { Bit { v } => v }; self",
    );
}

#[test]
fn opacity_in_either_if_branch_prevents_destructuring() {
    for expr in [
        "if true { Bit { v: false } } else { self.a }",
        "if true { self.a } else { Bit { v: false } }",
    ] {
        rejects_private_pattern(&format!("require match ({expr}) {{ Bit {{ v }} => v }}; self"));
    }
}

#[test]
fn opacity_in_any_match_arm_prevents_destructuring() {
    for expr in [
        "match true { true => Bit { v: false }, false => self.a }",
        "match true { true => self.a, false => Bit { v: false } }",
    ] {
        rejects_private_pattern(&format!("require match ({expr}) {{ Bit {{ v }} => v }}; self"));
    }
}

fn load_single(src: &str) -> Result<(), String> {
    let names = models(&spock_syntax::parse(src).unwrap());
    assert_eq!(names.len(), 1);
    load("ranges.spock", src, Some(&names[0])).map(|_| ()).map_err(|e| e.message)
}

fn two_interfaces(step: &str) -> Result<(), String> {
    let src = with_methods()
        .replace("struct S {", "struct S { b: any Cell<0..4>,")
        .replace("S { a }", "let b = Cell::<0..4>::new(); S { a, b }")
        .replace("for Other {", "for Bit {")
        .replace("Other { v: true }", "Bit { v: true }")
        .replace("next(self) -> S { self }", &format!("next(self) -> S {{ {step} }}"));
    load_single(&src)
}

#[test]
fn different_interfaces_can_be_discarded_but_not_inspected_or_used() {
    for expr in [
        "if true { self.a } else { self.b }",
        "if true { self.b } else { self.a }",
        "match true { true => self.b, false => self.a }",
    ] {
        two_interfaces(&format!("require match ({expr}) {{ _ => true }}; self")).unwrap();
        let error = two_interfaces(&format!("require match ({expr}) {{ cell => cell.v }}; self"))
            .unwrap_err();
        assert!(error.contains("opaque") && error.contains("cannot be read"), "{error}");
        let error = two_interfaces(&format!("require ({expr}).read(); self")).unwrap_err();
        assert!(error.contains("no definite opaque interface"), "{error}");
    }
}

fn init(body: &str) -> Result<(), String> {
    let src = SOURCE
        .replace("struct S {", "struct S { b: any Cell<0..3>,")
        .replace("let a = Cell::<0..3>::new(); S { a }", body);
    load_single(&src)
}

#[test]
fn one_cell_cannot_fill_two_opaque_fields() {
    for expr in [
        "if true { (a, Bit { v: true }) } else { (Bit { v: true }, a) }",
        "if true { (Bit { v: true }, a) } else { (a, Bit { v: true }) }",
        "match true { true => (a, Bit { v: true }), false => (Bit { v: true }, a) }",
    ] {
        for fields in ["a: x, b: y", "a: y, b: x"] {
            let error = init(&format!(
                "let a = Cell::<0..3>::new(); let (x, y) = {expr}; S {{ {fields} }}"
            ))
            .unwrap_err();
            assert!(error.contains("field `a` expects `any Cell<0..=2>`"), "{expr}: {error}");
        }
    }
}

#[test]
fn nested_public_branches_in_either_order_preclude_opaque_storage() {
    for expr in [
        "if true { (a, (true, Bit { v: false })) } else { (Bit { v: true }, (true, a)) }",
        "match true { true => (Bit { v: false }, (true, a)), false => (a, (true, Bit { v: false })) }",
        "if true { (a, (true, Bit { v: false })) } else { if false { (a, (true, Bit { v: false })) } else { (Bit { v: true }, (true, a)) } }",
    ] {
        let error = init(&format!(
            "let a = Cell::<0..3>::new();
            let pair = {expr}; let (x, (_, y)) = pair; S {{ b: y, a: x }}"
        ))
        .unwrap_err();
        assert!(error.contains("field `b` expects `any Cell<0..=2>`"), "{expr}: {error}");
    }
}

#[test]
fn guarded_storage_checks_the_hit_as_well_as_the_fallback() {
    let body = "let x = match true { true if true => Bit { v: true }, _ => self.a };
                let state = S { a: x }; true";
    let error = query(body).unwrap_err();
    assert!(error.contains("field `a` expects `any Cell<0..=2>` on every path"), "{error}");
    query(&body.replace("Bit { v: true }", "self.a")).unwrap();
}

#[test]
fn same_interface_on_all_paths_supports_storage() {
    for expr in [
        "if true { (a, b) } else { (b, a) }",
        "match true { true => (b, a), false => (a, b) }",
        "match true { _ => (a, b) }",
    ] {
        init(&format!(
            "let a = Cell::<0..3>::new(); let b = Cell::<0..3>::new();
            let (x, y) = {expr}; S {{ a: x, b: y }}"
        ))
        .unwrap();
    }
}

fn with_methods() -> String {
    SOURCE
        .replace("action new() -> Self;", "action new() -> Self; fn read(&self) -> Bool; action tick(self) -> Self;")
        .replace("action new() -> Self {", "fn read(&self) -> Bool { self.v } action tick(self) -> Self { self } action new() -> Self {")
}

fn dispatch(step: &str) -> Result<(), String> {
    load_single(
        &with_methods()
            .replace("next(self) -> S { self }", &format!("next(self) -> S {{ {step} }}")),
    )
}

fn query(body: &str) -> Result<(), String> {
    load_single(
        &with_methods()
            .replace("impl S {", &format!("impl S {{ fn inspect(&self) -> Bool {{ {body} }}")),
    )
}

#[test]
fn dispatch_requires_a_definite_interface() {
    for expr in [
        "if true { self.a } else { Bit { v: true } }",
        "if true { Bit { v: true } } else { self.a }",
        "match true { true => Bit { v: true }, false => self.a }",
    ] {
        for step in [
            format!("require ({expr}).read(); self"),
            format!("let a = ({expr}).tick(); S {{ a }}"),
            format!("require match ({expr}) {{ x => x.read() }}; self"),
        ] {
            let error = dispatch(&step).expect_err(&step);
            assert!(error.contains("no definite opaque interface"), "{step}: {error}");
        }
    }
}

#[test]
fn a_public_tuple_branch_cannot_grant_dispatch_to_a_private_sibling() {
    for expr in [
        "if true { (self.a, true) } else { (Bit { v: true }, false) }",
        "if true { (Bit { v: true }, false) } else { (self.a, true) }",
        "match 0 { 0 => (self.a, true), 1 => (Bit { v: true }, false), _ => (self.a, false) }",
    ] {
        let step = format!("match ({expr}) {{ (x, _) => x.read() }}");
        let error = query(&step).expect_err(&step);
        assert!(error.contains("no definite opaque interface"), "{step}: {error}");
    }
}

#[test]
fn coercing_a_tuple_sibling_cannot_reveal_a_cell() {
    let step = "let n: Int = 1; let pair = (self.a, n); let converted: (Bit, Nat) = pair;
                match converted { (Bit { v }, _) => v }";
    let error = query(step).expect_err(step);
    assert!(error.contains("is opaque; its fields cannot be matched"), "{error}");
}

#[test]
fn captures_preserve_mixed_and_definite_bindings() {
    let prefix = "let x = if true { self.a } else { Bit { v: true } };";
    let error = query(&format!("{prefix} let f = fn() -> Bool {{ x.v }}; f()")).unwrap_err();
    assert!(error.contains("opaque") && error.contains("cannot be read"), "{error}");
    let error = query(&format!("{prefix} let f = fn() -> Bool {{ x.read() }}; f()")).unwrap_err();
    assert!(error.contains("no definite opaque interface"), "{error}");
    query("let x = self.a; let f = fn() -> Bool { x.read() }; f()").unwrap();
}

#[test]
fn guarded_dispatch_requires_the_same_interface_in_hits_and_fallbacks() {
    for expr in [
        "match true { true if true => self.a, _ => Bit { v: true } }",
        "match true { true if true => Bit { v: true }, _ => self.a }",
    ] {
        let error = query(&format!("({expr}).read()")).unwrap_err();
        assert!(error.contains("no definite opaque interface"), "{expr}: {error}");
    }
}

#[test]
fn a_public_sibling_stays_public_next_to_an_ambiguous_component() {
    query("let x = if true { (self.a, Bit { v: true }) } else { (Bit { v: false }, Bit { v: false }) };
           match x { (_, Bit { v }) => v }").unwrap();
}

#[test]
fn a_receiver_hoisted_before_a_fallible_argument_keeps_its_provenance() {
    let src = with_methods().replace("read(&self)", "read(&self, flag: Bool)").replace(
        "impl S {",
        "impl S { fn inspect(&self, flag: Option<Bool>) -> Option<Bool> {
            Some((if true { self.a } else { Bit { v: false } }).read(flag?))
        }",
    );
    let error = load_single(&src).unwrap_err();
    assert!(error.contains("no definite opaque interface"), "{error}");
    load_single(&src.replace("else { Bit { v: false } }", "else { self.a }")).unwrap();
}

#[test]
fn mixed_values_cannot_be_copied_into_a_concrete_struct() {
    let step = "let cell = if true { self.a } else { Bit { v: false } };
                let copy = Bit { ..cell }; copy.v";
    let error = query(step).unwrap_err();
    assert!(error.contains("opaque") && error.contains("update"), "{error}");
    query("let cell = Bit { v: true }; let copy = Bit { ..cell }; copy.v").unwrap();
}

#[test]
fn mixed_values_cannot_be_rebound_as_concrete_parameters() {
    let step = "let cell = if true { self.a } else { Bit { v: false } };
                let read = fn(x: Bit) -> Bool { x.v }; read(cell)";
    let error = query(step).unwrap_err();
    assert!(error.contains("opaque") && error.contains("argument"), "{error}");
    query("let read = fn(x: Bit) -> Bool { x.v }; read(Bit { v: false })").unwrap();
}

#[test]
fn an_inferred_parameter_cannot_erase_a_mixed_component() {
    let src = SOURCE.replace(
        "impl S {",
        "fn identity<T>(x: T) -> T { x }
        impl S { fn inspect(&self) -> Bool {
            let x = if true { self.a } else { Bit { v: false } };
            identity((true, x)).1.v
        }",
    );
    let error = load_single(&src).unwrap_err();
    if !cfg!(feature = "experimental-upstream") {
        assert_eq!(error, "unsupported generic functions");
        return;
    }
    assert!(error.contains("opaque") && error.contains("argument"), "{error}");
    load_single(&src.replace("self.a } else", "Bit { v: true } } else")).unwrap();
}

#[test]
fn an_option_binding_cannot_expose_a_mixed_value() {
    let step = "let x = if true { self.a } else { Bit { v: false } };
                match Some(x) { Some(cell) => cell.v, None => false }";
    let error = query(step).unwrap_err();
    assert!(error.contains("opaque") && error.contains("argument"), "{error}");
    query(&step.replace("self.a } else", "Bit { v: true } } else")).unwrap();
}

#[test]
fn a_collection_binding_cannot_turn_a_mixed_element_public() {
    let step = "let x = if true { self.a } else { Bit { v: false } };
                let xs = [x]; xs[0].v";
    let error = query(step).unwrap_err();
    assert!(error.contains("opaque") && error.contains("collection"), "{error}");
    query(&step.replace("self.a } else", "Bit { v: true } } else")).unwrap();
}

#[test]
fn a_concrete_return_type_cannot_erase_a_mixed_binding() {
    let src = SOURCE.replace(
        "impl S {",
        "impl S {
        fn cell(&self) -> Bit { if true { self.a } else { Bit { v: false } } }
        fn inspect(&self) -> Bool { self.cell().v }",
    );
    let error = load_single(&src).unwrap_err();
    assert!(error.contains("opaque") && error.contains("return"), "{error}");
    load_single(&src.replace("self.a } else", "Bit { v: true } } else")).unwrap();
}

#[test]
fn definite_cells_do_not_become_concrete_at_untyped_boundaries() {
    for expr in [
        "match Some(x) { Some(cell) => cell.v, None => true }",
        "let f = fn(cell: Bit) -> Bool { cell.v }; f(x)",
        "let cells = [x]; cells[0].v",
    ] {
        let body = format!("let x = if true {{ self.a }} else {{ self.a }}; {expr}");
        let error = query(&body).expect_err(&body);
        assert!(error.contains("opaque"), "{body}: {error}");
        query(&format!("let x = Bit {{ v: true }}; {expr}")).unwrap();
    }
}

#[test]
fn named_bindings_require_matching_interface_provenance() {
    let src = with_methods().replace(
        "impl S {",
        "
        fn inspect(x: Bit) -> Bool { x.v }
        impl S { fn probe(&self) -> Bool { inspect(self.a) }",
    );
    let error = load_single(&src).unwrap_err();
    assert!(error.contains("opaque") && error.contains("argument"), "{error}");
    let typed = src.replace("x: Bit", "x: any Cell<0..3>").replace("x.v", "x.read()");
    load_single(&typed).unwrap();
    let error =
        load_single(&typed.replace("inspect(self.a)", "inspect(Bit { v: true })")).unwrap_err();
    assert!(error.contains("opaque") && error.contains("argument"), "{error}");
    let error = load_single(
        &typed.replace("inspect(self.a)", "inspect(if true { self.a } else { Bit { v: true } })"),
    )
    .unwrap_err();
    assert!(error.contains("opaque") && error.contains("argument"), "{error}");
}

#[test]
fn returning_a_definite_cell_requires_and_preserves_its_interface() {
    let src = with_methods().replace(
        "impl S {",
        "impl S {
        fn cell(&self) -> Bit { self.a }
        fn probe(&self) -> Bool { self.cell().v }",
    );
    let error = load_single(&src).unwrap_err();
    assert!(error.contains("opaque") && error.contains("return"), "{error}");
    let typed = src.replace("-> Bit { self.a", "-> any Cell<0..3> { self.a");
    let error = load_single(&typed).unwrap_err();
    assert!(error.contains("opaque") && error.contains("cannot be read"), "{error}");
    load_single(&typed.replace("cell().v", "cell().read()")).unwrap();
}

#[test]
fn definite_dispatch_survives_conditionals_and_matches() {
    dispatch("require (if true { self.a } else { self.a }).read(); self").unwrap();
    dispatch("let a = (match true { true => self.a, false => self.a }).tick(); S { a }").unwrap();
}

#[test]
fn guard_hits_do_not_expose_opaque_values() {
    for step in [
        "require match (match true { true if true => self.a, _ => Bit { v: true } }) { Bit { v } => v }; self",
        "require match (match true { false if false => Bit { v: true }, true if true => self.a, _ => Bit { v: true } }) { x => x.v }; self",
        "require match (match true { true if true => (true, (self.a, true)), _ => (false, (Bit { v: true }, false)) }) { (_, (Bit { v }, _)) => v }; self",
        "require match (match true { true if true => self.a, true => Bit { v: true }, false => Bit { v: true } }) { Bit { v } => v }; self",
    ] {
        let error = check_step(step).expect_err(step);
        if cfg!(feature = "experimental-upstream") {
            assert!(error.contains("opaque") && error.contains("cannot be"), "{step}: {error}");
        } else {
            assert_eq!(error, "unsupported action match guards");
        }
    }
}

#[test]
fn guarded_results_can_be_discarded_or_used_with_a_definite_interface() {
    for step in [
        "require match (match true { true if true => self.a, _ => Bit { v: true } }) { _ => true }; self",
        "require (match true { true if true => self.a, _ => self.a }).read(); self",
    ] {
        let result = dispatch(step);
        if cfg!(feature = "experimental-upstream") {
            result.unwrap();
        } else {
            assert_eq!(result.unwrap_err(), "unsupported action match guards");
        }
    }
}

// Consume one fresh cell along every branch, leaving the state initializer intact.
fn match_tuple(expr: &str, pattern: &str) -> Result<(), String> {
    let src = SOURCE.replace(
        "let a =",
        &format!(
            "let cell = Cell::<0..3>::new(); require match ({expr}) {{ {pattern} => v }}; let a ="
        ),
    );
    load("ranges.spock", &src, Some("m[Cell<0..=2>=Bit]"))
        .map(|_| ())
        .map_err(|error| error.message)
}

#[test]
fn nested_tuple_opacity_combines_distinct_components_across_branches() {
    let expr = "if true { (cell, (true, Bit { v: false })) } else {
        match true { true => (cell, (true, Bit { v: true })),
                     false => { let x = true; (Bit { v: false }, (x, cell)) } }
    }";
    for pat in ["(_, (_, Bit { v }))", "(Bit { v }, _)"] {
        let error = match_tuple(expr, pat).expect_err(pat);
        assert!(error.contains("is opaque; its fields cannot be matched"), "{pat}: {error}");
    }
}

#[test]
fn public_components_remain_matchable_beside_opaque_cells() {
    let expr = "if true { (cell, Bit { v: true }) } else {
        match true { true => (cell, Bit { v: false }),
                     false => { let x = true; (cell, Bit { v: x }) } }
    }";
    match_tuple(expr, "(_, Bit { v })").unwrap();
}

#[test]
fn a_trait_method_cannot_silently_drop_its_type_parameters() {
    let src = SOURCE.replacen("action new()", "action new<U>()", 1);
    let error = load("ranges.spock", &src, Some("m[Cell<0..=2>=Bit]")).unwrap_err();
    assert_eq!(error.message, "unsupported generic trait methods");
}

fn reference_query(body: &str) -> Result<(), String> {
    let src = with_methods().replace(
        "impl S {",
        &format!(
            "
        fn project(s: S) -> any Cell<0..3> {{ s.a }}
        fn inspect(x: any Cell<0..3>) -> Bool {{ x.read() }}
        fn concrete(x: Bit) -> Bool {{ x.v }}
        fn make(s: S) -> Bit {{ Bit {{ v: false }} }}
        impl S {{ fn probe(&self) -> Bool {{ {body} }}"
        ),
    );
    load_single(&src)
}

fn assert_opacity(result: Result<(), String>, diagnostic: &str) {
    let message = result.unwrap_err();
    assert!(message.contains("opaque") && message.contains(diagnostic), "{message}");
}

#[test]
fn function_values_preserve_interface_returns() {
    for body in [
        "project(self).v",
        "let f = project; f(self).v",
        "let f = project; match f(self) { Bit { v } => v }",
        "let f = project; let (x, _) = (f(self), true); x.v",
    ] {
        assert_opacity(reference_query(body), "fields cannot be");
    }
}

#[test]
fn function_values_accept_only_the_declared_interface() {
    reference_query("inspect(self.a)").unwrap();
    reference_query("let f = inspect; f(self.a)").unwrap();
    reference_query("let p = project; let f = inspect; f(p(self))").unwrap();
    assert_opacity(reference_query("let f = inspect; f(Bit { v: true })"), "argument");
    assert_opacity(reference_query("let f = concrete; f(self.a)"), "argument");
}

#[test]
fn concrete_and_interface_dispatchers_are_distinct_in_either_order() {
    for bindings in [
        "let f = inspect; let g = concrete; let p = project; let q = make;",
        "let g = concrete; let f = inspect; let q = make; let p = project;",
    ] {
        reference_query(&format!("{bindings} f(p(self)) && g(q(self)) && q(self).v")).unwrap();
        assert_opacity(reference_query(&format!("{bindings} p(self).v")), "fields cannot be");
        assert_opacity(reference_query(&format!("{bindings} f(q(self))")), "argument");
    }
}

#[test]
fn typed_closure_parameters_and_results_preserve_opacity() {
    assert_opacity(
        query("let f = fn(x: any Cell<0..3>) -> Bool { x.v }; true"),
        "fields cannot be",
    );
    query("let f = fn(x: any Cell<0..3>) -> Bool { x.read() }; f(self.a)").unwrap();
    query("let f: fn(any Cell<0..3>) -> Bool = fn(x) { x.read() }; f(self.a)").unwrap();
    assert_opacity(query("let f = fn() -> any Cell<0..3> { self.a }; f().v"), "fields cannot be");
    query("let f = fn() -> any Cell<0..3> { self.a }; f().read()").unwrap();
}

fn action_result(declaration: &str, init: &str) -> Result<(), String> {
    let src = with_methods()
        .replace("impl S {", &format!("{declaration} impl S {{"))
        .replace("let a = Cell::<0..3>::new(); S { a }", init);
    load_single(&src)
}

#[test]
fn action_yields_cannot_expose_a_cell_as_concrete() {
    let init = "let a = Cell::<0..3>::new(); let bit = reveal(a);
                require bit.v; let a = Cell::<0..3>::new(); S { a }";
    for body in ["x", "if true { x } else { x }", "match true { true => x, false => x }"] {
        let decl = format!("action reveal(x: any Cell<0..3>) -> Bit {{ {body} }}");
        assert_opacity(action_result(&decl, init), "return");
    }
}

#[test]
fn ordinary_actions_preserve_declared_results_through_tail_calls() {
    let decl = "action pass(x: any Cell<0..3>) -> any Cell<0..3> { x }
                action relay(x: any Cell<0..3>) -> any Cell<0..3> { pass(x) }";
    action_result(
        decl,
        "let a = Cell::<0..3>::new(); let b = relay(a); require b.read(); S { a: b }",
    )
    .unwrap();
    assert_opacity(
        action_result(
            decl,
            "let a = Cell::<0..3>::new(); let b = relay(a);
        require b.v; S { a: b }",
        ),
        "fields cannot be",
    );
    assert_opacity(
        action_result(
            "action fake() -> any Cell<0..3> { Bit { v: true } }",
            "let a = fake(); S { a }",
        ),
        "return",
    );
    action_result(
        "action pass(x: Bit) -> Bit { x }",
        "let bit = pass(Bit { v: true });
        require bit.v; let a = Cell::<0..3>::new(); S { a }",
    )
    .unwrap();
}

#[test]
fn inline_callbacks_cannot_smuggle_an_interface_into_an_option() {
    for body in [
        "match Some(true).map(fn(x: Bool) { self.a }) { Some(cell) => cell.v, None => false }",
        "match Some(true).map(fn(x: Bool) { (x, (self.a, true)) }) { Some((_, (cell, _))) => cell.v, None => false }",
        "match Some(true).map(fn(x: Bool) { if x { self.a } else { Bit { v: true } } }) { Some(cell) => cell.v, None => false }",
    ] {
        assert_opacity(query(body), "callback");
    }
    query("match Some(true).map(fn(x: Bool) { Bit { v: x } }) { Some(cell) => cell.v, None => false }").unwrap();
}

#[test]
fn named_and_generated_callbacks_enforce_the_same_boundary() {
    for body in [
        "match Some(self).map(project) { Some(cell) => cell.v, None => false }",
        "let f = project; [self].map(f)[0].v",
        "let f = inspect; [Bit { v: true }].map(f)[0]",
        "Some(Bit { v: true }).map(inspect).unwrap_or(false)",
    ] {
        assert_opacity(reference_query(body), "callback");
    }
    reference_query("[Bit { v: true }].map(concrete)[0]").unwrap();
    reference_query("let f = make; Some(self).map(f).unwrap_or(Bit { v: false }).v").unwrap();
}

#[test]
fn map_lookup_cannot_compare_opaque_keys() {
    let map = "let yes = Bit { v: true }; let no = Bit { v: false };
               let lookup = { yes -> true, no -> false };";
    for key in ["self.a", "if true { yes } else { self.a }"] {
        assert_opacity(query(&format!("{map} lookup[{key}]")), "compared");
    }
    assert_opacity(
        query(
            "let lookup = { (true, Bit { v: true }) -> true };
        lookup[(true, self.a)]",
        ),
        "compared",
    );
    query(&format!("{map} lookup[yes]")).unwrap();
}

#[test]
fn membership_cannot_compare_opaque_elements() {
    assert_opacity(query("self.a in {Bit { v: true }}"), "compared");
    query("Bit { v: true } in {Bit { v: true }}").unwrap();
}

#[test]
fn declared_callback_types_and_nested_calls_preserve_interfaces() {
    let src = with_methods().replace(
        "impl S {",
        "
        fn project(s: S) -> any Cell<0..3> { s.a }
        fn inspect(x: any Cell<0..3>) -> Bool { x.read() }
        fn use_cell(s: S, p: fn(S) -> any Cell<0..3>, f: fn(any Cell<0..3>) -> Bool) -> Bool {
            f(p(s))
        }
        impl S { fn probe(&self) -> Bool { use_cell(self, project, inspect) }",
    );
    load_single(&src).unwrap();
    load_single(&src.replace("project, inspect", "fn(s) { s.a }, fn(x) { x.read() }")).unwrap();
    assert_opacity(load_single(&src.replace("f(p(s))", "p(s).v")), "fields cannot be");
    for body in [
        "let f: fn(S) -> Bit = project; f(self).v",
        "let f: fn(Bit) -> Bool = inspect; f(Bit { v: false })",
        "let f = if true { project } else { make }; f(self).v",
        "let f = if true { make } else { project }; f(self).v",
    ] {
        let error = reference_query(body).unwrap_err();
        assert!(error.contains("expected"), "{error}");
    }
}

#[test]
fn generic_callback_inference_preserves_declared_interfaces() {
    let src = with_methods().replace(
        "impl S {",
        "
        fn apply<T>(x: any Cell<0..3>, f: fn(any Cell<0..3>) -> T) -> T { f(x) }
        impl S { fn probe(&self) -> Bool { apply(self.a, fn(x) { x.v }) }",
    );
    if !cfg!(feature = "experimental-upstream") {
        assert_eq!(load_single(&src).unwrap_err(), "unsupported generic functions");
        return;
    }
    assert_opacity(load_single(&src), "fields cannot be");
    load_single(&src.replace("x.v", "x.read()")).unwrap();
}

#[test]
fn action_result_provenance_is_per_component() {
    let decl = "action pair(x: any Cell<0..3>) -> (any Cell<0..3>, Bit) {
                    (x, Bit { v: false })
                }";
    let init = "let a = Cell::<0..3>::new(); let (cell, bit) = pair(a);
                require cell.read() && bit.v; S { a: cell }";
    assert_opacity(action_result(decl, &init.replace("cell.read()", "cell.v")), "fields cannot be");
    action_result(decl, init).unwrap();
    assert_opacity(
        action_result(&decl.replace("(any Cell<0..3>, Bit)", "(Bit, Bit)"), init),
        "return",
    );
}

#[test]
fn generated_callback_inputs_are_concrete_but_captures_keep_their_interfaces() {
    assert_opacity(
        query("Some(Bit { v: false }).map(fn(x: any Cell<0..3>) { x.v }).unwrap_or(false)"),
        "callback",
    );
    assert_opacity(query("[true].fold(self.a, fn(cell, x) { cell }).v"), "accumulator");
    query("[true].fold(Bit { v: true }, fn(cell, x) { cell }).v").unwrap();
    query("Some(true).map(fn(x) { self.a.read() }).unwrap_or(false)").unwrap();
    assert_opacity(
        query("true in {true}.map(fn(x) { self.a }).map(fn(cell) { cell.v })"),
        "callback",
    );
    assert_opacity(query("{true -> true}.map_values(fn(x) { self.a })[true].v"), "callback");
}

#[test]
fn lookup_like_operations_preserve_the_comparison_boundary() {
    let prefix = "let bit = Bit { v: true }; let edges = {(bit, bit)};";
    assert_opacity(query(&format!("{prefix} bit in edges.reachable(self.a)")), "compared");
    query(&format!("{prefix} bit in edges.reachable(bit)")).unwrap();
    for method in
        ["contains_key(self.a)", "remove(self.a).is_empty()", "update(self.a, false)[bit]"]
    {
        let src = format!("{prefix} let m = {{bit -> true}}; m.{method}");
        assert_opacity(query(&src), "argument");
        query(&src.replace("self.a", "bit")).unwrap();
    }
}

#[test]
fn action_target_equality_cannot_probe_interface_values() {
    assert_opacity(query("steps_to(self.a.tick(), Bit { v: true })"), "compared");
    assert_opacity(query("steps_to(self.a.tick(), self.a)"), "compared");
    query("steps_to(self.next(), self)").unwrap();
}

#[test]
fn generated_try_success_locals_retain_the_interface_on_each_path() {
    let src = with_methods().replace(
        "impl S {",
        "
        impl S { fn probe(&self, flag: Option<Bool>) -> Option<Bool> {
            let cell = if flag? { self.a } else { self.a }; Some(cell.v)
        }",
    );
    assert_opacity(load_single(&src), "fields cannot be");
    let valid = src.replace("cell.v", "cell.read()");
    load_single(&valid).unwrap();
    assert_opacity(
        load_single(&valid.replace("else { self.a }", "else { Bit { v: true } }")),
        "no definite",
    );
    load_single(&src.replace("self.a", "Bit { v: true }")).unwrap();
}

#[test]
fn concrete_trait_method_aliases_use_the_implementation_signature() {
    let src = with_methods()
        .replace("trait Cell<T> {", "trait Cell<T> { fn seen(&self, other: any Cell<0..3>) -> Bool;")
        .replace("fn read(&self) -> Bool {", "fn seen(&self, other: any Cell<0..3>) -> Bool { other.read() } fn read(&self) -> Bool {")
        .replace("impl S {", "impl S { fn probe(&self) -> Bool { let b = Bit { v: false }; b.seen(self.a) }");
    load_single(&src).unwrap();
    assert_opacity(load_single(&src.replace("b.seen(self.a)", "b.seen(b)")), "argument");
}

#[test]
fn model_state_cannot_turn_an_interface_result_into_a_concrete_receiver() {
    let src = with_methods().replace(
        "model m { init = S::init; next = S::next; }",
        "
        action initial() -> any Cell<0..3> { Cell::<0..3>::new() }
        action advance(x: Bit) -> Bit { require x.v; x }
        model m { init = initial; next = advance; }",
    );
    assert_opacity(load_single(&src), "state");
    load_single(
        &src.replace("-> any Cell<0..3> { Cell::<0..3>::new() }", "-> Bit { Bit { v: true } }"),
    )
    .unwrap();
}

#[test]
fn generated_state_calls_require_concrete_inputs() {
    for setting in ["invariants = [probe];", "properties = [check];"] {
        let src = with_methods().replace(
            "model m { init = S::init; next = S::next; }",
            &format!(
                "
            action initial() -> Bit {{ Bit {{ v: true }} }}
            action advance(x: Bit) -> Bit {{ x }}
            fn probe(x: any Cell<0..3>) -> Bool {{ x.read() }}
            fn check() -> Temporal {{ always(fn(x: any Cell<0..3>) {{ x.v }}) }}
            model m {{ init = initial; next = advance; {setting} }}"
            ),
        );
        assert_opacity(load_single(&src), "callback argument");
        load_single(&src.replace("x: any Cell<0..3>", "x: Bit").replace("x.read()", "x.v"))
            .unwrap();
    }
}

fn echo_model(result: &str, body: &str) -> String {
    with_methods()
        .replace("trait Cell<T> {", "trait Cell<T> { fn echo(&self) -> Self;")
        .replace(
            "impl Cell<0..3> for Bit {",
            &format!("impl Cell<0..3> for Bit {{ fn echo(&self) -> {result} {{ self }}"),
        )
        .replace(
            "impl Cell<0..4> for Other {",
            "impl Cell<0..4> for Other { fn echo(&self) -> Self { self }",
        )
        .replace("impl S {", &format!("impl S {{ fn probe(&self) -> Bool {{ {body} }}"))
}

#[test]
fn trait_declaration_controls_the_result_even_for_a_concrete_impl_spelling() {
    for spelling in ["Bit", "Self"] {
        assert_opacity(
            load_single(&echo_model(spelling, "self.a.echo().v")),
            "fields cannot be read",
        );
        load_single(&echo_model(spelling, "self.a.echo().read()")).unwrap();
    }
}

#[test]
fn nested_trait_results_preserve_only_the_declared_components() {
    let src = echo_model("Bit", "let (_, (cell, _)) = self.a.echo(); cell.v")
        .replace("echo(&self) -> Self;", "echo(&self) -> (Bool, (Self, Bit));")
        .replace(
            "echo(&self) -> Bit { self }",
            "echo(&self) -> (Bool, (Bit, Bit)) { (true, (self, self)) }",
        )
        .replace(
            "echo(&self) -> Self { self }",
            "echo(&self) -> (Bool, (Self, Bit)) { (true, (self, Bit { v: true })) }",
        );
    assert_opacity(load_single(&src), "fields cannot be read");
    load_single(
        &src.replace("(cell, _)", "(cell, public)").replace("cell.v", "cell.read() && public.v"),
    )
    .unwrap();
}

fn random_model(outcome: &str) -> String {
    with_methods().replace(
        "impl S {",
        &format!(
            "
        action reveal(x: any Cell<0..3>) -> Bit {{ random i in {{true}} {{ {outcome} }} }}
        impl S {{ fn probe(&self) -> Bool {{ steps_to(reveal(self.a), Bit {{ v: true }}) }}"
        ),
    )
}

#[test]
fn random_outcomes_obey_the_same_action_return_check_as_yields() {
    for outcome in ["x", "let y = x; y", "if i { Bit { v: true } } else { x }"] {
        assert_opacity(load_single(&random_model(outcome)), "action return value");
    }
    let concrete = random_model("x")
        .replace("reveal(x: any Cell<0..3>)", "reveal(x: Bit)")
        .replace("reveal(self.a)", "reveal(Bit { v: false })");
    load_single(&concrete).unwrap();
    let typed = random_model("x")
        .replace("-> Bit { random", "-> any Cell<0..3> { random")
        .replace("steps_to(reveal(self.a), Bit { v: true })", "enabled(reveal(self.a))");
    load_single(&typed).unwrap();
    assert_opacity(
        load_single(&typed.replace("in {true} { x }", "in {true} { Bit { v: i } }")),
        "action return value",
    );
}

fn refinement_model(mapping: &str) -> String {
    with_methods().replace(
        "model m {",
        &format!(
            "
        {mapping}
        action start() -> Bit {{ Bit {{ v: true }} }}
        action advance(x: Bit) -> Bit {{ require x.v; x }}
        spec hi {{ init = start; next = advance; }}
        model m {{ refines = [hi via project];"
        ),
    )
}

#[test]
fn generated_refinement_calls_require_a_concrete_image() {
    let src = refinement_model("fn project(s: S) -> any Cell<0..3> { s.a }");
    assert_opacity(load_single(&src), "refinement");
    load_single(&refinement_model("fn project(s: S) -> Bit { Bit { v: s.a.read() } }")).unwrap();
}

#[test]
fn generated_refinement_calls_cannot_invent_an_interface_input() {
    let src = refinement_model("fn project(s: any Cell<0..3>) -> Bit { Bit { v: s.read() } }")
        .replace("init = S::init; next = S::next;", "init = start; next = advance;");
    assert_opacity(load_single(&src), "callback argument");
    load_single(&src.replace("s: any Cell<0..3>", "s: Bit").replace("s.read()", "s.v")).unwrap();
}

fn collision_model(body: &str) -> String {
    with_methods().replace(
        "impl S {",
        &format!(
            "
        fn __apply_0(s: S) -> any Cell<0..3> {{ s.a }}
        fn inspect(x: any Cell<0..3>) -> Bool {{ x.read() }}
        fn concrete(x: Bit) -> Bool {{ x.v }}
        fn make(s: S) -> Bit {{ Bit {{ v: false }} }}
        impl S {{ fn probe(&self) -> Bool {{ {body} }}"
        ),
    )
}

#[test]
fn a_user_function_cannot_lend_its_interface_to_a_concrete_dispatcher() {
    load_single(&collision_model("let f = make; f(self).v")).unwrap();
    assert_opacity(load_single(&collision_model("let f = make; inspect(f(self))")), "argument");
    load_single(&collision_model("let f = make; concrete(f(self)) && __apply_0(self).read()"))
        .unwrap();
    assert_opacity(
        load_single(&collision_model("let f = __apply_0; f(self).v")),
        "fields cannot be read",
    );
}

#[test]
fn plain_and_instantiated_trait_results_use_the_same_rule() {
    let src = echo_model("Bit", "self.a.echo().v")
        .replace("Cell<T>", "Cell")
        .replace("Cell<0..3>", "Cell")
        .replace("Cell::<0..3>", "Cell")
        .lines()
        .filter(|line| !line.contains("Other"))
        .collect::<Vec<_>>()
        .join("\n");
    assert_opacity(load_single(&src), "fields cannot be read");
    load_single(&src.replace("echo().v", "echo().read()")).unwrap();
}

#[test]
fn explicit_trait_parameters_and_results_must_agree_even_when_ir_types_match() {
    let src = echo_model("Bit", "true")
        .replace("echo(&self) -> Self;", "echo(&self, x: any Cell<0..3>) -> any Cell<0..3>;")
        .replace(
            "echo(&self) -> Bit { self }",
            "echo(&self, x: any Cell<0..3>) -> any Cell<0..3> { x }",
        )
        .replace(
            "echo(&self) -> Self { self }",
            "echo(&self, x: any Cell<0..3>) -> any Cell<0..3> { x }",
        );
    load_single(&src).unwrap();
    let bad_ret = src.replace("-> any Cell<0..3> { x }", "-> Bit { Bit { v: true } }");
    assert_opacity(load_single(&bad_ret), "trait return");
    let bad_arg = src
        .replace("x: any Cell<0..3>) -> any Cell<0..3> { x }", "x: Bit) -> any Cell<0..3> { x }");
    assert_opacity(load_single(&bad_arg), "trait parameter");
}

#[test]
fn user_and_generated_function_names_are_independent_in_both_directions() {
    let src = collision_model("let f = make; inspect(f(self))");
    assert_opacity(load_single(&src), "argument");
    let reversed = collision_model("let f = project; f(self).v")
        .replace("fn __apply_0(", "fn project(")
        .replace("fn make(", "fn __apply_0(");
    assert_opacity(load_single(&reversed), "fields cannot be read");
    load_single(&reversed.replace("f(self).v", "f(self).read() && __apply_0(self).v")).unwrap();
}

#[test]
fn state_views_cannot_erase_an_explicit_interface() {
    let src = with_methods().replace(
        "model m {",
        "
        fn image(s: S) -> any Cell<0..3> { s.a }
        model m { view = image;",
    );
    assert_opacity(load_single(&src), "state callback result");
    load_single(&src.replace("-> any Cell<0..3> { s.a }", "-> Bool { s.a.read() }")).unwrap();
}

#[test]
fn generated_ranking_calls_cannot_invent_an_interface_input() {
    let src = with_methods().replace(
        "model m { init = S::init; next = S::next; }",
        "
        action start() -> Bit { Bit { v: true } }
        action advance(x: Bit) -> Bit { x }
        fn done(x: Bit) -> Bool { x.v }
        fn live() -> Temporal { eventually(done) }
        fn rank(x: any Cell<0..3>) -> Int { if x.read() { 0 } else { 1 } }
        model m { init = start; next = advance; properties = [live];
                  rankings = [ranking(live, [(rank, none)])]; }",
    );
    assert_opacity(load_single(&src), "callback argument");
    load_single(&src.replace("x: any Cell<0..3>", "x: Bit").replace("x.read()", "x.v")).unwrap();
}

#[test]
fn a_dispatcher_prefix_does_not_exempt_user_functions_from_spec_isolation() {
    let src = with_methods()
        .replace(
            "impl S {",
            "
            spec fn original(s: S) -> Bool { s.a.read() }
            fn __apply_0(s: S) -> Bool { original(s) }
            impl S {",
        )
        .replace("next(self) -> S { self }", "next(self) -> S { require __apply_0(self); self }");
    for name in ["ordinary", "__apply_0"] {
        let renamed = src.replace("__apply_0", name);
        let error = load_single(&renamed).unwrap_err();
        assert!(error.contains("uses a `spec fn`"), "{error}");
        load_single(&renamed.replace("spec fn", "fn")).unwrap();
    }
}

#[test]
fn a_dispatcher_prefix_does_not_hide_ghost_reads() {
    let src = "struct S { #h: Bool, v: Bool }
        fn __apply_0(s: S) -> Bool { s.#h }
        impl S {
            action init() -> S { S { #h: true, v: true } }
            action next(self) -> S { require __apply_0(self); self }
        }
        model m { init = S::init; next = S::next; }";
    if !cfg!(feature = "experimental-ghost-carriers") {
        assert_eq!(load_single(src).unwrap_err(), "unsupported ghost fields");
        return;
    }
    for name in ["ordinary", "__apply_0"] {
        let renamed = src.replace("__apply_0", name);
        let error = load_single(&renamed).unwrap_err();
        assert!(error.contains("cannot depend on a ghost"), "{error}");
        load_single(&renamed.replace("s.#h", "s.v")).unwrap();
    }
}

#[test]
fn stamped_methods_use_the_declared_argument_interface() {
    let src = with_methods().replace(
        "impl S {",
        "
        impl Bool { fn test_cell(self, x: any Cell<0..3>) -> Bool { x.read() } }
        impl S { fn probe(&self) -> Bool { true.test_cell(self.a) }",
    );
    load_single(&src).unwrap();
    assert_opacity(
        load_single(&src.replace("test_cell(self.a)", "test_cell(Bit { v: true })")),
        "argument",
    );
}

#[test]
fn a_log_action_cannot_exchange_opaque_values_as_concrete_lines_or_states() {
    let src = with_methods().replace(
        "model m { init = S::init; next = S::next; }",
        "
        impl Bit {
            action start() -> Bit { Bit { v: true } }
            action advance(self) -> Bit { self }
            action parse(self, line: any Cell<0..3>) -> any Cell<0..3> { line }
        }
        model m { init = Bit::start; next = Bit::advance; log = Bit::parse; }",
    );
    assert_opacity(load_single(&src), "callback argument");
    load_single(&src.replace("line: any Cell<0..3>) -> any Cell<0..3>", "line: Bit) -> Bit"))
        .unwrap();
}

fn competing_cells(body: &str) -> String {
    echo_model("Bit", body).replace("Cell<0..4>", "Cell<0..3>").replace(
        "for Other { fn echo(&self) -> Self { self } fn read(&self) -> Bool { self.v }",
        "for Other { fn echo(&self) -> Self { self } fn read(&self) -> Bool { true }",
    )
}

#[test]
fn self_dispatch_tracks_the_actual_receiver_even_when_another_impl_is_selected() {
    for selected in ["Other", "Bit"] {
        let model = format!("m[Cell<0..=2>={selected}]");
        for (body, owner) in [
            ("let b = Bit { v: false }; b.echo().read()", "Bit"),
            ("self.a.echo().read()", selected),
        ] {
            let src = competing_cells(body);
            let p = load("ranges.spock", &src, Some(&model)).unwrap();
            let probe = p.fns.iter().find(|f| f.name == "S::probe").unwrap();
            let mut methods = Vec::new();
            probe.body.visit(&mut |e| {
                if let spock_ir::ExprKind::Call(id, args) = &e.kind {
                    let target = &p.fns[id.index()];
                    assert_eq!(
                        target.locals[0].ty, args[0].ty,
                        "{model} {body} -> {}",
                        target.name
                    );
                    assert!(target.name.starts_with(&format!("<{owner} as ")), "{}", target.name);
                    methods.push(target.name.rsplit("::").next().unwrap().to_owned());
                }
            });
            methods.sort();
            assert_eq!(methods, ["echo", "read"]);
        }
    }
}

#[test]
fn only_interface_receivers_make_self_results_opaque() {
    for selected in ["Bit", "Other"] {
        let model = format!("m[Cell<0..=2>={selected}]");
        let check = |body| {
            load("ranges.spock", &competing_cells(body), Some(&model))
                .map(|_| ())
                .map_err(|e| e.message)
        };
        check("let b = Bit { v: false }; b.echo().echo().v").unwrap();
        assert_opacity(check("self.a.echo().echo().v"), "fields cannot be read");
        if selected == "Bit" {
            let mixed = "let b = Bit { v: false }; let x = if true { b.echo() } else { self.a.echo() }; x.read()";
            assert!(check(mixed).unwrap_err().contains("opaque"));
        }
    }
}

fn positional_query(decl: &str, call: &str) -> Result<(), String> {
    load_single(&with_methods().replace(
        "impl S {",
        &format!(
            "{decl} impl S {{ fn probe(&self) -> Bool {{ let b = Bit {{ v: false }}; {call} }}"
        ),
    ))
}

#[test]
fn dot_calls_check_the_actual_explicit_parameter_positions() {
    let decl = "impl Bit { fn expose(x: any Cell<0..3>, y: Bit) -> Bool { y.v } }";
    assert_opacity(positional_query(decl, "Bit::expose(b, self.a)"), "argument");
    positional_query(decl, "Bit::expose(self.a, b)").unwrap();
    positional_query(&decl.replace("expose(", "expose(&self, "), "b.expose(self.a, b)").unwrap();
    assert_opacity(positional_query(decl, "b.expose(self.a)"), "argument");
}

#[test]
fn action_dot_calls_check_the_actual_explicit_parameter_positions() {
    let decl = "impl Bit { action expose(x: any Cell<0..3>, y: Bit) -> any Cell<0..3> { require y.v; x } }";
    positional_query(decl, "enabled(Bit::expose(self.a, b))").unwrap();
    assert_opacity(positional_query(decl, "enabled(Bit::expose(b, self.a))"), "argument");
    assert_opacity(positional_query(decl, "enabled(b.expose(self.a))"), "argument");
}

#[test]
fn stamped_dot_calls_check_the_actual_explicit_parameter_positions() {
    let decl = "impl Bool { fn expose(flag: Bool, x: any Cell<0..3>, y: Bit) -> Bool { y.v } }";
    assert_opacity(positional_query(decl, "true.expose(b, self.a)"), "argument");
    positional_query(decl, "true.expose(self.a, b)").unwrap();
}

fn container_result(ret: &str, value: &str, probe: &str) -> String {
    echo_model("Self", probe)
        .replace("echo(&self) -> Self { self }", &format!("echo(&self) -> {ret} {{ {value} }}"))
        .replace("echo(&self) -> Self;", &format!("echo(&self) -> {ret};"))
}

#[test]
fn trait_self_cannot_escape_inside_a_container() {
    let probe = "match self.a.echo() { Some(x) => x.v, None => false }";
    load_single(&container_result("Option<Bool>", "Some(self.v)", &probe.replace("x.v", "x")))
        .unwrap();
    assert_opacity(load_single(&container_result("Option<Self>", "Some(self)", probe)), "Self");
}

#[test]
fn tuple_components_cannot_hide_container_wrapped_self() {
    let src =
        container_result("(Bool, Option<(Self, Bool)>)", "(true, Some((self, false)))", "true");
    assert_opacity(load_single(&src), "Self");
}

fn closure_match(body: &str) -> String {
    format!("fn via(s: S) -> Bool {{ let f = fn(x: S) -> Bool {{ {body} }}; f(s) }}")
}

#[test]
fn collapsed_dispatch_scans_user_match_scrutinees_and_arms_for_spec_calls() {
    for body in [
        "match original(x) { true => true, false => false }",
        "match true { true => original(x), false => false }",
    ] {
        let src = with_methods()
            .replace(
                "impl S {",
                &format!(
                    "spec fn original(s: S) -> Bool {{ s.a.read() }} {} impl S {{",
                    closure_match(body)
                ),
            )
            .replace("next(self) -> S { self }", "next(self) -> S { require via(self); self }");
        load_single(&src.replace("spec fn", "fn")).unwrap();
        let error = load_single(&src).unwrap_err();
        assert!(error.contains("uses a `spec fn`"), "{error}");
    }
}

#[test]
fn collapsed_dispatch_scans_user_match_scrutinees_and_arms_for_ghost_reads() {
    for body in [
        "match x.#h { true => true, false => false }",
        "match true { true => x.#h, false => false }",
    ] {
        let src = format!(
            "struct S {{ #h: Bool, v: Bool }} {}
            impl S {{
                action init() -> S {{ S {{ #h: true, v: true }} }}
                action next(self) -> S {{ require via(self); self }}
            }}
            model m {{ init = S::init; next = S::next; }}",
            closure_match(body)
        );
        if cfg!(feature = "experimental-ghost-carriers") {
            load_single(&src.replace("x.#h", "x.v")).unwrap();
            let error = load_single(&src).unwrap_err();
            assert!(error.contains("cannot depend on a ghost"), "{error}");
        } else {
            assert_eq!(load_single(&src).unwrap_err(), "unsupported ghost fields");
        }
    }
}

#[test]
fn receiverless_trait_constructors_and_concrete_aliases_have_distinct_results() {
    let src = with_methods()
        .replace("action new()", "fn new()")
        .replace("impl S {", "impl S { fn probe(&self) -> Bool { Bit::new().v }");
    load_single(&src).unwrap();
    assert_opacity(
        load_single(&src.replace("Bit::new().v", "Cell::<0..3>::new().v")),
        "fields cannot be read",
    );
    load_single(&src.replace("Bit::new().v", "Cell::<0..3>::new().read()")).unwrap();
}

#[test]
fn a_clean_closure_does_not_inherit_another_arms_spec_calls() {
    let src = with_methods()
        .replace(
            "impl S {",
            "spec fn original(s: S) -> Bool { s.a.read() }
            fn other(s: S) -> Bool { let g = fn(x: S) -> Bool { original(x) }; g(s) }
            fn via(s: S) -> Bool { let f = fn(x: S) -> Bool { x.a.read() }; f(s) }
            impl S {",
        )
        .replace("next(self) -> S { self }", "next(self) -> S { require via(self); self }");
    load_single(&src).unwrap();
    let error = load_single(&src.replace("require via(self)", "require other(self)")).unwrap_err();
    assert!(error.contains("uses a `spec fn`"), "{error}");
}

#[test]
fn concrete_tuple_methods_require_concrete_components() {
    let src = echo_model("Bit", "let p = (self.a.echo(), true); p.expose()").replace(
        "impl S {",
        "type Pair = (Bit, Bool);
             impl Pair { fn expose(self) -> Bool { let (x, _) = self; x.v } }
             impl S {",
    );
    load_single(&src.replace("self.a.echo()", "Bit { v: false }")).unwrap();
    assert_opacity(load_single(&src), "receiver");
    assert_opacity(
        load_single(&src.replace("self.a.echo()", "if true { self.a } else { Bit { v: true } }")),
        "receiver",
    );
}

fn constant_query(decls: &str, body: &str) -> String {
    with_methods()
        .replace("action new()", "fn new()")
        .replace("impl S {", &format!("{decls} impl S {{ fn probe(&self) -> Bool {{ {body} }}"))
}

#[test]
fn constant_initializers_require_the_declared_interface() {
    let src = constant_query("const LEAK: Bit = Cell::<0..3>::new();", "LEAK.v");
    load_single(&constant_query("const LEAK: Bit = Bit::new();", "LEAK.v")).unwrap();
    assert_opacity(load_single(&src), "constant");
    let wrong = constant_query("const CELL: any Cell<0..3> = Bit::new();", "CELL.read()");
    assert_opacity(load_single(&wrong), "constant");
}

#[test]
fn constant_aliases_keep_the_declared_interface() {
    let src = constant_query(
        "const CELL: any Cell<0..3> = Cell::<0..3>::new();
        const ALIAS: any Cell<0..3> = CELL;",
        "ALIAS.v",
    );
    load_single(&src.replace("ALIAS.v", "ALIAS.read()")).unwrap();
    assert_opacity(load_single(&src), "fields cannot be read");
}

#[test]
fn constant_tuple_shapes_are_checked_component_by_component() {
    let src = constant_query(
        "const PAIR: (any Cell<0..3>, Bit) = (Cell::<0..3>::new(), Bit::new());",
        "let (x, y) = PAIR; x.read() && y.v",
    );
    load_single(&src).unwrap();
    assert_opacity(load_single(&src.replace("x.read()", "x.v")), "fields cannot be read");
    assert_opacity(
        load_single(&src.replace("(any Cell<0..3>, Bit)", "(Bit, any Cell<0..3>)")),
        "constant",
    );
}

fn next_guard(decls: &str, guard: &str) -> String {
    with_methods()
        .replace("action new()", "fn new()")
        .replace("impl S {", &format!("{decls} impl S {{"))
        .replace(
            "next(self) -> S { self }",
            &format!("next(self) -> S {{ require {guard}; self }}"),
        )
}

fn spec_constant(guard: &str) -> String {
    next_guard(
        "spec fn original(s: S) -> Bool { s.a.read() }
        const P: fn(S) -> Bool = fn(x: S) -> Bool {
            match original(x) { true => true, false => false }
        };",
        guard,
    )
}

#[test]
fn constant_closures_cannot_smuggle_spec_calls_into_actions() {
    let src = spec_constant("P(self)");
    load_single(&src.replace("spec fn", "fn")).unwrap();
    let msg = load_single(&src).unwrap_err();
    assert!(msg.contains("`spec fn`"), "{msg}");
}

#[test]
fn indirect_spec_dependencies_stay_specific_to_the_closure_constructor() {
    let src = spec_constant("via(self)").replace(
        "impl S {",
        "const CLEAN: fn(S) -> Bool = fn(s: S) -> Bool { s.a.read() };
         const ALIAS: fn(S) -> Bool = P;
         fn via(s: S) -> Bool { ALIAS(s) }
         impl S {",
    );
    load_single(&src.replace("ALIAS(s)", "CLEAN(s)")).unwrap();
    let msg = load_single(&src).unwrap_err();
    assert!(msg.contains("uses a `spec fn`"), "{msg}");
}

fn ghost_constant(guard: &str) -> String {
    format!(
        "struct S {{ #h: Bool, v: Bool }}
        const P: fn(S) -> Bool = fn(x: S) -> Bool {{
            match x.#h {{ true => true, false => false }}
        }};
        impl S {{
            action init() -> S {{ S {{ #h: true, v: true }} }}
            action next(self) -> S {{ require {guard}; self }}
        }}
        model m {{ init = S::init; next = S::next; }}"
    )
}

#[test]
fn ghost_dependencies_follow_constant_closures_and_aliases() {
    let direct = ghost_constant("P(self)");
    let indirect = ghost_constant("via(self)").replace(
        "impl S {",
        "const CLEAN: fn(S) -> Bool = fn(s: S) -> Bool { s.v };
         const ALIAS: fn(S) -> Bool = P;
         fn via(s: S) -> Bool { ALIAS(s) }
         impl S {",
    );
    if cfg!(feature = "experimental-ghost-carriers") {
        load_single(&indirect.replace("ALIAS(s)", "CLEAN(s)")).unwrap();
        for src in [direct, indirect] {
            load_single(&src.replace("x.#h", "x.v")).unwrap();
            let msg = load_single(&src).unwrap_err();
            assert!(msg.contains("cannot depend on a ghost"), "{msg}");
        }
    } else {
        assert_eq!(load_single(&direct).unwrap_err(), "unsupported ghost fields");
    }
}

fn assert_init_only(src: &str) {
    let msg = load_single(src).unwrap_err();
    assert!(msg.contains("only allowed during `init`"), "{msg}");
}

#[test]
fn selected_constructors_are_init_only_through_helpers() {
    let src = next_guard("fn fresh_read() -> Bool { Cell::<0..3>::new().read() }", "fresh_read()");
    load_single(
        &src.replace("require fresh_read(); self", "self")
            .replace("let a =", "require fresh_read(); let a ="),
    )
    .unwrap();
    assert_init_only(&src.replace("require fresh_read()", "require Cell::<0..3>::new().read()"));
    assert_init_only(&src);
}

#[test]
fn selected_constructors_are_init_only_through_constant_results() {
    let src = next_guard(
        "const FRESH: Bool = Cell::<0..3>::new().read();
        const ALIAS: Bool = FRESH;
        fn via() -> Bool { ALIAS }",
        "via()",
    );
    load_single(&src.replace("FRESH: Bool = Cell::<0..3>::new()", "FRESH: Bool = Bit::new()"))
        .unwrap();
    assert_init_only(&src);
}

#[test]
fn init_only_dispatch_is_specific_to_the_selected_closure() {
    let src = next_guard(
        "const F: fn(S) -> Bool = fn(s: S) -> Bool { Cell::<0..3>::new().read() };",
        "F(self)",
    );
    let pair = src.replace(
        "impl S {",
        "const CLEAN: fn(S) -> Bool = fn(s: S) -> Bool { s.a.read() }; impl S {",
    );
    load_single(&pair.replace("require F(self)", "require CLEAN(self)")).unwrap();
    assert_init_only(&src);
    assert_init_only(&pair);
}

#[test]
fn recursive_helpers_propagate_constructor_dependencies_and_terminate() {
    let src = next_guard(
        "fn first(x: Bool) -> Bool { if x { second(false) } else { true } }
        fn second(x: Bool) -> Bool { if x { first(false) } else { Cell::<0..3>::new().read() } }",
        "first(true)",
    );
    load_single(&src.replace("Cell::<0..3>::new().read()", "true")).unwrap();
    assert_init_only(&src);
}

#[test]
fn dependency_scans_preserve_the_constant_cycle_diagnostic() {
    let src = next_guard("const C: Bool = back(); fn back() -> Bool { C }", "C");
    assert_eq!(
        load_single(&src).unwrap_err(),
        "constant C needs itself, through the function back"
    );
}

#[test]
fn model_given_constants_check_the_same_binding_as_inline_values() {
    let src = constant_query("const CELL: Bit;", "CELL.v")
        .replace("model m {", "model m { const CELL = Cell::<0..3>::new();");
    load_single(&src.replace("const CELL = Cell::<0..3>::new()", "const CELL = Bit::new()"))
        .unwrap();
    let typed = src.replace("CELL: Bit", "CELL: any Cell<0..3>");
    load_single(&typed.replace("CELL.v", "CELL.read()")).unwrap();
    assert_opacity(load_single(&src), "constant initializer");
    assert_opacity(load_single(&typed), "fields cannot be read");
}

#[test]
fn named_function_arms_follow_the_target_and_do_not_taint_siblings() {
    let src = next_guard(
        "fn fresh(s: S) -> Bool { Cell::<0..3>::new().read() }
         fn ordinary(s: S) -> Bool { s.a.read() }
         const F: fn(S) -> Bool = fresh;
         const G: fn(S) -> Bool = ordinary;",
        "F(self)",
    );
    load_single(&src.replace("require F(self)", "require G(self)")).unwrap();
    assert_init_only(&src);
}

#[test]
fn recursive_constant_users_distinguish_clean_and_spec_dependencies() {
    let src = spec_constant("first(self, true)").replace(
        "impl S {",
        "fn first(s: S, x: Bool) -> Bool { if x { second(s, false) } else { true } }
         fn second(s: S, x: Bool) -> Bool { if x { first(s, false) } else { P(s) } }
         impl S {",
    );
    load_single(&src.replace("spec fn", "fn")).unwrap();
    let msg = load_single(&src).unwrap_err();
    assert!(msg.contains("uses a `spec fn`"), "{msg}");
}

fn stored_operation(init: &str, guard: &str) -> String {
    next_guard(
        "const F: fn(Bool) -> Bool = fn(x: Bool) -> Bool { Cell::<0..3>::new().read() };
        const CLEAN: fn(Bool) -> Bool = fn(x: Bool) -> Bool { x };",
        guard,
    )
    .replace("struct S { a:", "struct S { op: fn(Bool) -> Bool, a:")
    .replace("S { a }", &format!("S {{ a, op: {init} }}"))
}

#[test]
fn state_dispatch_preserves_init_only_closure_identity() {
    load_single(&stored_operation("CLEAN", "self.op(true)")).unwrap();
    load_single(&stored_operation("F", "self.a.read()")).unwrap();
    assert_init_only(&stored_operation("F", "self.op(true)"));
}

#[test]
fn state_dispatch_distinguishes_sibling_fields_and_reads_through_locals() {
    let src = stored_operation("F", "self.safe(true)")
        .replace("struct S {", "struct S { safe: fn(Bool) -> Bool,")
        .replace("S { a, op:", "S { a, safe: CLEAN, op:");
    load_single(&src).unwrap();
    let bad = src.replace("require self.safe(true)", "let f = self.op; require f(true)");
    assert_init_only(&bad);
}

#[test]
fn state_dispatch_tracks_factory_and_branch_results() {
    let src = stored_operation("make(true)", "self.op(true)").replace(
        "impl S {",
        "fn make(flag: Bool) -> fn(Bool) -> Bool { if flag { CLEAN } else { F } } impl S {",
    );
    load_single(&src.replace("else { F }", "else { CLEAN }")).unwrap();
    assert_init_only(&src);
}

fn bounded_guard(guard: &str) -> String {
    next_guard("spec fn limit() -> Int { 2 } const N: Int = limit(); type R = 0..N;", guard)
}

fn assert_spec_dependency(src: &str) {
    load_single(&src.replace("spec fn", "fn")).unwrap();
    let msg = load_single(src).unwrap_err();
    assert!(msg.contains("`spec fn`"), "{msg}");
}

#[test]
fn typed_domains_follow_range_bounds_even_if_the_binder_is_unused() {
    assert_spec_dependency(&bounded_guard("N > 1"));
    assert_spec_dependency(&bounded_guard("exists i: R { i == 1 }"));
    assert_spec_dependency(&bounded_guard("exists i: R { true }"));
}

#[test]
fn nested_domain_dependencies_reach_actions_through_helpers() {
    let src = bounded_guard("check()").replace(
        "impl S {",
        "struct Wrap { value: R } fn check() -> Bool { exists x: (Bool, Wrap) { true } } impl S {",
    );
    assert_spec_dependency(&src);
}

#[test]
fn typed_action_choices_follow_spec_bounds() {
    let src = bounded_guard("true").replace("require true; self", "any i: R { self }");
    assert_spec_dependency(&src);
}

fn hidden_constant(value: &str, body: &str) -> String {
    constant_query(&format!("type Hidden = any Cell<0..3>; const CELL: Hidden = {value};"), body)
}

#[test]
fn opaque_alias_constants_check_concrete_initializers() {
    let src = hidden_constant("Bit::new()", "CELL.v");
    load_single(&src.replace("any Cell<0..3>;", "Bit;")).unwrap();
    assert_opacity(load_single(&src), "constant initializer");
}

#[test]
fn opaque_alias_constants_keep_selected_results() {
    let src = hidden_constant("Cell::<0..3>::new()", "CELL.read()");
    load_single(&src).unwrap();
    assert_opacity(load_single(&src.replace("CELL.read()", "CELL.v")), "fields cannot be read");
    let chain = src.replace("const CELL: Hidden", "type More = Hidden; const CELL: More");
    load_single(&chain).unwrap();
    assert_opacity(load_single(&chain.replace("CELL.read()", "CELL.v")), "fields cannot be read");
}

#[test]
fn typed_domains_do_not_enumerate_opaque_interfaces() {
    query("exists x: Bit { x.v }").unwrap();
    assert_opacity(query("exists x: any Cell<0..3> { x.v }"), "enumerate");
}

#[test]
fn tuple_and_alias_domains_cannot_erase_opaque_binders() {
    let src = constant_query(
        "type Hidden = any Cell<0..3>;",
        "exists (x, flag): (Hidden, Bool) { x.v && flag }",
    );
    load_single(&src.replace("any Cell<0..3>;", "Bit;")).unwrap();
    assert_opacity(load_single(&src), "enumerate");
}

#[test]
fn state_dispatch_keeps_calls_to_the_same_factory_separate() {
    let src = stored_operation("pass(F)", "self.safe(true)")
        .replace(
            "struct S {",
            "fn pass(f: fn(Bool) -> Bool) -> fn(Bool) -> Bool { f }
            struct S { safe: fn(Bool) -> Bool,",
        )
        .replace("S { a, op:", "S { a, safe: pass(CLEAN), op:");
    load_single(&src).unwrap();
    assert_init_only(&src.replace("self.safe(true)", "self.op(true)"));
}

#[test]
fn state_dispatch_follows_stored_values_across_successors() {
    let src = stored_operation("CLEAN", "self.op(true)")
        .replace("struct S {", "struct S { other: fn(Bool) -> Bool,")
        .replace("S { a, op:", "S { a, other: F, op:")
        .replace(
            "require self.op(true); self",
            "require self.op(true); S { ..self, op: self.other }",
        );
    load_single(&src.replace("op: self.other", "op: self.op")).unwrap();
    assert_init_only(&src);
}

#[test]
fn state_dispatch_checks_the_single_collapsed_arm() {
    let src = stored_operation("F", "self.op(true)")
        .replace("const CLEAN: fn(Bool) -> Bool = fn(x: Bool) -> Bool { x };", "");
    load_single(&src.replace("Cell::<0..3>::new().read()", "x")).unwrap();
    assert_init_only(&src);
}

#[test]
fn typed_domains_follow_init_only_bounds() {
    let src = bounded_guard("exists i: R { true }").replace(
        "spec fn limit() -> Int { 2 }",
        "fn limit() -> Int { if Cell::<0..3>::new().read() { 2 } else { 1 } }",
    );
    load_single(&src.replace("Cell::<0..3>::new().read()", "true")).unwrap();
    assert_init_only(&src);
}

#[test]
fn typed_domains_follow_ghost_bounds() {
    let src = ghost_constant("exists i: R { true }").replace(
        "impl S {",
        "fn limit(s: S) -> Int { if s.#h { 2 } else { 1 } }
        const N: Int = limit(S { #h: true, v: true });
        type R = 0..N; impl S {",
    );
    if cfg!(feature = "experimental-ghost-carriers") {
        load_single(&src.replace("s.#h", "s.v")).unwrap();
        let msg = load_single(&src).unwrap_err();
        assert!(msg.contains("cannot depend on a ghost"), "{msg}");
    } else {
        assert_eq!(load_single(&src).unwrap_err(), "unsupported ghost fields");
    }
}

#[test]
fn aliases_preserve_carrier_fields_and_nested_constant_shapes() {
    let src = with_methods()
        .replace(
            "struct S { a: any Cell<0..3> }",
            "type Hidden = any Cell<0..3>; struct S { a: Hidden }",
        )
        .replace("impl S {", "impl S { fn inspect(&self) -> Bool { self.a.read() }");
    load_single(&src).unwrap();
    assert_opacity(load_single(&src.replace("self.a.read()", "self.a.v")), "fields cannot be read");
    let tuple = constant_query(
        "type Hidden = any Cell<0..3>; type Pair = (Hidden, Bool);
         const TWO: Pair = (Cell::<0..3>::new(), false);",
        "let (c, flag) = TWO; c.read() || flag",
    );
    load_single(&tuple).unwrap();
    assert_opacity(load_single(&tuple.replace("c.read()", "c.v")), "fields cannot be read");
}

fn updated_keys(operation: &str, map: &str) -> String {
    stored_operation(operation, &format!("exists f in {map}.keys() {{ f(true) }}"))
        .replace("impl S {", "const EMPTY: Map<fn(Bool) -> Bool, Bool> = {}; impl S {")
}

#[test]
fn stored_closures_remain_visible_in_updated_map_keys() {
    let map = "EMPTY.update(self.op, true)";
    load_single(&updated_keys("CLEAN", map)).unwrap();
    assert_init_only(&updated_keys("F", map));
}

#[test]
fn nested_updates_preserve_stored_key_identities() {
    let src = updated_keys("F", "OUTER.update(true, EMPTY.update(self.op, true))[true]")
        .replace("impl S {", "const OUTER: Map<Bool, Map<fn(Bool) -> Bool, Bool>> = {}; impl S {");
    load_single(&src.replace("op: F", "op: CLEAN")).unwrap();
    assert_init_only(&src);
}

fn generic_pair(value: &str, body: &str) -> String {
    constant_query(
        &format!(
            "type Hidden<T> = (any Cell<0..3>, T);
        const P: Hidden<Bool> = ({value}, true);"
        ),
        &format!("let (x, flag) = P; {body} && flag"),
    )
}

#[test]
fn generic_alias_constants_check_the_instantiated_interface() {
    let src = generic_pair("Bit::new()", "x.v");
    load_single(&src.replace("any Cell<0..3>, T", "Bit, T")).unwrap();
    assert_opacity(load_single(&src), "constant initializer");
}

#[test]
fn generic_alias_constants_keep_valid_dispatch() {
    let src = generic_pair("Cell::<0..3>::new()", "x.read()");
    load_single(&src).unwrap();
    assert_opacity(load_single(&src.replace("x.read()", "x.v")), "fields cannot be read");
}

#[test]
fn generic_alias_domains_preserve_opaque_components() {
    let src = constant_query(
        "type Hidden<T> = (any Cell<0..3>, T);",
        "exists (x, flag): Hidden<Bool> { x.v && flag }",
    );
    load_single(&src.replace("any Cell<0..3>, T", "Bit, T")).unwrap();
    assert_opacity(load_single(&src), "enumerate");
}

fn alias_carrier(alias: &str, ty: &str) -> String {
    with_methods()
        .replace("impl Cell<0..4>", "impl Cell<0..3>")
        .replace("struct S { a: any Cell<0..3> }", &format!("{alias} struct S {{ a: {ty} }}"))
}

#[test]
fn model_discovery_follows_carrier_aliases_and_loads_each_implementation() {
    let expected = ["m[Cell<0..=2>=Bit]", "m[Cell<0..=2>=Other]"];
    enumerate(&alias_carrier("", "any Cell<0..3>"), &expected, false);
    enumerate(&alias_carrier("type Hidden = any Cell<0..3>;", "Hidden"), &expected, false);
    enumerate(
        &alias_carrier("type Hidden = any Cell<0..3>; type More = Hidden;", "More"),
        &expected,
        false,
    );
}

#[test]
fn generic_carrier_aliases_enumerate_the_substituted_interface() {
    enumerate(
        &alias_carrier("type Hidden<T> = any Cell<T>;", "Hidden<0..3>"),
        &["m[Cell<0..=2>=Bit]", "m[Cell<0..=2>=Other]"],
        false,
    );
}

fn forwarded_operation(helpers: &str) -> String {
    stored_operation("pass(F)", "self.safe(true)")
        .replace("struct S {", &format!("{helpers} struct S {{ safe: fn(Bool) -> Bool,"))
        .replace("S { a, op:", "S { a, safe: pass(CLEAN), op:")
}

#[test]
fn relay_calls_keep_independent_stored_results_separate() {
    let src = forwarded_operation(
        "fn relay(f: fn(Bool) -> Bool) -> fn(Bool) -> Bool { f }
        fn pass(f: fn(Bool) -> Bool) -> fn(Bool) -> Bool { relay(f) }",
    );
    load_single(&src).unwrap();
    assert_init_only(&src.replace("self.safe(true)", "self.op(true)"));
}

#[test]
fn flattened_nested_map_updates_do_not_modify_the_original_keys() {
    let src = updated_keys("F", "OUTER.update(true, OUTER[true].update(self.op, true))[true]")
        .replace(
            "impl S {",
            "const OUTER: Map<Bool, Map<fn(Bool) -> Bool, Bool>> = {true -> EMPTY}; impl S {",
        );
    load_single(&src.replace("op: F", "op: CLEAN")).unwrap();
    let original = src.replace(
        "require exists f in OUTER.update(true, OUTER[true].update(self.op, true))[true].keys()",
        "let changed = OUTER.update(true, OUTER[true].update(self.op, true));
         require exists f in OUTER[true].keys()",
    );
    load_single(&original).unwrap();
    assert_init_only(&src);
}

#[test]
fn repeated_and_recursive_relays_keep_clean_siblings_separate() {
    let src = forwarded_operation(
        "fn bounce(f: fn(Bool) -> Bool, done: Bool) -> fn(Bool) -> Bool {
           if done { f } else { bounce(f, true) }
        }
        fn relay(f: fn(Bool) -> Bool) -> fn(Bool) -> Bool { bounce(f, false) }
        fn pass(f: fn(Bool) -> Bool) -> fn(Bool) -> Bool { relay(f) }",
    );
    load_single(&src).unwrap();
    assert_init_only(&src.replace("self.safe(true)", "self.op(true)"));
}

#[test]
fn opaque_and_public_aliases_can_share_a_concrete_ir_type() {
    let src = constant_query(
        "type Pair<T> = (Bit, T);
        type Hidden<T> = (any Cell<0..3>, T);
        type Chain<T> = Hidden<T>;
        const PRIVATE: Chain<Bool> = (Cell::<0..3>::new(), false);
        const PUBLIC: Pair<Bool> = (Bit::new(), true);",
        "let (x, _) = PRIVATE; let (y, _) = PUBLIC; x.read() && y.v",
    );
    load_single(&src).unwrap();
    assert_opacity(load_single(&src.replace("x.read()", "x.v")), "fields cannot be read");
}

#[test]
fn discovery_respects_pins_and_effect_opt_in_through_aliases() {
    let src = alias_carrier("type Hidden = any Cell<0..3>;", "Hidden");
    enumerate(&src.replace("model m {", "model m { type Cell<0..3> = Bit;"), &["m"], false);
    let effect = src.replace("trait Cell", "effect Cell");
    assert_eq!(models(&spock_syntax::parse(&effect).unwrap()), ["m"]);
    enumerate(
        &effect.replace("model m {", "model m { type Cell<0..3> = any Cell<0..3>;"),
        &["m[Cell<0..=2>=Bit]", "m[Cell<0..=2>=Other]"],
        true,
    );
}

#[test]
fn captured_values_from_initialization_are_distinct_from_later_factory_calls() {
    let src = stored_operation("wrap(F)", "self.op(true)")
        .replace(
            "impl S {",
            "fn wrap(f: fn(Bool) -> Bool) -> fn(Bool) -> Bool {
                fn(x: Bool) -> Bool { f(x) }
            }
            impl S {",
        )
        .replace(
            "require self.op(true); self",
            "require self.a.read(); let clean = wrap(CLEAN); require clean(true); self",
        );
    load_single(&src).unwrap();
    assert_init_only(&src.replace("require clean(true)", "require self.op(true)"));
}

#[test]
fn applied_alias_is_not_a_shadowing_parameter() {
    let src = constant_query(
        "type Hidden<T> = any Cell<T>; type Outer<Hidden> = Hidden<Hidden>;",
        "exists xs: Set<Outer<0..3> > { exists x in xs { x.v } }",
    );
    load_single(&src.replace("type Hidden<T> = any Cell<T>", "type Hidden<T> = Bit")).unwrap();
    load_single(&src.replace("Hidden<Hidden>;", "Hidden;").replace("Outer<0..3>", "Outer<Bit>"))
        .unwrap();
    assert_opacity(load_single(&src), "inside `Set`");
}

fn assert_carrier_type(src: &str, name: &str, implementation: &str, effect: bool) {
    let program = load("ranges.spock", src, Some(name)).unwrap();
    assert_eq!(program.model.name, name);
    assert_eq!(program.has_ops(), effect);
    let spock_ir::TypeDefKind::Struct(fields) = &program.def(program.state).kind else {
        panic!("expected a state struct")
    };
    let field = fields.iter().find(|f| f.name == "a").unwrap();
    let spock_ir::Type::Def(id) = program.ty(field.ty) else {
        panic!("expected a concrete implementation")
    };
    assert_eq!(program.def(*id).name, implementation);
}

#[test]
fn model_bindings_follow_written_generic_arguments() {
    let src = alias_carrier("type R = Bool; type Hidden<T> = any Cell<T>;", "Hidden<R>")
        .replace("0..3", "R");
    let names = models(&spock_syntax::parse(&src).unwrap());
    assert_eq!(names, ["m[Cell<R>=Bit]", "m[Cell<R>=Other]"]);
    for (name, implementation) in names.iter().zip(["Bit", "Other"]) {
        assert_carrier_type(&src, name, implementation, false);
    }
    let pinned = src.replace("model m {", "model m { type Cell<R> = Other;");
    assert_carrier_type(&pinned, "m", "Other", false);
}

fn branching_helpers(depth: usize) -> String {
    let mut helpers = "fn g0(x: Bool) -> Bool { x } ".to_owned();
    for i in 1..=depth {
        let j = i - 1;
        helpers += &format!(
            "fn g{i}(x: Bool) -> Bool {{ if x {{ g{j}(true) }} else {{ g{j}(false) }} }} "
        );
    }
    stored_operation("F", &format!("g{depth}(true)"))
        .replace("impl S {", &format!("{helpers} impl S {{"))
}

fn duplicated_aliases(depth: usize) -> String {
    let mut aliases = "type First<X, Y> = X; type A0<T> = T; ".to_owned();
    for i in 1..=depth {
        aliases += &format!("type A{i}<T> = A{}<First<T, T> >; ", i - 1);
    }
    with_methods()
        .replace("struct S {", &format!("{aliases} struct S {{ ordinary: A{depth}<Bool>,"))
        .replace("S { a }", "S { a, ordinary: false }")
}

#[test]
fn scalar_call_paths_do_not_multiply_stored_closure_contexts() {
    let src = branching_helpers(20);
    load_single(&src).unwrap();
    assert_init_only(&src.replace("g20(true)", "g20(self.op(true))"));
}

#[test]
fn repeated_arguments_in_an_ordinary_alias_preserve_model_selection() {
    let src = duplicated_aliases(20);
    enumerate(&src, &["m[Cell<0..=2>=Bit]"], false);
}

#[test]
fn written_arguments_survive_chained_aliases_and_effect_selection() {
    let src = alias_carrier(
        "type R = Bool; type Hidden<T> = any Cell<T>; type More<X> = Hidden<X>;",
        "More<R>",
    )
    .replace("0..3", "R");
    let effect = src
        .replace("trait Cell", "effect Cell")
        .replace("model m {", "model m { type Cell<R> = any Cell<R>;");
    for (source, marked) in [(&src, false), (&effect, true)] {
        let names = models(&spock_syntax::parse(source).unwrap());
        assert_eq!(names, ["m[Cell<R>=Bit]", "m[Cell<R>=Other]"]);
        for (name, implementation) in names.iter().zip(["Bit", "Other"]) {
            assert_carrier_type(source, name, implementation, marked);
        }
    }
}

fn equivalent_cells() -> String {
    with_methods()
        .replace("0..3", "R")
        .replace("0..4", "Q")
        .replace(
            "struct S { a: any Cell<R> }",
            "type R = Bool; type Q = Bool;
             type Hidden<T> = any Cell<T>;
             struct S { a: Hidden<R>, b: Hidden<Q> }",
        )
        .replace("S { a }", "let b = Cell::<Q>::new(); S { a, b }")
}

fn check_cells(source: &str, model: &str, expected: [(&str, &str); 2]) {
    let p = load("ranges.spock", source, Some(model)).unwrap();
    assert_eq!(p.model.name, model);
    let spock_ir::TypeDefKind::Struct(fields) = &p.def(p.state).kind else {
        panic!("expected a state struct")
    };
    let mut step = &p.actions[p.model.init.index()].body;
    for (name, (implementation, argument)) in ["a", "b"].into_iter().zip(expected) {
        let field = fields.iter().find(|field| field.name == name).unwrap();
        assert_eq!(p.show(field.ty), implementation, "{model} field {name}");
        let spock_ir::Step::Bind { action, then, .. } = step else {
            panic!("missing constructor for {name}")
        };
        assert_eq!(
            p.actions[action.index()].name,
            format!("<{implementation} as Cell<{argument}>>::new"),
            "{model} constructor for {name}"
        );
        step = then;
    }
}

fn conflicting_cells(src: &str, name: &str) {
    let error = load("ranges.spock", src, Some(name)).expect_err(name);
    assert!(
        error.message.contains("conflicting implementations for Cell<Bool>"),
        "{name}: {}",
        error.message
    );
}

fn cell_spellings(src: &str) -> [String; 4] {
    [
        src.to_owned(),
        src.replace(": Hidden<", ": any Cell<"),
        // Both constructors use Bool, so the only evidence of the second
        // written binding is behind two generic alias caches.
        src.replace("struct S {", "type More<X> = Hidden<X>; struct S {")
            .replace(": Hidden<", ": More<")
            .replace("::<R>", "::<Bool>")
            .replace("::<Q>", "::<Bool>"),
        src.replace("type Q = Bool;", "type Id<X> = X; type Q = Id<R>;"),
    ]
}

#[test]
fn equivalent_cells_enumerate_only_consistent_choices() {
    for (first, second) in [("R", "Q"), ("Q", "R")] {
        let mut src = equivalent_cells();
        if first == "Q" {
            src = src.replace("a: Hidden<R>, b: Hidden<Q>", "b: Hidden<Q>, a: Hidden<R>");
        }
        for source in cell_spellings(&src) {
            let names = models(&spock_syntax::parse(&source).unwrap());
            assert_eq!(
                names,
                ["Bit", "Other"].map(|i| format!("m[Cell<{first}>={i}, Cell<{second}>={i}]"))
            );
            for (name, choice) in names.iter().zip(["Bit", "Other"]) {
                check_cells(&source, name, [(choice, "Bool"); 2]);
            }
            for name in [
                "m[Cell<R>=Bit, Cell<Q>=Other]",
                "m[Cell<Q>=Other, Cell<R>=Bit]",
                "m[Cell<R>=Other, Cell<Q>=Bit]",
                "m[Cell<Bool>=Other, Cell<R>=Bit]",
                "m[Cell<R>=Bit, Cell<R>=Other]",
            ] {
                conflicting_cells(&source, name);
            }
        }
    }
}

#[test]
fn equivalent_cells_reconcile_explicit_choices_before_reuse() {
    for source in cell_spellings(&equivalent_cells()) {
        conflicting_cells(&source, "m[Cell<R>=Bit, Cell<Q>=Other]");
        for name in ["m[Cell<Q>=Other]", "m[Cell<Bool>=Other]", "m[Cell<Q>=Other, Cell<R>=Other]"] {
            check_cells(&source, name, [("Other", "Bool"); 2]);
        }
    }
    // A different spelling in an init call can also reach an already
    // instantiated trait without appearing in the carrier inventory.
    let src = equivalent_cells().replace("b: Hidden<Q>", "b: Hidden<R>");
    conflicting_cells(&src, "m[Cell<R>=Bit, Cell<Q>=Other]");
    let pinned =
        src.replace("::<Q>", "::<R>").replace("model m {", "model m { type Cell<Q> = Other;");
    conflicting_cells(&pinned, "m[Cell<Q>=Bit]");
}

#[test]
fn equivalent_cells_respect_pins_across_spellings() {
    for pin in ["Cell<R>", "Cell<Q>", "Cell<Bool>", "Cell"] {
        let src =
            equivalent_cells().replace("model m {", &format!("model m {{ type {pin} = Other;"));
        assert_eq!(models(&spock_syntax::parse(&src).unwrap()), ["m"]);
        for name in ["m", "m[Cell<R>=Other]", "m[Cell<Q>=Other]"] {
            check_cells(&src, name, [("Other", "Bool"); 2]);
        }
        for name in ["m[Cell<R>=Bit]", "m[Cell<Q>=Bit]"] {
            conflicting_cells(&src, name);
        }
    }
}

#[test]
fn equivalent_cells_distinguish_separate_arguments() {
    let src = equivalent_cells().replace("type Q = Bool;", "type Q = Int;");
    let name = "m[Cell<R>=Bit, Cell<Q>=Other]";
    assert_eq!(models(&spock_syntax::parse(&src).unwrap()), [name]);
    check_cells(&src, name, [("Bit", "Bool"), ("Other", "Int")]);
    let pinned = src.replace("model m {", "model m { type Cell<R> = Bit;");
    let name = "m[Cell<Q>=Other]";
    assert_eq!(models(&spock_syntax::parse(&pinned).unwrap()), [name]);
    check_cells(&pinned, name, [("Bit", "Bool"), ("Other", "Int")]);
}

#[test]
fn equivalent_cells_keep_effect_opt_in_and_its_written_name() {
    let src = equivalent_cells().replace("trait Cell", "effect Cell");
    assert_eq!(models(&spock_syntax::parse(&src).unwrap()), ["m"]);
    let each = src.replace("model m {", "model m { type Cell<R> = any Cell<R>;");
    let names = models(&spock_syntax::parse(&each).unwrap());
    assert_eq!(names, ["m[Cell<R>=Bit]", "m[Cell<R>=Other]"]);
    for (name, choice) in names.iter().zip(["Bit", "Other"]) {
        check_cells(&each, name, [(choice, "Bool"); 2]);
        assert!(load("ranges.spock", &each, Some(name)).unwrap().has_ops());
    }
}

fn slot_cells() -> String {
    equivalent_cells()
        .replace("struct Bit { v: Bool }\nstruct Other { v: Bool }", "struct Slot<T> { v: Bool }")
        .replace("for Bit", "for Slot<Bool>")
        .replace("for Other", "for Slot<Int>")
        .replace("Bit { v:", "Self { v:")
        .replace("Other { v:", "Self { v:")
}

#[test]
fn colliding_implementation_names_identify_both_concrete_models() {
    let src = slot_cells();
    let names = models(&spock_syntax::parse(&src).unwrap());
    assert_eq!(
        names,
        ["m[Cell<R>=Slot<Bool>, Cell<Q>=Slot<Bool>]", "m[Cell<R>=Slot<Int>, Cell<Q>=Slot<Int>]",]
    );
    for (name, implementation) in names.iter().zip(["Slot<Bool>", "Slot<Int>"]) {
        check_cells(&src, name, [(implementation, "Bool"); 2]);
    }
}

#[test]
fn colliding_short_choices_are_ambiguous_in_names_and_pins() {
    let src = slot_cells();
    for (source, name) in [
        (src.clone(), "m[Cell<R>=Slot, Cell<Q>=Slot]"),
        (src.clone(), "m[Cell<Bool>=Slot]"),
        (src.replace("model m {", "model m { type Cell<Q> = Slot;"), "m"),
    ] {
        let error = load("ranges.spock", &source, Some(name)).expect_err(name);
        assert!(
            error.message.contains("ambiguous") && error.message.contains("Slot"),
            "{}",
            error.message
        );
    }
}

#[test]
fn repeated_canonical_choices_must_agree() {
    let src = &cell_spellings(&equivalent_cells())[2];
    for (a, b) in [("Bit", "Other"), ("Other", "Bit")] {
        let name = format!("m[Cell<Bool>={a}, Cell<Bool>={a}]");
        check_cells(src, &name, [(a, "Bool"); 2]);
        conflicting_cells(src, &format!("m[Cell<Bool>={a}, Cell<Bool>={b}]"));
    }
}

#[test]
fn slot_choices_are_local_to_the_resolved_trait_arguments() {
    let src = slot_cells().replace("type Q = Bool;", "type Q = Int;");
    let name = "m[Cell<R>=Slot, Cell<Q>=Slot]";
    let expected = [("Slot<Bool>", "Bool"), ("Slot<Int>", "Int")];
    assert_eq!(models(&spock_syntax::parse(&src).unwrap()), [name]);
    check_cells(&src, name, expected);
    for name in [
        "m[Cell<Bool>=Slot, Cell<Bool>=Slot<Bool>, Cell<Q>=Slot]",
        "m[Cell<Bool>=Slot<Bool>, Cell<Bool>=Slot, Cell<Q>=Slot]",
    ] {
        check_cells(&src, name, expected);
    }
    let pin = src.replace("model m {", "model m { type Cell<R> = Slot;");
    check_cells(&pin, "m[Cell<Q>=Slot]", expected);
}

#[test]
fn colliding_templates_substitute_target_arguments_and_keep_range_delimiters() {
    let src = slot_cells()
        .replace("impl Cell<R> for Slot<Bool>", "impl<T> Cell<T> for Slot<T>")
        .replace("type R = Bool; type Q = Bool;", "type R = 0..3; type Q = R;");
    let names = models(&spock_syntax::parse(&src).unwrap());
    assert_eq!(
        names,
        ["m[Cell<R>=Slot<0..=2>, Cell<Q>=Slot<0..=2>]", "m[Cell<R>=Slot<Int>, Cell<Q>=Slot<Int>]",]
    );
    for (name, implementation) in names.iter().zip(["Slot<0..=2>", "Slot<Int>"]) {
        check_cells(&src, name, [(implementation, "0..=2"); 2]);
    }
}

#[test]
fn concrete_slot_choices_agree_with_full_pins_and_repeats() {
    let src = slot_cells();
    for (a, b) in [("Slot<Bool>", "Slot<Int>"), ("Slot<Int>", "Slot<Bool>")] {
        let pinned = src.replace("model m {", &format!("model m {{ type Cell<Q> = {a};"));
        assert_eq!(models(&spock_syntax::parse(&pinned).unwrap()), ["m"]);
        check_cells(&pinned, "m", [(a, "Bool"); 2]);
        let name = format!("m[Cell<Bool>={a}, Cell<Bool>={a}]");
        check_cells(&src, &name, [(a, "Bool"); 2]);
        conflicting_cells(&src, &format!("m[Cell<Bool>={a}, Cell<Bool>={b}]"));
        conflicting_cells(&pinned, &format!("m[Cell<R>={b}]"));
    }
}

#[test]
fn colliding_function_arguments_round_trip_by_signature() {
    let src = slot_cells().replace("Slot<Bool>", "Slot<fn(Bool) -> Bool>");
    let names = models(&spock_syntax::parse(&src).unwrap());
    assert_eq!(
        names,
        [
            "m[Cell<R>=Slot<fn(Bool) -> Bool>, Cell<Q>=Slot<fn(Bool) -> Bool>]",
            "m[Cell<R>=Slot<Int>, Cell<Q>=Slot<Int>]",
        ]
    );
    for (name, implementation) in names.iter().zip(["Slot<__Fn_0>", "Slot<Int>"]) {
        check_cells(&src, name, [(implementation, "Bool"); 2]);
    }
}

#[test]
fn function_choices_keep_pins_and_commas_after_the_arrow() {
    let src = slot_cells()
        .replace("struct Slot<T>", "type Predicate = fn(Bool) -> Bool; struct Slot<T, U>")
        .replace("Slot<Bool>", "Slot<Predicate, Int>")
        .replace("Slot<Int>", "Slot<fn(Int) -> Bool, Int>");
    let names = models(&spock_syntax::parse(&src).unwrap());
    let a = "Slot<fn(Bool) -> Bool, Int>";
    let b = "Slot<fn(Int) -> Bool, Int>";
    assert_eq!(names, [a, b].map(|target| format!("m[Cell<R>={target}, Cell<Q>={target}]")));
    for (name, (choice, other, target)) in
        names.iter().zip([(a, b, "Slot<__Fn_0, Int>"), (b, a, "Slot<__Fn_1, Int>")])
    {
        check_cells(&src, name, [(target, "Bool"); 2]);
        let pinned = src.replace("model m {", &format!("model m {{ type Cell<Q> = {choice};"));
        check_cells(&pinned, name, [(target, "Bool"); 2]);
        conflicting_cells(&pinned, &format!("m[Cell<R>={other}]"));
        conflicting_cells(&src, &format!("m[Cell<Bool>={choice}, Cell<Bool>={other}]"));
    }
}
