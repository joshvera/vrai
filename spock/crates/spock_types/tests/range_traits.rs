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
