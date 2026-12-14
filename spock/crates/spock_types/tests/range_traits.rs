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

#[test]
fn branches_cannot_select_an_arbitrary_interface_for_the_same_concrete_type() {
    let src = SOURCE
        .replace("struct S {", "struct S { b: any Cell<0..4>,")
        .replace("S { a }", "let b = Cell::<0..4>::new(); S { a, b }")
        .replace("for Other { action new() -> Self { Other", "for Bit { action new() -> Self { Bit")
        .replace("next(self) -> S { self }", "next(self) -> S { require match (if true { self.a } else { self.b }) { _ => true }; self }");
    let names = models(&spock_syntax::parse(&src).unwrap());
    assert_eq!(names.len(), 1);
    let error = load("ranges.spock", &src, Some(&names[0])).map(|_| ()).unwrap_err();
    assert!(error.message.contains("incompatible opaque interfaces"), "{}", error.message);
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
