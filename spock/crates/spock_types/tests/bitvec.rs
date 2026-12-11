use spock_ir::{
    BinOp, Builtin, ExprKind, Pattern, Type,
    bitvec::{ArithMode, ArithOp, BitOp, BvOp, DivRemOp},
};

const SOURCE: &str = r#"
    type Count = u8;
    type Alias = Count;
    const MAX: u64 = 18_446_744_073_709_551_615u64;
    const MIN: i8 = -128i8;
    const SET: Set<Set<u8>> = {{1u8}};
    struct State { x: Alias }
    impl State {
        action init() -> State { State { x: 0u8 } }
        action next(self) -> State { Self { ..self, x: self.x.wrapping_add(1u8) } }
    }
    fn checked(x: u8) -> u8 { ((x + 1u8 + 2u8) - 1u8) * 2u8 / 2u8 % 3u8 }
    fn bits(x: u8) -> u8 { !x & 2u8 ^ 3u8 | ((x << 1u8) >> 2u8) }
    fn modifiers(x: u8) -> u8 {
        x.wrapping_add(1u8).wrapping_sub(1u8).wrapping_mul(2u8)
            .wrapping_shl(8u8).wrapping_shr(8u8)
            .saturating_add(3u8).saturating_sub(1u8).saturating_mul(2u8)
    }
    fn compares(x: i16) -> Bool { x < 0i16 && x <= 1i16 && x > -4i16 && x >= -5i16 && x == -3i16 && x != 2i16 }
    fn cast(x: Int) -> Int { x.to_u8().to_i64().to_int() }
    fn bounded(x: 0..=9) -> u16 { x.to_u16() }
    fn negative(x: i8) -> i8 { -x }
    fn matches(x: i8) -> Bool {
        match x { -128i8 => true, 127i8 => true, _ => false }
    }
    fn finite_values(x: u8) -> Bool { exists y in {1u8, 2u8} { x == y } }
    fn to_u8(s: State) -> State { s }
    impl State { fn to_u8(self) -> Bool { true } }
    fn user_method(s: State) -> Bool { s.to_u8() }
    model m { init = State::init; next = State::next; deadlock = false; }
"#;

fn load(source: &str) -> spock_ir::Program {
    spock_types::load("fixed-width.spock", source, None)
        .unwrap_or_else(|d| panic!("{}", d.render("fixed-width.spock", source)))
}

#[test]
fn literals_survive_lowering_without_i64_rounding() {
    let p = load(SOURCE);
    for (name, expected) in [("MAX", u64::MAX as i128), ("MIN", i8::MIN as i128)] {
        let expr = p.consts.iter().find(|c| c.name == name).unwrap().value.as_ref().unwrap();
        assert!(matches!(expr.kind, ExprKind::BitVec(value) if value.to_int() == expected));
        assert!(matches!(p.ty(expr.ty), Type::BitVec(_)));
    }
    let pattern = &p.fns.iter().find(|f| f.name == "matches").unwrap().body.kind;
    assert!(matches!(pattern, ExprKind::Match { arms, .. }
        if matches!(&arms[0].0, Pattern::BitVec(x) if x.to_int() == i8::MIN as i128)));
}

#[test]
fn fixed_width_operators_lower_to_typed_builtins() {
    use ArithMode::{Checked, Saturating, Wrapping};
    let p = load(SOURCE);
    let mut ops = Vec::new();
    let mut equalities = 0;
    for f in &p.fns {
        f.body.visit(&mut |e| match e.kind {
            ExprKind::Builtin(Builtin::BitVec(op), _) => ops.push(op),
            ExprKind::Binary(BinOp::Eq | BinOp::Ne, ..) => equalities += 1,
            _ => {}
        });
    }
    let expected = [
        BvOp::Not,
        BvOp::Neg,
        BvOp::Lt,
        BvOp::Le,
        BvOp::Gt,
        BvOp::Ge,
        BvOp::DivRem(DivRemOp::Div),
        BvOp::DivRem(DivRemOp::Rem),
        BvOp::Bits(BitOp::And),
        BvOp::Bits(BitOp::Or),
        BvOp::Bits(BitOp::Xor),
        BvOp::Bits(BitOp::Shl),
        BvOp::Bits(BitOp::Shr),
        BvOp::Bits(BitOp::WrappingShl),
        BvOp::Bits(BitOp::WrappingShr),
        BvOp::ToInt,
    ];
    for op in expected {
        assert!(ops.contains(&op), "missing {op:?}");
    }
    for mode in [Checked, Wrapping, Saturating] {
        for op in [ArithOp::Add, ArithOp::Sub, ArithOp::Mul] {
            assert!(ops.contains(&BvOp::Arith(op, mode)));
        }
    }
    for ty in ["u8", "u16", "i64"] {
        assert!(ops.contains(&BvOp::Cast(ty.parse().unwrap())));
    }
    assert_eq!(equalities, 3);
}

#[test]
fn rejects_out_of_range_mixed_width_and_implicit_conversions() {
    for (old, new, want) in [
        ("-128i8;", "-129i8;", "does not fit in i8"),
        ("-128i8;", "128i8;", "does not fit in i8"),
        ("18_446_744_073_709_551_615u64", "18446744073709551616u64", "does not fit in u64"),
        ("x + 1u8 + 2u8", "x + 1u8 + 2u16", "expected u8"),
        ("x + 1u8 + 2u8", "x + 1 + 2u16", "expected u8"),
        ("x + 1u8 + 2u8", "x + 256 + 2u8", "does not fit in u8"),
        ("-128i8 =>", "-129 =>", "does not fit in i8"),
        ("0u8 }", "-1 }", "does not fit in u8"),
        ("x << 1u8", "x << 1i8", "expected u8"),
        ("-128i8 =>", "128u8 =>", "expected i8"),
        ("x.to_u8().to_i64().to_int()", "x.to_u8()", "expected Int"),
        ("exists y in {1u8, 2u8}", "exists y: u8", "cannot enumerate the full fixed-width type"),
        ("0u8 }", "0i8 }", "expected u8"),
        ("x.to_u8().to_i64().to_int()", "x.to_u8() + 1", "expected Int"),
    ] {
        let source = SOURCE.replace(old, new);
        let err = spock_types::load("fixed-width.spock", &source, None).unwrap_err();
        assert!(err.message.replace('`', "").contains(want), "{new}: {err:?}");
    }
}

/// The IR without its spans, which move when a suffix is dropped.
fn ir_without_spans(p: &spock_ir::Program) -> serde_json::Value {
    fn strip(v: &mut serde_json::Value) {
        match v {
            serde_json::Value::Object(map) => {
                map.remove("span");
                map.values_mut().for_each(strip);
            }
            serde_json::Value::Array(items) => items.iter_mut().for_each(strip),
            _ => {}
        }
    }
    let mut v = serde_json::to_value(p).expect("the IR serializes");
    strip(&mut v);
    v
}

/// An unsuffixed literal takes the fixed-width type expected where it stands and lowers to the
/// same IR as the suffixed one: in fields, constants, operands, method arguments, sets,
/// negations and patterns.
#[test]
fn unsuffixed_literals_lower_like_suffixed_ones() {
    let mut bare = SOURCE.to_string();
    for (old, new) in [
        ("State { x: 0u8 }", "State { x: 0 }"),
        ("wrapping_add(1u8) }", "wrapping_add(1) }"),
        ("((x + 1u8 + 2u8) - 1u8) * 2u8 / 2u8 % 3u8", "((x + 1 + 2) - 1) * 2 / 2 % 3"),
        ("!x & 2u8 ^ 3u8 | ((x << 1u8) >> 2u8)", "!x & 2 ^ 3 | ((x << 1) >> 2)"),
        (
            "x < 0i16 && x <= 1i16 && x > -4i16 && x >= -5i16 && x == -3i16 && x != 2i16",
            "x < 0 && x <= 1 && x > -4 && x >= -5 && x == -3 && x != 2",
        ),
        ("-128i8 => true, 127i8 => true", "-128 => true, 127 => true"),
        ("const MIN: i8 = -128i8;", "const MIN: i8 = -128;"),
        ("{{1u8}}", "{{1}}"),
        ("{1u8, 2u8}", "{1u8, 2}"),
    ] {
        assert!(bare.contains(old), "{old}");
        bare = bare.replace(old, new);
    }
    assert_eq!(ir_without_spans(&load(&bare)), ir_without_spans(&load(SOURCE)));
}

/// A literal on the left of an operator takes its type from the right: `0 < x` is `0u8 < x`.
#[test]
fn a_literal_on_the_left_takes_the_right_operand_type() {
    let source = |lhs: &str| {
        format!(
            "fn f(x: u8) -> Bool {{ {lhs} < x && {lhs} == x && x in {{{lhs}, {lhs}}} }}\n\
             fn g(x: Int) -> Bool {{ 0 < x }}\n\
             struct S {{ x: u8 }}\n\
             impl S {{ action init() -> S {{ S {{ x: 0 }} }} action next(self) -> S {{ self }} }}\n\
             model m {{ init = S::init; next = S::next; }}"
        )
    };
    assert_eq!(ir_without_spans(&load(&source("0"))), ir_without_spans(&load(&source("0u8"))));
}
