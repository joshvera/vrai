//! F0026 standalone contract checks. The differential feeds the parser graph, including Rust-rejected
//! models, to Surface. A parser error cannot satisfy a rejection control.
use std::process::{Command, Output};

const COUNTER: &str = include_str!("fixtures/contracts/counter.spock");
const FLAG: &str = "--contract-feasibility";
const PROVIDER: &str = "--contract-provider";
const PROVIDER_ARGS: &[&str] = &[FLAG, PROVIDER];
const TRIPLE: &str = "(bump, room, raised)";

fn check(source: &str, args: &[&str], code: i32, expected: &str) -> String {
    check_model(source, "counter", args, code, expected)
}

fn check_model(source: &str, model: &str, args: &[&str], code: i32, expected: &str) -> String {
    check_files(source, &[], model, args, code, expected)
}

fn check_files(
    source: &str,
    modules: &[(&str, &str)],
    model: &str,
    args: &[&str],
    code: i32,
    expected: &str,
) -> String {
    spock_syntax::parse(source).expect("control must parse");
    let dir = tempfile::tempdir().unwrap();
    for (file, content) in modules {
        spock_syntax::parse(content).expect("module must parse");
        std::fs::write(dir.path().join(file), content).unwrap();
    }
    let path = dir.path().join("counter.spock");
    std::fs::write(&path, source).unwrap();
    let rust = Command::new(env!("CARGO_BIN_EXE_spock"))
        .args(["check", "--model", model])
        .args(args)
        .arg(&path)
        .output()
        .unwrap();
    let lean = std::env::var_os("CONTRACT_SURFACE").map(|surface| {
        let dump =
            Command::new(std::env::var_os("CONTRACT_DUMP").unwrap()).arg(path).output().unwrap();
        assert!(dump.status.success());
        let graph = dir.path().join("graph.jsonl");
        std::fs::write(&graph, dump.stdout).unwrap();
        Command::new(surface).arg("contracts").arg(graph).arg(model).args(args).output().unwrap()
    });
    let verify = |who: &str, out: &Output| {
        let stdout = String::from_utf8_lossy(&out.stdout);
        let text = format!("{stdout}{}", String::from_utf8_lossy(&out.stderr));
        assert_eq!(out.status.code(), Some(code), "{who}: Rust {rust:?}, Lean {lean:?}");
        assert!(text.contains(expected), "{who}: expected {expected:?} in {text}");
        if code == 150 {
            assert!(!stdout.contains("admitted="), "{who}: invalid model gave evidence: {text}");
        }
    };
    verify("Rust", &rust);
    if let Some(lean) = &lean {
        verify("Lean", lean);
        if code != 150 || expected.starts_with("evaluation error") || args.contains(&PROVIDER) {
            assert_eq!(rust.stdout, lean.stdout, "different contract evidence");
        }
    }
    let stdout = String::from_utf8(rust.stdout).unwrap();
    if args.contains(&PROVIDER) {
        print!("{stdout}{}", String::from_utf8_lossy(&rust.stderr));
    }
    stdout
}

#[test]
fn help_lists_public_flags_and_legacy_names_still_check_contracts() {
    let output =
        Command::new(env!("CARGO_BIN_EXE_spock")).args(["check", "--help"]).output().unwrap();
    assert!(output.status.success());
    let help = String::from_utf8(output.stdout).unwrap();
    for flag in [FLAG, PROVIDER, "--contract-limit"] {
        assert!(help.contains(flag), "missing {flag} in {help}");
    }
    assert!(!help.contains("--experimental-contract-"), "{help}");
    let old = ["--experimental-contract-feasibility", "--experimental-contract-provider"];
    for (new, legacy, evidence) in [
        (&PROVIDER_ARGS[..1], &old[..1], "feasible checked=256 admitted=255 witness=0"),
        (PROVIDER_ARGS, &old[..], "enumerated checked=256 admitted=255 witness=0 returns=255"),
    ] {
        assert_eq!(check(COUNTER, new, 0, evidence), check(COUNTER, legacy, 0, evidence));
    }
}

#[test]
fn counts_and_witnesses_agree_for_inferred_and_explicit_bytes() {
    for (predicate, evidence) in
        [("x < 255", "admitted=255 witness=0"), ("x == 254", "admitted=1 witness=254")]
    {
        let source = COUNTER.replace("x < 255", predicate);
        let expected = format!("counter (bump, room, raised) feasible checked=256 {evidence}\n");
        let explicit =
            source.replace(predicate, &format!("{predicate}u8")).replace("x + 1", "x + 1u8");
        for model in [&source, &explicit] {
            assert_eq!(check(model, &[FLAG], 0, &expected), expected);
        }
    }
}

#[test]
fn breaking_contradiction_requires_exhaustion() {
    let source = COUNTER.replace("x < 255", "x < 3 && x >= 3");
    check(&source, &[FLAG], 1, "empty checked=256 admitted=0 witness=none");
}

#[test]
fn breaking_truncation_and_undefined_inputs_never_prove_empty() {
    let singleton = COUNTER.replace("x < 255", "x == 254");
    check(
        &singleton,
        &[FLAG, "--contract-limit", "100"],
        20,
        "unknown checked=100 admitted=0 witness=none",
    );
    for predicate in ["x + 1 == 0", "x + 1 > 0"] {
        check(&COUNTER.replace("x < 255", predicate), &[FLAG], 150, "evaluation error input=255");
    }
    check(
        &COUNTER.replace("x < 255", "x < 255 && x + 1 > x"),
        &[FLAG],
        0,
        "admitted=255 witness=0",
    );
}

#[test]
fn breaking_partial_search_with_a_witness_still_owes_definedness() {
    check(
        &COUNTER.replace("x < 255", "x == 0"),
        &[FLAG, "--contract-limit", "100"],
        20,
        "unknown checked=100 admitted=1 witness=0",
    );
}

#[test]
fn breaking_malformed_requests_are_rejected_during_typing() {
    for (from, to, message) in [
        (TRIPLE, "", "nonempty"),
        (TRIPLE, "(bump, room)", "triple"),
        (TRIPLE, "(bump, room, raised), (bump, room, raised)", "duplicate"),
        (TRIPLE, "(bump, raised, room)", "admission"),
        (TRIPLE, "(bump, room, room)", "promise"),
        (TRIPLE, "(bump, State::next, raised)", "pure function"),
        (TRIPLE, "(bump, missing, raised)", "no function missing"),
        ("x < 255", "x < 256", "does not fit in u8"),
        ("x < 255", "x < 256u8", "does not fit in u8"),
        ("x < 255", "true || x < 256u8", "does not fit in u8"),
        ("y == x + 1", "y == x + 256u8", "does not fit in u8"),
        ("y: u8) -> Bool { y == x + 1", "y: Bool) -> Bool { y", "promise"),
    ] {
        check(&COUNTER.replace(from, to), &[FLAG], 150, message);
    }
}

#[test]
fn breaking_unflagged_setting_is_rejected() {
    check(COUNTER, &[], 150, FLAG);
}

#[test]
fn inherited_requests_check_each_subject_without_checking_promises() {
    let source = COUNTER
        .replace("model counter {", "model base {")
        .replace(TRIPLE, "(bump, room, raised), (other, never, raised)")
        .replace("y == x + 1", "false");
    let source = format!(
        "{source}
fn other(x: u8) -> u8 {{ x }}
fn never(x: u8) -> Bool {{ false }}
model counter {{ ..base; }}"
    );
    let out = check(&source, &[FLAG], 1, "counter (other, never, raised) empty checked=256");
    assert!(out.contains("counter (bump, room, raised) feasible checked=256"));
}

#[test]
fn ordinary_counter_keeps_its_search() {
    let source = COUNTER.replace("contracts = [(bump, room, raised)];", "");
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("counter.spock");
    std::fs::write(&path, source).unwrap();
    for vm in ["0", "1"] {
        let out = Command::new(env!("CARGO_BIN_EXE_spock"))
            .env("SPOCK_VM", vm)
            .args(["check", "--no-cache", "--workers", "1"])
            .arg(&path)
            .output()
            .unwrap();
        let text = String::from_utf8(out.stdout).unwrap();
        assert!(out.status.success(), "{out:?}", out = out.stderr);
        assert!(text.contains("128 distinct states") && !text.contains("feasible"), "{text}");
    }
}

#[test]
fn checked_and_explicit_arithmetic_and_short_circuiting() {
    for (predicate, evidence) in [
        ("x.wrapping_add(1) == 0", "admitted=1 witness=255"),
        ("x.saturating_add(1) == 255", "admitted=2 witness=254"),
        ("x == 0 || x / x == 1", "admitted=256 witness=0"),
        ("if x == 0 { false } else { x - 1 == 0 }", "admitted=1 witness=1"),
    ] {
        check(&COUNTER.replace("x < 255", predicate), &[FLAG], 0, evidence);
    }
}

#[test]
fn breaking_false_model_assumption_blocks_admission() {
    let source = COUNTER
        .replace("x < 255", "x == TARGET")
        .replace("contracts =", "const TARGET = 254; assumptions = [allowed]; contracts =");
    let source = format!("const TARGET: u8; fn allowed() -> Bool {{ TARGET == 254 }}\n{source}");
    check(&source, &[FLAG], 0, "admitted=1 witness=254");
    check(
        &source.replace("TARGET = 254", "TARGET = 253"),
        &[FLAG],
        150,
        "cannot establish model assumption allowed",
    );
}

const BAD: &str = "const BAD: u8 = 1u8 / 0u8;";

#[test]
fn breaking_unused_undefined_constant_blocks_admission() {
    check(&format!("{BAD}\n{COUNTER}"), &[FLAG], 150, "cannot initialize constant BAD");
}

#[test]
fn breaking_short_circuited_read_still_requires_initialization() {
    let source = COUNTER.replace("x < 255", "true || x == BAD");
    check(&format!("{BAD}\n{source}"), &[FLAG], 150, "cannot initialize constant BAD");
}

#[test]
fn breaking_invalid_initialization_precedes_assumptions_and_exhaustion() {
    let source = COUNTER
        .replace("x < 255", "x < 3 && x >= 3")
        .replace("contracts =", "assumptions = [allowed]; contracts =");
    let source = format!("{BAD}\nfn allowed() -> Bool {{ false }}\n{source}");
    check(&source, &[FLAG], 150, "cannot initialize constant BAD");
}

#[test]
fn breaking_unsupported_constant_blocks_emptiness() {
    let source = COUNTER.replace("x < 255", "x < 3 && x >= 3");
    check(
        &format!("const BIG: Int = 1;\n{source}"),
        &[FLAG],
        150,
        "cannot initialize constant BIG",
    );
}

// The dependency chain exceeds the expression budget but each initializer is small.
fn constant_chain() -> String {
    let mut source = String::new();
    for i in 0..130 {
        source.push_str(&format!("const A{i}: u8 = A{};\n", i + 1));
    }
    source.push_str("const A130: u8 = 127;\n");
    source
}

#[test]
fn constants_are_resolved_once_in_dependency_order() {
    let mut source = format!("const TARGET: u8 = A0 + A0;\n{}", constant_chain());
    source.push_str(&COUNTER.replace("x < 255", "x == TARGET"));
    check(&source, &[FLAG], 0, "admitted=1 witness=254");
}

#[test]
fn breaking_out_of_range_tuple_in_promise() {
    let source = COUNTER.replace("y == x + 1", "(x, y) == (x, 256u8)");
    check(&source, &[FLAG], 150, "does not fit in u8");
}

#[test]
fn breaking_out_of_range_pattern_in_promise() {
    let source = COUNTER.replace("y == x + 1", "match x { 256u8 => false, _ => true }");
    check(&source, &[FLAG], 150, "does not fit in u8");
}

#[test]
fn breaking_out_of_range_collection_in_promise() {
    let source = COUNTER.replace("y == x + 1", "[x] == [256u8]");
    check(&source, &[FLAG], 150, "does not fit in u8");
}

#[test]
fn breaking_repeated_decimal_separator() {
    let source = COUNTER.replace("x < 255", "x < 25__5u8");
    check(&source, &[FLAG], 150, "invalid fixed-width decimal integer");
}

#[test]
fn valid_separators_and_suffixed_negative_zero() {
    check(&COUNTER.replace("255", "2_5_5u8"), &[FLAG], 0, "admitted=255 witness=0");
    check(&COUNTER.replace("x < 255", "x == -0u8"), &[FLAG], 0, "admitted=1 witness=0");
}

#[test]
fn inferred_negative_zero_is_a_byte() {
    check(&COUNTER.replace("x < 255", "x == -0"), &[FLAG], 0, "admitted=1 witness=0");
}

#[test]
fn breaking_malformed_model_selector() {
    check_model(COUNTER, "counter[bogus]", &[FLAG], 150, "no model named counter[bogus]");
}

fn expanded_counter() -> String {
    let source = COUNTER
        .replace("State { n: u8", "State { net: any Net, n: u8")
        .replace("State { n: 0", "let net = Net::new(); State { net, n: 0")
        .replace("model counter {", "model counter { type Net = any Net;");
    format!(
        "effect Net {{ action new() -> Self; }}
struct Good {{ id: u8 }}
struct Other {{ id: u8 }}
impl Net for Good {{ action new() -> Self {{ Good {{ id: 0 }} }} }}
impl Net for Other {{ action new() -> Self {{ Other {{ id: 1 }} }} }}
{source}"
    )
}

#[test]
fn concrete_model_selects_the_requested_handler() {
    let source = expanded_counter();
    let name = "counter[Net=Other]";
    let expected = format!("{name} {TRIPLE} feasible checked=256 admitted=255 witness=0\n");
    for result in ["State", "Self"] {
        let source =
            source.replace("action init() -> State", &format!("action init() -> {result}"));
        assert_eq!(check_model(&source, name, &[FLAG], 0, &expected), expected);
        check_model(
            &source,
            name,
            PROVIDER_ARGS,
            0,
            "enumerated checked=256 admitted=255 witness=0 returns=255",
        );
    }
}

// The counter never calls these operations. Only the selected handler owes
// the declaration, even when another implementation exists in the file.
fn with_operation(declaration: &str, implementation: &str) -> String {
    expanded_counter()
        .replace("action new() -> Self;", &format!("action new() -> Self; {declaration}"))
        .replace("impl Net for Other {", &format!("impl Net for Other {{ {implementation}"))
}

#[test]
fn breaking_selected_handler_missing_unused_operation() {
    let source = with_operation("action reset(self) -> Self;", "");
    check_model(&source, "counter[Net=Other]", &[FLAG], 150, "Other has no action reset");
}

#[test]
fn breaking_pinned_handler_missing_unused_operation() {
    let source = with_operation("action reset(self) -> Self;", "")
        .replace("type Net = any Net;", "type Net = Other;");
    check(&source, &[FLAG], 150, "Other has no action reset");
}

#[test]
fn breaking_self_initializer_still_checks_the_selected_handler() {
    let source =
        with_operation("action reset(self) -> Self;", "action reset(self) -> Other { self }")
            .replace("action init() -> State", "action init() -> Self");
    check_model(&source, "counter[Net=Good]", &[FLAG], 150, "Good has no action reset");
}

#[test]
fn self_initializer_accepts_conforming_operations_on_only_the_selected_handler() {
    let source = with_operation(
        "action reset(self, v: u8) -> Self; fn id_of(&self) -> u8;",
        "action reset(self, v: u8) -> Other { self } fn id_of(&self) -> u8 { self.id }",
    )
    .replace("action init() -> State", "action init() -> Self");
    check_model(&source, "counter[Net=Other]", &[FLAG], 0, "admitted=255 witness=0");
}

#[test]
fn breaking_handler_operation_kind() {
    let source = with_operation("action reset(self) -> Self;", "fn reset(self) -> Self { self }");
    check_model(&source, "counter[Net=Other]", &[FLAG], 150, "Other::reset must be");
}

#[test]
fn breaking_handler_parameter_type() {
    let source = with_operation(
        "action reset(self, value: u8) -> Self;",
        "action reset(self, value: Bool) -> Self { self }",
    );
    check_model(&source, "counter[Net=Other]", &[FLAG], 150, "Other::reset must be");
}

#[test]
fn breaking_handler_result_type() {
    let source = with_operation(
        "action reset(self) -> (Self, u8);",
        "action reset(self) -> (Self, Bool) { (self, true) }",
    );
    check_model(&source, "counter[Net=Other]", &[FLAG], 150, "Other::reset must be");
}

#[test]
fn breaking_handler_read_receiver() {
    let source = with_operation("fn id_of(&self) -> u8;", "fn id_of(self) -> u8 { self.id }");
    check_model(&source, "counter[Net=Other]", &[FLAG], 150, "Other::id_of must be");
}

#[test]
fn breaking_handler_spec_marker() {
    let source = with_operation("spec fn id_of(&self) -> u8;", "fn id_of(&self) -> u8 { self.id }");
    check_model(&source, "counter[Net=Other]", &[FLAG], 150, "Other::id_of must be");
}

#[test]
fn breaking_duplicate_handler_operation() {
    let source = with_operation(
        "action reset(self) -> Self; action reset(self) -> Self;",
        "action reset(self) -> Self { self }",
    );
    check_model(&source, "counter[Net=Other]", &[FLAG], 150, "Net has two operations reset");
}

#[test]
fn breaking_handler_read_returns_self() {
    let source = with_operation("fn id_of(&self) -> Self;", "fn id_of(&self) -> Self { self }");
    check_model(&source, "counter[Net=Other]", &[FLAG], 150, "a read of Net gives a value");
}

#[test]
fn breaking_handler_action_returns_another_struct() {
    let source = with_operation(
        "action reset(self) -> Good;",
        "action reset(self) -> Good { Good { id: 0 } }",
    );
    check_model(&source, "counter[Net=Other]", &[FLAG], 150, "an operation returns Net");
}

#[test]
fn breaking_partial_binding_selector() {
    let name = "counter[Net=Good, bogus]";
    check_model(&expanded_counter(), name, &[FLAG], 150, "no model named");
}

#[test]
fn breaking_undefined_constant_blocks_emptiness() {
    let source = COUNTER.replace("x < 255", "x < 3 && x >= 3");
    check(&format!("{BAD}\n{source}"), &[FLAG], 150, "cannot initialize constant BAD");
}

#[test]
fn breaking_unsupported_implicit_range_constants() {
    let source = format!("struct Index {{ i: 0..=1 }}\n{COUNTER}");
    check(&source, &[FLAG], 150, "cannot initialize constant");
}

#[test]
fn breaking_out_of_range_action_literal() {
    let source = COUNTER.replace("n: 0", "n: 256u8");
    check(&source, &[FLAG], 150, "does not fit in u8");
}

#[test]
fn breaking_selector_cannot_override_a_pinned_handler() {
    let source = expanded_counter().replace("type Net = any Net;", "type Net = Good;");
    check_model(&source, "counter[Net=Other]", &[FLAG], 150, "no model named");
}

#[test]
fn dependencies_follow_import_aliases() {
    let source = COUNTER.replace("x < 255", "x == TARGET");
    let source =
        format!("use limits as config;\nconst TARGET: u8 = config::A0 + config::A0;\n{source}");
    check_files(
        &source,
        &[("limits.spock", &constant_chain())],
        "counter",
        &[FLAG],
        0,
        "admitted=1 witness=254",
    );
}

#[test]
fn breaking_generic_binding_outside_surface() {
    let source = expanded_counter()
        .replace("effect Net {", "effect Net<N> {")
        .replace("impl Net for", "impl Net<u8> for")
        .replace("net: any Net,", "net: any Net<u8>,")
        .replace("let net = Net::new()", "let net: any Net<u8> = Net::new()");
    check_model(&source, "counter[Net<u8>=Other]", &[FLAG], 150, "local, non-generic");
}

#[test]
fn breaking_imported_binding_outside_surface() {
    let source = expanded_counter();
    let (network, counter) = source.split_once("fn bump").unwrap();
    let source = format!("use network;\nfn bump{}", counter.replace("Net", "network::Net"));
    check_files(
        &source,
        &[("network.spock", network)],
        "counter[network::Net=network::Other]",
        &[FLAG],
        150,
        "local, non-generic",
    );
}

#[test]
fn breaking_out_of_range_inline_model_property() {
    let source = COUNTER
        .replace("contracts =", "properties = [always(fn(s: State) { s.n < 256u8 })]; contracts =");
    check(&source, &[FLAG], 150, "does not fit in u8");
}

#[derive(Debug, PartialEq)]
struct Enumeration {
    checked: u16,
    admitted: u16,
    witness: Option<u8>,
    returns: u16,
}

fn enumeration(source: &str, limit: Option<u16>, code: i32, status: &str) -> Enumeration {
    let mut args = PROVIDER_ARGS.to_vec();
    let bound;
    if let Some(n) = limit {
        bound = n.to_string();
        args.extend(["--contract-limit", &bound]);
    }
    let prefix = format!("counter {TRIPLE} {status} ");
    let output = check(source, &args, code, &prefix);
    let mut fields = output.strip_prefix(&prefix).unwrap().split_whitespace();
    assert_eq!(fields.clone().count(), 4, "incomplete provider evidence: {output}");
    let mut field = |key: &str| fields.next().unwrap().strip_prefix(key).unwrap();
    Enumeration {
        checked: field("checked=").parse().unwrap(),
        admitted: field("admitted=").parse().unwrap(),
        witness: match field("witness=") {
            "none" => None,
            n => Some(n.parse().unwrap()),
        },
        returns: field("returns=").parse().unwrap(),
    }
}

#[test]
fn provider_enumerates_only_admitted_returns() {
    assert_eq!(
        enumeration(COUNTER, None, 0, "enumerated"),
        Enumeration { checked: 256, admitted: 255, witness: Some(0), returns: 255 }
    );
}

#[test]
fn breaking_provider_identity_fails_at_zero() {
    let source = COUNTER.replace("{ x + 1 }", "{ x }");
    check(&source, PROVIDER_ARGS, 1, "postcondition failed input=0 result=0u8");
    check(&source, &[FLAG], 0, "feasible checked=256 admitted=255 witness=0");
}

#[test]
fn breaking_provider_checks_the_last_admitted_return() {
    let source = COUNTER.replace("y == x + 1", "y == x + 1 && y != 255");
    check(&source, PROVIDER_ARGS, 1, "postcondition failed input=254 result=255u8");
}

#[test]
fn breaking_provider_body_overflow_at_255() {
    let source = COUNTER.replace("x < 255", "true");
    check(
        &source,
        PROVIDER_ARGS,
        150,
        "evaluation error input=255 clause=body: fixed-width integer overflow",
    );
}

#[test]
fn breaking_provider_undefined_postcondition_is_an_error() {
    let source = COUNTER.replace("y == x + 1", "y + 1 > x");
    check(
        &source,
        PROVIDER_ARGS,
        150,
        "evaluation error input=254 clause=postcondition: fixed-width integer overflow",
    );
}

#[test]
fn breaking_provider_rejects_empty_domain_without_evaluating_body() {
    let source = COUNTER.replace("x < 255", "x < 3 && x >= 3").replace("{ x + 1 }", "{ x / 0 }");
    assert_eq!(
        enumeration(&source, None, 1, "empty"),
        Enumeration { checked: 256, admitted: 0, witness: None, returns: 0 }
    );
}

#[test]
fn breaking_provider_partial_success_is_unknown() {
    assert_eq!(
        enumeration(COUNTER, Some(255), 20, "unknown"),
        Enumeration { checked: 255, admitted: 255, witness: Some(0), returns: 255 }
    );
}

#[test]
fn provider_binds_boolean_result_and_original_input_by_position() {
    let source = COUNTER.replace(TRIPLE, "(small, room, correct)").replace("x < 255", "true");
    let source = format!(
        "{source}
fn small(v: u8) -> Bool {{ v < 3 }}
fn correct(before: u8, after: Bool) -> Bool {{ after == (before < 3) }}"
    );
    check(&source, PROVIDER_ARGS, 0, "enumerated checked=256 admitted=256 witness=0 returns=256");
}

#[test]
fn breaking_provider_unsupported_body_fails_closed() {
    let source = COUNTER.replace("{ x + 1 }", "{ helper(x) }");
    let source = format!("fn helper(x: u8) -> u8 {{ x }}\n{source}");
    check(&source, PROVIDER_ARGS, 150, "unsupported input=0 clause=body");
}

#[test]
fn breaking_provider_unsupported_promise_fails_closed() {
    let source = COUNTER.replace("y == x + 1", "y == helper(x)");
    let source = format!("fn helper(x: u8) -> u8 {{ x }}\n{source}");
    check(&source, PROVIDER_ARGS, 150, "unsupported input=0 clause=postcondition");
}

#[test]
fn breaking_provider_requires_feasibility_flag() {
    assert!(check(COUNTER, &[PROVIDER], 2, FLAG).is_empty());
}

#[test]
fn provider_skips_unreachable_statement_blocks() {
    for body in [
        "if x == 255 { let z = x; z } else { x + 1 }",
        "if x != 255 { x + 1 } else { let z = x; z }",
    ] {
        let source = COUNTER.replacen("x + 1", body, 1);
        assert_eq!(
            enumeration(&source, None, 0, "enumerated"),
            Enumeration { checked: 256, admitted: 255, witness: Some(0), returns: 255 }
        );
    }
}

#[test]
fn breaking_provider_rejects_selected_statement_blocks() {
    for body in
        ["if x == 1 { let z = x; z } else { x + 1 }", "if x != 1 { x + 1 } else { let z = x; z }"]
    {
        let source = COUNTER.replacen("x + 1", body, 1);
        check(&source, PROVIDER_ARGS, 150, "unsupported input=1 clause=body");
    }
}

#[test]
fn breaking_provider_condition_error_precedes_branch_selection() {
    let source = COUNTER.replacen("x + 1", "if x / x == 1 { let z = x; z } else { x + 1 }", 1);
    check(&source, PROVIDER_ARGS, 150, "evaluation error input=0 clause=body: division by zero");
}

const IDENTITY: &str = "(identity, room, raised)";
const ONE_INPUT: &[&str] = &[FLAG, PROVIDER, "--contract-limit", "1"];

fn siblings(first: &str, second: &str) -> String {
    let counter = COUNTER.replace(TRIPLE, &format!("{first}, {second}"));
    format!("fn identity(x: u8) -> u8 {{ x }}\n{counter}")
}

fn check_failed_and_partial(first: &str, second: &str) {
    let source = siblings(first, second);
    let out = check(
        &source,
        ONE_INPUT,
        1,
        "counter (identity, room, raised) postcondition failed input=0 result=0u8",
    );
    assert!(
        out.contains(
            "counter (bump, room, raised) unknown checked=1 admitted=1 witness=0 returns=1"
        ),
        "{out}"
    );
}

#[test]
fn breaking_provider_failure_survives_later_partial_request() {
    check_failed_and_partial(IDENTITY, TRIPLE);
}

#[test]
fn breaking_provider_failure_overrides_earlier_partial_request() {
    check_failed_and_partial(TRIPLE, IDENTITY);
}

#[test]
fn breaking_provider_spec_error_outranks_failure_in_either_order() {
    for (first, second) in [(IDENTITY, TRIPLE), (TRIPLE, IDENTITY)] {
        let source = siblings(first, second).replace("{ x + 1 }", "{ x / 0 }");
        let out = check(
            &source,
            ONE_INPUT,
            150,
            "counter (bump, room, raised) evaluation error input=0 clause=body: division by zero",
        );
        assert!(
            out.contains(
                "counter (identity, room, raised) postcondition failed input=0 result=0u8"
            ),
            "{out}"
        );
    }
}
