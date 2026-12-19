//! F0017, #163. Exact finite cases from docs/research/temporal-obligations.md.
mod common;

use spock_engine::{
    Value,
    nonvacuity::{Activation, Analysis, Coverage, Policy, check},
};

const MACHINE: &str = r#"
struct State { n: Int }
impl State {
    action init() -> State { State { n: 0 } }
    action branch(self) -> State {
        require self.n == 0;
        any { State { n: 1 }, State { n: 2 } }
    }
    action escape(self) -> State { require self.n == 2; State { n: 1 } }
    action repaired(self) -> State { any { self.branch(), self.escape() } }
    action fault(self) -> State {
        any { State { n: 1 }, State { n: 3 / self.n } }
    }
    fn one(self) -> Bool { self.n == 1 }
    fn two(self) -> Bool { self.n == 2 }
    fn skip_one(self) -> Bool { self.n != 1 }
    fn no_escape(self, next: State) -> Bool { self.n != 2 || next.n != 1 }
    fn response() -> Temporal { leads_to(State::two, State::one) }
    fn early() -> Temporal { State::one ==> State::two }
    fn later() -> Temporal { always(State::one ==> State::one) }
    fn family() -> Temporal {
        all i in 1..=3 { leads_to(fn(s: State) { s.n == i }, State::one) }
    }
}
model trapped {
    init = State::init; next = State::branch;
    fairness = [weakly_fair(State::escape)];
    properties = [State::response, State::early, State::later];
}
model repaired { ..trapped; next = State::repaired; }
model cut { ..trapped; constraints = [State::skip_one]; }
model cut_step { ..trapped; step_constraints = [State::no_escape]; }
model fault { ..trapped; fairness = [weakly_fair(State::fault)]; }
model family { ..repaired; properties = [State::family]; }
"#;

#[test]
fn one_fair_run_does_not_extend_every_prefix() {
    for strength in ["weakly_fair", "strongly_fair"] {
        let source = MACHINE.replace("weakly_fair", strength);
        let analysis = check(&common::load(&source, "trapped"), 1, 100);
        let Analysis::Complete {
            states: 3,
            fair_states: 2,
            machine_closed: false,
            blocked_prefix: Some(prefix),
            triggers,
        } = &analysis
        else {
            panic!("{analysis:?}")
        };
        assert_eq!(prefix.len(), 2);
        assert_eq!(prefix[1].fields, [Value::Int(2)]);
        assert_eq!(triggers.len(), 3);
        assert_eq!(triggers[0].status, Activation::Trapped);
        assert_eq!(triggers[0].prefix.as_ref(), Some(prefix));
        assert_eq!(triggers[1].status, Activation::Unreachable);
        assert!(triggers[1].initial_only);
        assert_eq!(triggers[2].status, Activation::Witnessed);
        assert_eq!(triggers[2].prefix.as_ref().unwrap().len(), 2);
        assert!(!analysis.passes());
    }
}

#[test]
fn closing_the_trap_or_disabling_the_fair_action_restores_closure() {
    for model in ["repaired", "cut", "cut_step"] {
        let analysis = check(&common::load(MACHINE, model), 2, 100);
        let Analysis::Complete { machine_closed: true, blocked_prefix: None, triggers, .. } =
            &analysis
        else {
            panic!("{model}: {analysis:?}")
        };
        assert_eq!(triggers[0].status, Activation::Witnessed);
        assert_eq!(
            triggers[2].status,
            if model == "cut" { Activation::Unreachable } else { Activation::Witnessed }
        );
    }
}

#[test]
fn a_hit_for_one_instance_does_not_cover_another() {
    let analysis = check(&common::load(MACHINE, "family"), 1, 100);
    let Analysis::Complete { triggers, .. } = &analysis else { panic!("{analysis:?}") };
    assert_eq!(triggers.len(), 3);
    for (i, trigger) in triggers.iter().enumerate() {
        assert_eq!(trigger.instance, Some(i));
        assert_eq!(trigger.bindings, [("i".to_owned(), Value::Int(i as i64 + 1))]);
        assert_eq!(
            trigger.status,
            if i == 2 { Activation::Unreachable } else { Activation::Witnessed }
        );
    }
    assert!(!analysis.passes());
}

#[test]
fn partial_graph_and_fault_after_counting_alternative_are_inconclusive() {
    for (model, limit) in [("trapped", 1), ("fault", 100)] {
        let analysis = check(&common::load(MACHINE, model), 1, limit);
        assert!(matches!(analysis, Analysis::Unknown { .. }), "{analysis:?}");
    }
}

#[test]
fn empty_family_and_unknown_position_do_not_pass_silently() {
    let empty = MACHINE.replace("1..=3", "1..1");
    let nested = MACHINE.replace(
        "all i in 1..=3 { leads_to(fn(s: State) { s.n == i }, State::one) }",
        "eventually(State::one ==> State::two)",
    );
    for (source, expected) in [(empty, Activation::EmptyDomain), (nested, Activation::Unsupported)]
    {
        let analysis = check(&common::load(&source, "family"), 1, 100);
        let Analysis::Complete { machine_closed: true, triggers, .. } = &analysis else {
            panic!("{analysis:?}")
        };
        assert_eq!(triggers.len(), 1);
        assert_eq!(triggers[0].status, expected);
        assert!(!analysis.passes());
    }
}

#[test]
fn closure_is_not_evidence_of_an_antecedent_hit() {
    let source = MACHINE.replace(
        "fn one(self)",
        "fn hidden(self) -> Bool { self.n == 1 ==> self.n == 1 }\n    fn one(self)",
    );
    let source = format!(
        "{source}
        model none {{ ..repaired; properties = []; }}
        model hidden {{ ..repaired; properties = [always(State::hidden)]; }}
        model visible {{ ..repaired; properties = [State::later]; }}
        model mixed {{ ..repaired; properties = [State::later, always(State::hidden)]; }}"
    );
    for model in ["visible", "hidden", "mixed", "none"] {
        let analysis = check(&common::load(&source, model), 1, 100);
        assert!(
            matches!(analysis, Analysis::Complete { machine_closed: true, .. }),
            "{analysis:?}"
        );
        assert_eq!(analysis.passes(), model == "visible", "{model}: {analysis:?}");
        let expected = match model {
            "visible" => Coverage::Witnessed,
            "none" => Coverage::NoApplicableTrigger,
            _ => Coverage::Unsupported,
        };
        assert_eq!(analysis.coverage(), expected);
    }
    // A witnessed antecedent can coexist with a blocked prefix elsewhere.
    let source = format!("{source} model blocked {{ ..trapped; properties = [State::later]; }}");
    let analysis = check(&common::load(&source, "blocked"), 1, 100);
    assert_eq!(analysis.coverage(), Coverage::Witnessed);
    assert_eq!(analysis.policy(), Policy::Failed);
    if let Analysis::Complete { machine_closed, .. } = analysis {
        assert!(!machine_closed);
    }
}

#[test]
fn quantified_domains_cannot_hide_implications_beside_a_witness() {
    let source = format!(
        "{MACHINE}
        fn flag() -> Bool {{ false ==> false }}
        fn indirect() -> Bool {{ flag() }}
        model direct {{ ..repaired; properties = [
            all b in {{false ==> false}} {{ always(State::one ==> State::one) }}
        ]; }}
        model nested {{ ..repaired; properties = [
            State::later, eventually(all b in {{indirect()}} {{ State::one }})
        ]; }}
        model existential {{ ..repaired; properties = [
            State::later, exists b in {{indirect()}} {{ State::one }}
        ]; }}"
    );
    for model in ["direct", "nested", "existential"] {
        let analysis = check(&common::load(&source, model), 1, 100);
        let Analysis::Complete { machine_closed: true, triggers, .. } = &analysis else {
            panic!("{model}: {analysis:?}");
        };
        assert!(
            triggers.iter().any(|t| t.status == Activation::Witnessed),
            "{model}: {analysis:?}"
        );
        assert_eq!(analysis.policy(), Policy::Inconclusive, "{model}: {analysis:?}");
        assert_eq!(analysis.coverage(), Coverage::Unsupported);
        assert_eq!(triggers.len(), 2);
        assert!(triggers.iter().any(|t| t.status == Activation::Unsupported));
    }
}

#[test]
fn a_witness_does_not_cover_an_empty_sibling_domain() {
    let source = MACHINE.replace(
        "all i in 1..=3 { leads_to(fn(s: State) { s.n == i }, State::one) }",
        "all i in 0..=1 { all j in 1..=i { leads_to(fn(s: State) { s.n == j }, State::one) } }",
    );
    let analysis = check(&common::load(&source, "family"), 1, 100);
    let Analysis::Complete { triggers, .. } = &analysis else { panic!("{analysis:?}") };
    assert!(!analysis.passes(), "{analysis:?}");
    assert_eq!(triggers.len(), 2);
    assert_eq!(triggers[0].bindings, [("i".into(), Value::Int(0))]);
    assert_eq!(triggers[0].status, Activation::EmptyDomain);
    assert_eq!(triggers[1].bindings, [("i".into(), Value::Int(1)), ("j".into(), Value::Int(1))]);
    assert_eq!(triggers[1].status, Activation::Witnessed);
}

#[test]
fn early_hit_cannot_hide_later_evaluation_fault_or_a_budget_stop() {
    let source = MACHINE.replace("s.n == i", "s.n == 0 || 1 / (s.n - 2) == i");
    for workers in [1, 2] {
        for (program, limit) in [
            (common::load(&source, "family"), 100),
            (common::load(MACHINE, "repaired"), 1),
            (common::load(MACHINE, "fault"), 100),
        ] {
            let result = check(&program, workers, limit);
            assert!(matches!(result, Analysis::Unknown { .. }), "{result:?}");
            assert_eq!(result.policy(), Policy::Inconclusive);
            assert!(!result.passes());
        }
    }
}

#[test]
fn exclusions_are_explicit() {
    for (source, model, reason) in [
        (include_str!("../../../specs/simple_math.spock"), "seven_values", "stateless"),
        (include_str!("../../../examples/retry_delivery.spock"), "fair_coin", "random"),
        (include_str!("../../../specs/key_value_store.spock"), "medium", "symmetry"),
    ] {
        let result = check(&common::load(source, model), 1, 100);
        assert!(
            matches!(&result, Analysis::Unknown { reason: why } if why.contains(reason)),
            "{result:?}"
        );
        assert!(!result.passes());
    }
}

#[path = "nonvacuity/oracle.rs"]
mod oracle;
