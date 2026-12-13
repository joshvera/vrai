//! `spock prove` on models with interface operations (F0014): the commit rule's one gap the
//! front end leaves to the run time, a choice over a type after an operation, becomes an
//! obligation that the type has a value; with it discharged, operations are ordinary actions
//! and the reductions apply.

use spock_ir::Step;
use spock_smt::{ProveOptions, ProveOutcome, prove};

/// A counter behind a trait; `tick` bumps it and then chooses a `k: K` to record.
fn spec(decls: &str, model: &str) -> String {
    format!(
        r#"
        {decls}
        effect Counter {{
            action new() -> Self;
            action bump(self) -> (Self, Int);
        }}
        struct Cell {{ v: 0..=3 }}
        impl Counter for Cell {{
            action new() -> Self {{ Cell {{ v: 0 }} }}
            action bump(self) -> (Self, Int) {{
                let v = if self.v < 3 {{ self.v + 1 }} else {{ 0 }};
                (Cell {{ v }}, v)
            }}
        }}
        struct State {{ c: any Counter, last: Int, picks: Int }}
        impl State {{
            action init() -> State {{
                let c = Counter::new();
                State {{ c, last: 0, picks: 0 }}
            }}
            action tick(self) -> State {{
                let (c, v) = self.c.bump();
                any k: K {{ State {{ c, last: v, picks: 1 }} }}
            }}
            action next(self) -> State {{ self.tick() }}
            fn ok(self) -> Bool {{ 0 <= self.last && self.last <= 3 && self.picks <= 1 }}
        }}
        model m {{
            type Counter = Cell;
            init = State::init;
            next = State::next;
            invariants = [State::ok];
            deadlock = false;
            {model}
        }}
        "#
    )
}

fn load(decls: &str, model: &str) -> spock_ir::Program {
    let src = spec(decls, model);
    spock_types::load_abstract("commit.spock", &src, None)
        .unwrap_or_else(|d| panic!("{d:?}\n{src}"))
}

fn outcome(decls: &str, model: &str) -> ProveOutcome {
    prove(&load(decls, model), &ProveOptions::default()).outcome
}

fn commit_error(outcome: &ProveOutcome) -> bool {
    matches!(outcome, ProveOutcome::Error { message, .. }
        if message.contains("State::tick chooses from") && message.contains("commit rule"))
}

#[test]
fn a_choice_over_a_type_with_values_proves() {
    for decls in ["type K = 0..2;", "type K = | A | B;", "type K;", "type K = Bool;"] {
        let o = outcome(decls, "");
        assert!(matches!(o, ProveOutcome::Proved), "{decls}: {o:?}");
    }
    let o = outcome("type K;", "type K = {a};");
    assert!(matches!(o, ProveOutcome::Proved), "{o:?}");
}

#[test]
fn a_choice_over_an_empty_type_after_an_operation_is_an_error() {
    // `spock check` reports "State::tick did Counter.bump and then took no step" here.
    let o = outcome("type K = 0..0;", "");
    assert!(commit_error(&o), "{o:?}");
    // The encoder refuses a type with no atoms before the commit rule comes up.
    let o = outcome("type K;", "type K = {};");
    assert!(
        matches!(&o, ProveOutcome::Error { message, .. } if message.contains("no atoms")),
        "{o:?}"
    );
}

#[test]
fn a_range_over_an_unbound_constant_needs_an_assumption() {
    let decls = "const N: Int; type K = 1..=N; fn n_positive() -> Bool { N >= 1 }";
    let o = outcome(decls, "assumptions = [n_positive];");
    assert!(matches!(o, ProveOutcome::Proved), "{o:?}");
    let o = outcome(decls, "");
    assert!(commit_error(&o), "{o:?}");
}

#[test]
fn a_step_after_an_operation_that_may_fail_is_refused() {
    // The front end refuses `require` after an operation; a program not from it may still
    // have a `Stop` there, and the encoder refuses to read it as an ordinary action.
    let mut p = load("type K = 0..2;", "");
    let tick = p.actions.iter().position(|a| a.name == "State::tick").unwrap();
    fn stop_after_bind(step: &mut Step) -> bool {
        match step {
            Step::Bind { then, .. } => {
                **then = Step::Stop;
                true
            }
            Step::Let { then, .. } | Step::OneOf { then, .. } => stop_after_bind(then),
            _ => false,
        }
    }
    assert!(stop_after_bind(&mut p.actions[tick].body));
    let o = prove(&p, &ProveOptions::default()).outcome;
    assert!(
        matches!(&o, ProveOutcome::Error { message, .. } if message.contains("may take no step")),
        "{o:?}"
    );
}

#[test]
fn only_the_unrestricted_trait_benchmark_can_prove_by_epr_after_sroa() {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../bench/traits/two_phase_traits.spock");
    let src = std::fs::read_to_string(path).unwrap();
    let effect = src.replacen("trait Net {", "effect Net {", 1);
    for (src, opted_in) in [(&src, false), (&effect, true)] {
        for model in ["prove_setnet", "prove_audited"] {
            let p = spock_types::load_abstract(path, src, Some(model)).unwrap();
            assert_eq!(p.has_ops(), opted_in);
            let r = prove(&p, &ProveOptions::default());
            assert!(matches!(r.outcome, ProveOutcome::Proved), "{model}: {:?}", r.outcome);
            // The audited handler's sent_count: 0..=7 requires NV0 before
            // projection. Without that check both still take the EPR path.
            let count = if model == "prove_audited" { 120 } else { 41 };
            assert_eq!((r.obligations, r.proved), (count, count), "{model}");
            let unchecked = prove(&p, &ProveOptions { check_vacuity: false, ..Default::default() });
            assert_eq!(unchecked.outcome, ProveOutcome::Proved);
            assert_eq!((unchecked.obligations, unchecked.proved), (41, 41), "{model}");
        }
    }
}
