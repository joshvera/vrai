//! #319, RFD0006. Renaming a fairness action's state parameter must preserve
//! which steps count as changing the current state.

mod common;

use spock_engine::{Backend, Options, Outcome, Value, check_on};

fn source(fairness: &str) -> String {
    format!(
        "struct State {{ done: Bool }}
         impl State {{
             action init() -> State {{ State {{ done: false }} }}
             action next(self) -> State {{ State {{ done: true }} }}
             action stay(self) -> State {{ self }}
             action finish(self) -> State {{ require !self.done; self.next() }}
             fn finishes() -> Temporal {{ eventually(fn(t: State) {{ t.done }}) }}
         }}
         model m {{
             init = State::init; next = State::next;
             fairness = [{fairness}];
             properties = [State::finishes];
         }}"
    )
}

fn check(param: &str, receiver: &str, action: &str, backend: Backend) -> Outcome {
    let fairness = format!(
        "all s in {{ State {{ done: true }} }} {{
             weakly_fair(fn({param}: State) {{ {receiver}.{action}() }})
         }}"
    );
    let program = common::load(&source(&fairness), "m");
    let options = Options { workers: 1, ..Options::exact() };
    let report = check_on(&program, &options, backend);
    assert!(report.unchecked.is_empty());
    assert_eq!(report.distinct, 2);
    report.outcome
}

fn initial_stutter(outcome: Outcome) {
    let Outcome::TemporalViolated { trace, ending, .. } = outcome else {
        panic!("expected a counterexample stuttering at the initial state, got {outcome:?}");
    };
    assert_eq!(trace.len(), 1);
    assert_eq!(trace[0].fields, [Value::Bool(false)]);
    assert_eq!(ending.back_to(trace.len()), Some(0));
}

#[test]
fn distinct_names_use_the_current_state() {
    for backend in [Backend::Vm, Backend::MachineCode] {
        initial_stutter(check("t", "t", "stay", backend));
        assert_eq!(check("t", "t", "finish", backend), Outcome::Ok);
    }
}

#[test]
fn an_explicit_outer_reference_uses_the_quantified_state() {
    for backend in [Backend::Vm, Backend::MachineCode] {
        // s.done is true, so s.stay() yields the finished state and s.finish() is disabled.
        assert_eq!(check("t", "s", "stay", backend), Outcome::Ok);
        initial_stutter(check("t", "s", "finish", backend));
    }
}

#[test]
fn fairness_of_staying_still_allows_stuttering_in_the_vm() {
    initial_stutter(check("s", "s", "stay", Backend::Vm));
}

#[test]
fn fairness_of_staying_still_allows_stuttering_in_machine_code() {
    initial_stutter(check("s", "s", "stay", Backend::MachineCode));
}

#[test]
fn fairness_of_finishing_requires_progress_in_the_vm() {
    assert_eq!(check("s", "s", "finish", Backend::Vm), Outcome::Ok);
}

#[test]
fn fairness_of_finishing_requires_progress_in_machine_code() {
    assert_eq!(check("s", "s", "finish", Backend::MachineCode), Outcome::Ok);
}

// A named list of fairness clauses shares the surrounding scope. A quantifier
// binds its name only in the clause that declares it.
fn named_list(first: &str) -> Result<(), String> {
    let spec = format!(
        "fn duties() -> Fairness {{
             [{first}, weakly_fair(fn(t: State) {{ outer.stay() }})]
         }}
         {}",
        source("duties")
    );
    spock_types::load("scope.spock", &spec, Some("m")).map(|_| ()).map_err(|e| e.message)
}

#[test]
fn an_unknown_fairness_receiver_is_rejected() {
    assert_eq!(named_list("weakly_fair(State::next)").unwrap_err(), "there's no outer here");
}

#[test]
fn a_quantified_name_is_local_to_its_fairness_clause() {
    let first = "all outer in { State { done: true } } { weakly_fair(State::next) }";
    assert_eq!(named_list(first).unwrap_err(), "there's no outer here");
}

#[test]
fn a_nested_quantifier_restores_the_enclosing_binding() {
    let spec = source(
        "all outer in { State { done: true } } {
            [
                all outer in { true } { weakly_fair(State::stay) },
                weakly_fair(fn(t: State) { outer.stay() }),
            ]
        }",
    );
    let program = common::load(&spec, "m");
    assert_eq!(program.validate(), Ok(()));
    assert_eq!(program.model.fairness.len(), 2);
    assert_eq!(common::check_both(&program).outcome, Outcome::Ok);
}
