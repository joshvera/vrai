//! Enumerate periodic suffixes directly. No SCC or engine predicates.
use spock_engine::nonvacuity::{Activation, Analysis, check};

type Edge = (usize, usize);
const EDGES: [Edge; 6] = [(0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1)];
const ACTIONS: [&[Edge]; 2] = [&[(0, 2), (2, 0)], &[(1, 2)]];

fn fair(loop_states: &[usize], action: &[Edge], strong: bool) -> bool {
    let mut pairs = loop_states.iter().zip(loop_states.iter().cycle().skip(1));
    if pairs.any(|(&u, &v)| action.contains(&(u, v))) {
        return true;
    }
    let disabled = |u: &usize| !action.iter().any(|(from, _)| from == u);
    if strong { loop_states.iter().all(disabled) } else { loop_states.iter().any(disabled) }
}

fn oracle(next: &[Edge], strong: [bool; 2]) -> [bool; 3] {
    let mut good = [false; 3];
    // Each of two fairness clauses needs at most one witness edge or
    // disabled vertex. Paths between those witnesses have length at most
    // two in a recurrent set of three states. A singleton may stutter.
    for length in 1..=6 {
        for mut code in 0..3_usize.pow(length) {
            let cycle: Vec<_> = (0..length)
                .map(|_| {
                    let state = code % 3;
                    code /= 3;
                    state
                })
                .collect();
            let legal = cycle
                .iter()
                .zip(cycle.iter().cycle().skip(1))
                .all(|(&u, &v)| u == v || next.contains(&(u, v)));
            if legal && (0..2).all(|i| fair(&cycle, ACTIONS[i], strong[i])) {
                good[cycle[0]] = true;
            }
        }
    }
    // Add arbitrary finite prefixes, which do not affect either fairness condition.
    for _ in 0..2 {
        for &(from, to) in next {
            good[from] |= good[to];
        }
    }
    good
}

fn action(name: &str, edges: &[Edge]) -> String {
    let mut guard = String::from("false");
    for (u, v) in edges {
        guard.push_str(&format!(" || (self.n == {u} && x == {v})"));
    }
    format!(
        "action {name}(self) -> State {{ any x in 0..=2 {{ require {guard}; State {{ n: x }} }} }}"
    )
}

#[test]
fn joint_fairness_matches_all_three_state_graphs() {
    for mask in 0..64 {
        let next: Vec<_> = EDGES
            .into_iter()
            .enumerate()
            .filter_map(|(i, edge)| (mask & (1 << i) != 0).then_some(edge))
            .collect();
        let source = format!(
            r#"
            struct State {{ n: Int }}
            impl State {{
                action init() -> State {{ any n in 0..=2 {{ State {{ n }} }} }}
                {} {} {}
                fn probes() -> Temporal {{
                    all i in 0..=2 {{ leads_to(fn(s: State) {{ s.n == i }}, fn(s: State) {{ true }}) }}
                }}
            }}
            model m {{
                init = State::init; next = State::next;
                fairness = [weakly_fair(State::a), weakly_fair(State::b)];
                properties = [State::probes];
            }}
        "#,
            action("next", &next),
            action("a", ACTIONS[0]),
            action("b", ACTIONS[1])
        );
        let mut program = crate::common::load(&source, "m");
        for strengths in [[false, false], [false, true], [true, false], [true, true]] {
            for (clause, strong) in program.model.fairness.iter_mut().zip(strengths) {
                clause.strong = strong;
            }
            let expected = oracle(&next, strengths);
            let result = check(&program, 1, 10);
            let Analysis::Complete { machine_closed, fair_states, triggers, .. } = &result else {
                panic!("{result:?}");
            };
            let context = || format!("graph {next:?}, strong {strengths:?}: {result:?}");
            assert_eq!(*machine_closed, expected.iter().all(|b| *b), "{}", context());
            assert_eq!(*fair_states, expected.iter().filter(|b| **b).count(), "{}", context());
            assert_eq!(triggers.len(), 3);
            for (trigger, good) in triggers.iter().zip(expected) {
                let status = if good { Activation::Witnessed } else { Activation::Trapped };
                assert_eq!(trigger.status, status, "{}", context());
            }
        }
    }
}
