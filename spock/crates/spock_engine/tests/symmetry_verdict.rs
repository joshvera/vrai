//! RFD0007. Compare the museum corpus pair with a separate, unreduced BFS.
//! Each visitor owns one bit. No engine states, transitions or keys enter the reference.
use std::collections::{HashSet, VecDeque};

use spock_engine::{Backend, Options, Outcome, check_on};

const MUSEUM: &str = include_str!("../../../examples/museum_capacity.spock");

#[derive(Debug, PartialEq, Eq)]
enum Verdict {
    Safe,
    OverCapacity(usize),
}

fn exhaustive(ticketed: bool) -> (Verdict, usize) {
    let mut seen = HashSet::from([0u8]);
    let mut queue = VecDeque::from([(0u8, 0)]);
    while let Some((inside, depth)) = queue.pop_front() {
        if inside.count_ones() > 2 {
            return (Verdict::OverCapacity(depth), seen.len());
        }
        for visitor in [1, 2, 4] {
            // A visitor inside can leave. Otherwise the turnstile controls entry.
            if inside & visitor == 0 && ticketed && inside.count_ones() == 2 {
                continue;
            }
            let next = inside ^ visitor;
            if seen.insert(next) {
                queue.push_back((next, depth + 1));
            }
        }
    }
    (Verdict::Safe, seen.len())
}

fn compare(model: &str, ticketed: bool) {
    let (expected, concrete) = exhaustive(ticketed);
    let program = spock_types::load("museum_capacity.spock", MUSEUM, Some(model)).unwrap();
    program.validate().unwrap();
    assert_eq!(program.model.symmetry.len(), 1);
    assert!(program.model.view.is_none());
    let options = Options { workers: 1, ..Options::exact() };
    let report = check_on(&program, &options, Backend::Vm);
    assert!(report.unchecked.is_empty());
    let actual = match report.outcome {
        Outcome::Ok => Verdict::Safe,
        Outcome::InvariantViolated { name, trace } if name == "State::fits" => {
            Verdict::OverCapacity(trace.len() - 1)
        }
        other => panic!("{model}: unexpected outcome {other:?}"),
    };
    println!("{model}: {concrete} concrete, {} reduced, {actual:?}", report.distinct);
    assert_eq!(actual, expected, "{model}: reduced {actual:?}, exhaustive {expected:?}");
    // One orbit per occupancy, including the first violating occupancy.
    assert_eq!(report.distinct, if ticketed { 3 } else { 4 });
}

#[test]
fn ticketed_entry() {
    compare("ticketed_entry", true);
}

#[test]
fn open_door() {
    compare("open_door", false);
}
