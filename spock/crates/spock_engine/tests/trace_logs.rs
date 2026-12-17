//! Several logs of one run (RFD0008, slice 3): they match when some behavior of the model
//! matches some interleaving of their events that keeps each log's order and every edge. The
//! answers are worked out by hand, or by a brute-force search over every interleaving of a
//! model written again in Rust, which shares no code with the engine.

use spock_engine::{
    trace::{Cut, LogsReport, Options, Outcome, Search},
    validate, validate_logs,
};
use spock_ir::{ActionId, Edge, Event, Log, Logs, Order, Place, Program, Seen, Trace, Value};

/// Three processes each read a shared counter, then write it back plus one: not atomic.
const RACE: &str = r#"
struct State {
    x: Int,
    ra: Int, rb: Int, rc: Int,
    pa: Int, pb: Int, pc: Int,
}

impl State {
    action init() -> State {
        State { x: 0, ra: 0, rb: 0, rc: 0, pa: 0, pb: 0, pc: 0 }
    }

    action read_a(self) -> State { require self.pa == 0; Self { ..self, ra: self.x, pa: 1 } }
    action write_a(self) -> State { require self.pa == 1; Self { ..self, x: self.ra + 1, pa: 2 } }
    action read_b(self) -> State { require self.pb == 0; Self { ..self, rb: self.x, pb: 1 } }
    action write_b(self) -> State { require self.pb == 1; Self { ..self, x: self.rb + 1, pb: 2 } }
    action read_c(self) -> State { require self.pc == 0; Self { ..self, rc: self.x, pc: 1 } }
    action write_c(self) -> State { require self.pc == 1; Self { ..self, x: self.rc + 1, pc: 2 } }

    action next(self) -> State {
        any {
            self.read_a(), self.write_a(),
            self.read_b(), self.write_b(),
            self.read_c(), self.write_c(),
        }
    }
}

model race {
    init = State::init;
    next = State::next;
    deadlock = false;
}
"#;

fn program() -> Program {
    spock_types::load("race.spock", RACE, Some("race")).expect("the spec")
}

fn action(program: &Program, name: &str) -> ActionId {
    let found = program.actions.iter().position(|a| a.name == name);
    ActionId(found.unwrap_or_else(|| panic!("no action {name}")) as u32)
}

/// What a line sees of the state: `x` only, if anything.
fn sees_x(x: Option<i64>) -> Seen {
    let mut fields = vec![Seen::Unknown; 7];
    if let Some(x) = x {
        fields[0] = Seen::Is(Value::Int(x));
    }
    Seen::Fields(fields)
}

/// A log of process `p` (0, 1, 2): its initial state, then its steps, each `(read, x seen)`.
fn log(program: &Program, p: usize, steps: &[(bool, Option<i64>)]) -> Log {
    let names = ["a", "b", "c"];
    let mut events = vec![Event {
        action: None,
        state: sees_x(Some(0)),
        line: 1,
        stutter: false,
        derived: Seen::Unknown,
        ops: None,
    }];
    for (i, &(read, x)) in steps.iter().enumerate() {
        let name = format!("State::{}_{}", if read { "read" } else { "write" }, names[p]);
        let id = action(program, &name);
        events.push(Event {
            action: Some((id, vec![])),
            state: sees_x(x),
            line: i as u32 + 2,
            stutter: false,
            derived: Seen::Unknown,
            ops: None,
        });
    }
    Log { name: names[p].to_owned(), trace: Trace { events, ..Default::default() } }
}

fn edge(from: (u32, u32), to: (u32, u32)) -> Edge {
    Edge {
        from: Place { log: from.0, event: from.1 },
        to: Place { log: to.0, event: to.1 },
        why: Order::Join(format!("{from:?}->{to:?}")),
    }
}

fn check(program: &Program, logs: &Logs, search: Search) -> LogsReport {
    validate_logs(program, logs, &Options::default(), search)
}

fn both(program: &Program, logs: &Logs) -> (LogsReport, LogsReport) {
    (check(program, logs, Search::Breadth), check(program, logs, Search::Depth))
}

/// The events of a matching behavior, as places, in its order.
fn order(report: &LogsReport) -> Vec<Place> {
    let Outcome::Matches { behavior } = &report.report.outcome else {
        panic!("expected a match: {:?}", report.report.outcome)
    };
    // The initial state matches every log's first event; the rest one event each.
    let firsts = report.places.iter().filter(|p| p.event == 0).copied();
    firsts.chain(behavior[1..].iter().filter_map(|m| m.event).map(|e| report.places[e])).collect()
}

#[test]
fn logs_whose_order_isnt_known_match_in_the_order_that_works() {
    let program = program();
    // a reads 0 and writes 1; b reads 1 and writes 2. Sorted b first, they'd be rejected.
    let a = log(&program, 0, &[(true, Some(0)), (false, Some(1))]);
    let b = log(&program, 1, &[(true, Some(1)), (false, Some(2))]);
    for logs in [vec![b.clone(), a.clone()], vec![a.clone(), b.clone()]] {
        let logs = Logs { logs, edges: vec![], probes: vec![] };
        let (bfs, dfs) = both(&program, &logs);
        for report in [&bfs, &dfs] {
            let order = order(report);
            let names: Vec<_> =
                order.iter().map(|p| (logs.logs[p.log as usize].name.as_str(), p.event)).collect();
            assert_eq!(names[2..], [("a", 1), ("a", 2), ("b", 1), ("b", 2)]);
            assert_eq!(report.report.matched, 6);
        }
    }
}

#[test]
fn an_edge_that_rules_out_every_working_order_is_a_divergence() {
    let program = program();
    let a = log(&program, 0, &[(true, Some(0)), (false, Some(1))]);
    let b = log(&program, 1, &[(true, Some(1)), (false, Some(2))]);
    // b's read must come before a's write: then b can't read 1.
    let logs = Logs { logs: vec![a, b], edges: vec![edge((1, 1), (0, 2))], probes: vec![] };
    let (bfs, dfs) = both(&program, &logs);
    for report in [&bfs, &dfs] {
        let Outcome::Diverges { .. } = &report.report.outcome else {
            panic!("expected a divergence: {:?}", report.report.outcome)
        };
        // Both logs' inits and a's read match; then a's write waits for b's read, which
        // reads 0, not 1.
        assert_eq!(report.report.matched, 3);
        assert_eq!(
            report.frontier,
            vec![Cut { matched: vec![2, 1], states: 1, blocked: vec![1], waiting: vec![0] }]
        );
    }
}

#[test]
fn a_lost_update_is_rejected_whatever_the_order() {
    let program = program();
    // Both read 0 and write 1: a lost update, which this racy spec allows. Both writing 2
    // it doesn't, in any order: past both reads, neither write can match.
    let a = log(&program, 0, &[(true, Some(0)), (false, Some(1))]);
    let b = log(&program, 1, &[(true, Some(0)), (false, Some(1))]);
    let logs = Logs { logs: vec![a, b], edges: vec![], probes: vec![] };
    assert_eq!(both(&program, &logs).0.report.matched, 6);
    let a = log(&program, 0, &[(true, None), (false, Some(2))]);
    let b = log(&program, 1, &[(true, None), (false, Some(2))]);
    let logs = Logs { logs: vec![a, b], edges: vec![], probes: vec![] };
    let (bfs, dfs) = both(&program, &logs);
    for report in [&bfs, &dfs] {
        assert!(matches!(report.report.outcome, Outcome::Diverges { .. }));
        assert_eq!(report.report.matched, 4);
    }
}

#[test]
fn contradicting_edges_are_an_error() {
    let program = program();
    let a = log(&program, 0, &[(true, None), (false, None)]);
    let b = log(&program, 1, &[(true, None), (false, None)]);
    let logs = Logs {
        logs: vec![a, b],
        edges: vec![edge((0, 2), (1, 1)), edge((1, 2), (0, 1))],
        probes: vec![],
    };
    let report = check(&program, &logs, Search::Breadth);
    let Outcome::Error { message, .. } = &report.report.outcome else {
        panic!("expected an error: {:?}", report.report.outcome)
    };
    assert!(message.contains("before itself"), "{message}");
}

#[test]
fn one_log_gives_the_answer_one_trace_does() {
    let program = program();
    let cases: Vec<Vec<(bool, Option<i64>)>> = vec![
        vec![(true, Some(0)), (false, Some(1))],
        vec![(true, Some(0)), (false, Some(2))],
        vec![(true, None), (false, None)],
        vec![(true, Some(3))],
    ];
    for steps in cases {
        let one = log(&program, 0, &steps);
        let alone = validate(&program, &one.trace, &Options::default());
        let logs = Logs { logs: vec![one], edges: vec![], probes: vec![] };
        let (bfs, dfs) = both(&program, &logs);
        assert_eq!(bfs.report.matched, alone.matched);
        assert_eq!(bfs.report.outcome, alone.outcome);
        assert_eq!(dfs.report.matched, alone.matched);
        assert_eq!(
            matches!(dfs.report.outcome, Outcome::Matches { .. }),
            matches!(alone.outcome, Outcome::Matches { .. })
        );
    }
}

/// The race spec again, in plain Rust.
mod brute {
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    pub struct S {
        pub x: i64,
        pub r: [i64; 3],
        pub p: [u8; 3],
    }

    pub const INIT: S = S { x: 0, r: [0; 3], p: [0; 3] };

    /// Every step from `s`: (process, whether a read, the state after).
    pub fn steps(s: S) -> Vec<(usize, bool, S)> {
        let mut out = Vec::new();
        for i in 0..3 {
            let mut t = s;
            match s.p[i] {
                0 => {
                    t.r[i] = s.x;
                    t.p[i] = 1;
                    out.push((i, true, t));
                }
                1 => {
                    t.x = s.r[i] + 1;
                    t.p[i] = 2;
                    out.push((i, false, t));
                }
                _ => {}
            }
        }
        out
    }
}

/// An event of the brute-force check: the process, whether a read (None: unnamed), and x.
#[derive(Clone, Copy, Debug)]
struct Ev {
    p: usize,
    read: Option<bool>,
    x: Option<i64>,
}

/// The most events any order allowed by `preds` matches, and whether all of them.
fn brute_force(logs: &[Vec<Ev>], init_x: &[Option<i64>], preds: &[Vec<(usize, usize)>]) -> usize {
    let n = logs.len();
    if init_x.iter().any(|x| x.is_some_and(|x| x != 0)) {
        return 0;
    }
    // Over cuts, with the set of states at each: every order, exhaustively, by recursion.
    fn go(
        logs: &[Vec<Ev>],
        preds: &[Vec<(usize, usize)>],
        offsets: &[usize],
        cut: &mut Vec<usize>,
        states: Vec<brute::S>,
        best: &mut usize,
    ) {
        let done: usize = cut.iter().sum();
        *best = (*best).max(done + logs.len());
        for l in 0..logs.len() {
            let i = cut[l];
            if i == logs[l].len() {
                continue;
            }
            let ready = preds[offsets[l] + i].iter().all(|&(pl, pe)| cut[pl] >= pe);
            if !ready {
                continue;
            }
            let ev = logs[l][i];
            let mut after = Vec::new();
            for &s in &states {
                if ev.read.is_none() && ev.x.is_none_or(|x| x == s.x) && !after.contains(&s) {
                    after.push(s);
                }
                for (p, read, t) in brute::steps(s) {
                    let named = ev.read.is_none_or(|r| r == read && p == ev.p);
                    if named && ev.x.is_none_or(|x| x == t.x) && !after.contains(&t) {
                        after.push(t);
                    }
                }
            }
            if !after.is_empty() {
                cut[l] += 1;
                go(logs, preds, offsets, cut, after, best);
                cut[l] -= 1;
            }
        }
    }
    let mut offsets = vec![0];
    for l in logs {
        offsets.push(offsets.last().unwrap() + l.len());
    }
    let mut best = 0;
    go(logs, preds, &offsets, &mut vec![0; n], vec![brute::INIT], &mut best);
    best
}

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_f491_4f6c_dd1d)
    }

    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }

    fn chance(&mut self, percent: u64) -> bool {
        self.below(100) < percent
    }
}

#[test]
fn the_answer_is_the_brute_force_one_on_random_logs() {
    let program = program();
    let names = ["a", "b", "c"];
    let mut rng = Rng(0x5eed_1e55_0f10_0095);
    let (mut matches, mut diverges, mut errors) = (0, 0, 0);
    let mut savings = 0;
    for case in 0..400 {
        let n = 2 + rng.below(2) as usize;
        // A real run: a random interleaving, to see the x of each step.
        let mut s = brute::INIT;
        let mut seen: Vec<Vec<(bool, i64)>> = vec![Vec::new(); n];
        loop {
            let steps: Vec<_> = brute::steps(s).into_iter().filter(|(p, ..)| *p < n).collect();
            if steps.is_empty() || rng.chance(10) {
                break;
            }
            let (p, read, t) = steps[rng.below(steps.len() as u64) as usize];
            seen[p].push((read, t.x));
            s = t;
        }
        let mut evs: Vec<Vec<Ev>> = Vec::new();
        let mut init_x = Vec::new();
        let mut logs = Vec::new();
        for (p, steps) in seen.iter().enumerate() {
            let x0 = if rng.chance(90) { None } else { Some(rng.below(2) as i64) };
            init_x.push(x0);
            let mut events = vec![Event {
                action: None,
                state: sees_x(x0),
                line: 1,
                stutter: false,
                derived: Seen::Unknown,
                ops: None,
            }];
            let mut these = vec![Ev { p, read: None, x: x0 }];
            for (i, &(read, x)) in steps.iter().enumerate() {
                let x = if rng.chance(20) { x + rng.below(3) as i64 - 1 } else { x };
                let x = if rng.chance(25) { None } else { Some(x) };
                let named = rng.chance(80);
                let name = format!("State::{}_{}", if read { "read" } else { "write" }, names[p]);
                let action = named.then(|| (action(&program, &name), vec![]));
                events.push(Event {
                    action,
                    state: sees_x(x),
                    line: i as u32 + 2,
                    stutter: false,
                    derived: Seen::Unknown,
                    ops: None,
                });
                these.push(Ev { p, read: named.then_some(read), x });
            }
            logs.push(Log {
                name: names[p].to_owned(),
                trace: Trace { events, ..Default::default() },
            });
            evs.push(these);
        }
        let mut edges = Vec::new();
        for _ in 0..rng.below(3) {
            let (fl, tl) = (rng.below(n as u64) as usize, rng.below(n as u64) as usize);
            if fl == tl || evs[tl].len() < 2 {
                continue;
            }
            let fe = rng.below(evs[fl].len() as u64) as u32;
            let te = 1 + rng.below(evs[tl].len() as u64 - 1) as u32;
            edges.push(edge((fl as u32, fe), (tl as u32, te)));
        }
        let logs = Logs { logs, edges: edges.clone(), probes: vec![] };
        let (bfs, dfs) = both(&program, &logs);
        let movers = check(&program, &logs, Search::ExperimentalMovers);
        if let Outcome::Error { message, .. } = &bfs.report.outcome {
            assert_eq!(movers.report.outcome, bfs.report.outcome, "cycle {case}");
            assert!(message.contains("before itself"), "case {case}: {message}");
            errors += 1;
            continue;
        }
        // Each event's direct predecessors, as (log, events of it that must be matched).
        let total: usize = evs.iter().map(Vec::len).sum();
        let mut offsets = vec![0];
        for l in &evs {
            offsets.push(offsets.last().unwrap() + l.len());
        }
        let mut preds = vec![Vec::new(); total];
        for e in &edges {
            let to = offsets[e.to.log as usize] + e.to.event as usize;
            preds[to].push((e.from.log as usize, e.from.event as usize + 1));
        }
        // The first events of every log are matched before any step: the brute force
        // starts with them consumed, as its cut counts steps.
        let steps: Vec<Vec<Ev>> = evs.iter().map(|l| l[1..].to_vec()).collect();
        let mut step_preds = vec![Vec::new(); total - n];
        let mut k = 0;
        for (l, log) in evs.iter().enumerate() {
            for i in 1..log.len() {
                step_preds[k] = preds[offsets[l] + i]
                    .iter()
                    .map(|&(pl, pe)| (pl, pe.saturating_sub(1)))
                    .collect();
                k += 1;
            }
        }
        let expected = brute_force(&steps, &init_x, &step_preds);
        let all = expected == total;
        if bfs.report.matched != expected {
            for (l, these) in evs.iter().enumerate() {
                eprintln!("log {l}: {these:?}");
            }
            eprintln!("edges {:?}", edges.iter().map(|e| (e.from, e.to)).collect::<Vec<_>>());
            eprintln!("{:?}", bfs.report.outcome);
        }
        assert_eq!(bfs.report.matched, expected, "case {case}");
        assert_eq!(dfs.report.matched, expected, "case {case}: {logs:?}");
        assert_eq!(movers.report.matched, expected, "movers case {case}");
        if !all {
            assert!(matches!(movers.report.outcome, Outcome::Diverges { .. }));
            assert_eq!(movers.frontier, bfs.frontier, "case {case}");
        }
        savings += usize::from(movers.report.most < bfs.report.most);
        for report in [&bfs, &dfs, &movers] {
            assert_eq!(
                matches!(report.report.outcome, Outcome::Matches { .. }),
                all,
                "case {case}: {:?}",
                report.report.outcome
            );
            if all {
                // The witness takes every event once, each log in its order, every edge kept.
                let order = order(report);
                assert_eq!(order.len(), total);
                let mut at = vec![0u32; n];
                for p in &order {
                    assert_eq!(p.event, at[p.log as usize], "case {case}");
                    at[p.log as usize] += 1;
                    for e in &edges {
                        if e.to == *p {
                            assert!(at[e.from.log as usize] > e.from.event, "case {case}");
                        }
                    }
                }
            }
        }
        if all {
            matches += 1;
        } else {
            diverges += 1;
        }
    }
    println!(
        "race oracle: {matches} match, {diverges} diverge, {errors} cycles, {savings} narrower"
    );
    assert_eq!(matches + diverges + errors, 400);
    assert!(matches > 40 && diverges > 40, "{matches} match, {diverges} diverge, {errors} errors");
}

/// Two reads of x by different processes commute; a read and a write of x don't. Worked out
/// by hand: with a = [init, read_a] and b = [init, read_b], breadth first expands the cuts
/// (1,1), (2,1) and (1,2), and the done cut (2,2) is in the next layer. At (1,1) both reads
/// are ready, and read_a commutes with read_b, so the reduced search takes read_a alone:
/// (1,1), (2,1).
#[test]
fn stats_count_the_cuts_and_bound_a_reduction() {
    use spock_engine::{trace::Stats, validate_logs_stats};
    let program = program();
    let reads = Logs {
        logs: vec![log(&program, 0, &[(true, None)]), log(&program, 1, &[(true, None)])],
        edges: vec![],
        probes: vec![],
    };
    let measured = validate_logs_stats(&program, &reads, &Options::default(), Search::Breadth);
    let plain = check(&program, &reads, Search::Breadth);
    assert_eq!(plain.stats, None);
    assert_eq!(measured.report.outcome, plain.report.outcome);
    let expected = Stats {
        cuts: 3,
        pairs: 3,
        widest: 2,
        branching: 1,
        commuting: 1,
        reduced_cuts: 2,
        reduced_pairs: 2,
    };
    assert_eq!(measured.stats, Some(expected));

    // b reads, then writes x. At (1,2) read_a and write_b are ready: read_a then write_b
    // leaves ra = 0, write_b then read_a leaves ra = 1. They don't commute.
    let write = Logs {
        logs: vec![
            log(&program, 0, &[(true, None)]),
            log(&program, 1, &[(true, None), (false, None)]),
        ],
        edges: vec![],
        probes: vec![],
    };
    let measured = validate_logs_stats(&program, &write, &Options::default(), Search::Breadth);
    let stats = measured.stats.expect("stats");
    assert!(matches!(measured.report.outcome, Outcome::Matches { .. }));
    assert_eq!((stats.branching, stats.commuting), (2, 1), "{stats:?}");
    assert!(stats.reduced_pairs < stats.pairs, "{stats:?}");

    let depth = validate_logs_stats(&program, &write, &Options::default(), Search::Depth);
    let stats = depth.stats.expect("stats");
    assert!(matches!(depth.report.outcome, Outcome::Matches { .. }));
    assert_eq!((stats.commuting, stats.reduced_cuts, stats.reduced_pairs), (0, 0, 0));
    assert!(stats.cuts >= 3 && stats.pairs >= stats.cuts, "{stats:?}");
}

// Keep the race's reads, including guards and copies. With only named reads
// the independent Rust oracle cannot take a write either.
fn readers(extra: &str) -> Program {
    let source = RACE
        .replace("self.write_a(),", "")
        .replace("self.write_b(),", "")
        .replace("self.write_c(),", "")
        .replace("deadlock = false;", &format!("deadlock = false; {extra}"))
        .replace(
            "action next(self)",
            "fn safe(self) -> Bool { self.pb == 0 || self.pa == 1 }
            fn ordered(self, post: State) -> Bool { post.pb == 0 || self.pa == 1 }
            action next(self)",
        );
    spock_types::load("race.spock", &source, Some("race")).expect("readers")
}

// Measure only matches with at least two active logs. Rejections may
// restart, and the final report alone would undercount that work.
fn matched_cuts(program: &Program, logs: &Logs) -> (usize, usize) {
    let cuts = |search| {
        let r = spock_engine::validate_logs_stats(program, logs, &Options::default(), search);
        assert!(matches!(r.report.outcome, Outcome::Matches { .. }));
        r.stats.unwrap().cuts
    };
    let full = cuts(Search::Breadth);
    let movers = cuts(Search::ExperimentalMovers);
    assert!(movers < full);
    (full, movers)
}

#[test]
fn movers_agree_on_every_three_reader_combination() {
    let program = readers("");
    // Every product of absent, unobserved x, correct x, wrong x and a
    // repeated (disabled) read. The last two require the full frontier.
    let choices: &[&[(bool, Option<i64>)]] = &[
        &[],
        &[(true, None)],
        &[(true, Some(0))],
        &[(true, Some(1))],
        &[(true, None), (true, None)],
    ];
    let (mut accepted, mut rejected, mut narrower) = (0, 0, 0);
    let (mut full_cuts, mut mover_cuts) = (0, 0);
    for a in choices {
        for b in choices {
            for c in choices {
                let mut logs = Logs::default();
                let mut steps = Vec::new();
                for (p, events) in [a, b, c].into_iter().enumerate() {
                    logs.logs.push(log(&program, p, events));
                    steps
                        .push(events.iter().map(|&(_, x)| Ev { p, read: Some(true), x }).collect());
                }
                let total = logs.logs.iter().map(|l| l.trace.events.len()).sum::<usize>();
                let expected = brute_force(&steps, &[Some(0); 3], &vec![vec![]; total - 3]);
                let full = check(&program, &logs, Search::Breadth);
                let reduced = check(&program, &logs, Search::ExperimentalMovers);
                for r in [&full, &reduced] {
                    assert_eq!(r.report.matched, expected, "{steps:?}");
                    if expected == total {
                        assert_eq!(order(r).len(), total);
                    } else {
                        assert!(matches!(r.report.outcome, Outcome::Diverges { .. }));
                    }
                }
                if expected == total {
                    accepted += 1;
                    if steps.iter().filter(|log| !log.is_empty()).count() >= 2 {
                        let (before, after) = matched_cuts(&program, &logs);
                        full_cuts += before;
                        mover_cuts += after;
                    }
                    narrower += usize::from(reduced.report.most < full.report.most);
                } else {
                    rejected += 1;
                    assert_eq!(full.frontier, reduced.frontier);
                    assert_eq!(full.report.outcome, reduced.report.outcome);
                }
            }
        }
    }
    println!(
        "reader oracle: {accepted} match, {rejected} diverge, {narrower} narrower, cuts on 20 independent matches {full_cuts} -> {mover_cuts}"
    );
    assert_eq!((full_cuts, mover_cuts), (92, 48));
    assert_eq!((accepted, rejected, narrower), (27, 98, 20));
}

#[test]
fn movers_keep_intermediate_violations_and_refusal_probes() {
    let pair = |p: &Program| Logs {
        logs: vec![log(p, 0, &[(true, None)]), log(p, 1, &[(true, None)])],
        ..Logs::default()
    };
    for settings in ["invariants = [State::safe];", "step_properties = [State::ordered];"] {
        let p = readers(settings);
        // a then b passes. b first violates the check, even though a is ready.
        let logs = pair(&p);
        let full = check(&p, &logs, Search::Breadth);
        let reduced = check(&p, &logs, Search::ExperimentalMovers);
        assert!(matches!(
            full.report.outcome,
            Outcome::InvariantViolated { .. } | Outcome::PropertyViolated { .. }
        ));
        assert_eq!(full.report.outcome, reduced.report.outcome);
    }
    let p = readers("");
    let mut logs = pair(&p);
    logs.edges.push(edge((0, 1), (1, 1)));
    logs.probes.push(spock_ir::LogProbe {
        log: 1,
        after: 1,
        event: logs.logs[1].trace.events[1].clone(),
    });
    let full = check(&p, &logs, Search::Breadth);
    assert_eq!(full.probes.len(), 1);
    assert_eq!(check(&p, &logs, Search::ExperimentalMovers).probes, full.probes);
}

#[test]
fn movers_respect_edges_observations_and_the_full_layer_budget() {
    let p = readers("");
    let mut logs = Logs {
        logs: vec![
            log(&p, 0, &[(true, None)]),
            log(&p, 1, &[(true, None)]),
            log(&p, 2, &[(true, None)]),
        ],
        ..Logs::default()
    };
    logs.edges.push(edge((1, 1), (0, 1)));
    let reduced = check(&p, &logs, Search::ExperimentalMovers);
    assert_eq!(order(&reduced)[3].log, 1);
    assert_eq!(reduced.report.most, 1);
    logs.edges.clear();
    // b observes a's write, so a must be first. That order would succeed
    // even if we failed to include the observation in the read set.
    let Seen::Fields(fields) = &mut logs.logs[1].trace.events[1].state else { unreachable!() };
    fields[4] = Seen::Is(Value::Int(1));
    let full = check(&p, &logs, Search::Breadth);
    assert!(full.report.most > 1);
    let actual = check(&p, &logs, Search::ExperimentalMovers);
    assert_eq!(full.report.outcome, actual.report.outcome);
    assert_eq!(full.report.generated, actual.report.generated);

    // A and B commute, but a later event on B's log observes A's write.
    // Looking only at the ready heads would skip the cut with B first.
    let mut later = logs.logs[1].trace.events[1].clone();
    later.line = 3;
    logs.logs[1].trace.events[1] = logs.logs[2].trace.events[1].clone();
    logs.logs[1].trace.events.push(later);
    logs.logs.pop();
    let full = check(&p, &logs, Search::Breadth);
    let actual = check(&p, &logs, Search::ExperimentalMovers);
    assert_eq!(order(&full).len(), 5);
    assert_eq!(full.report.most, 2);
    assert_eq!(actual.report.most, full.report.most);

    // Equal unnamed heads can have many successors. The product of log
    // lengths alone fits the limit, but the full first layer does not.
    let mut logs = Logs::default();
    for i in 0..3 {
        let mut l = log(&p, i, &[(true, None)]);
        l.trace.events[1].action = None;
        logs.logs.push(l);
    }
    let full = check(&p, &logs, Search::Breadth);
    let reduced = check(&p, &logs, Search::ExperimentalMovers);
    assert_eq!(order(&reduced).len(), 6);
    assert!(reduced.report.most < full.report.most);
    let options = Options { max_states: 8 };
    let full = validate_logs(&p, &logs, &options, Search::Breadth);
    let actual = validate_logs(&p, &logs, &options, Search::ExperimentalMovers);
    assert!(matches!(full.report.outcome, Outcome::Error { .. }));
    assert_eq!(actual.report.outcome, full.report.outcome);
}

#[test]
fn equal_events_keep_every_nondeterministic_successor() {
    let p = program();
    // Identical partial observations can stand for different actions or
    // stutters. Compare every one with the original, unrestricted race.
    let mut narrower = 0;
    let (mut full_cuts, mut mover_cuts) = (0, 0);
    for n in 2..=3 {
        for x in [None, Some(0), Some(1), Some(2)] {
            let mut logs = Logs::default();
            let mut steps = Vec::new();
            for i in 0..n {
                let mut l = log(&p, i, &[(true, x)]);
                l.trace.events[1].action = None;
                logs.logs.push(l);
                steps.push(vec![Ev { p: i, read: None, x }]);
            }
            let expected = brute_force(&steps, &vec![Some(0); n], &vec![vec![]; n]);
            let full = check(&p, &logs, Search::Breadth);
            let reduced = check(&p, &logs, Search::ExperimentalMovers);
            for r in [&full, &reduced] {
                assert_eq!(r.report.matched, expected);
                if expected == 2 * n {
                    assert_eq!(order(r).len(), expected);
                } else {
                    assert!(matches!(r.report.outcome, Outcome::Diverges { .. }));
                }
            }
            if expected == 2 * n {
                let (before, after) = matched_cuts(&p, &logs);
                full_cuts += before;
                mover_cuts += after;
            }
            assert_eq!(full.frontier, reduced.frontier);
            narrower += usize::from(reduced.report.most < full.report.most);
        }
    }
    println!(
        "equal-event oracle: 8 verdicts, {narrower} narrower, cuts on 4 matches {full_cuts} -> {mover_cuts}"
    );
    assert_eq!((full_cuts, mover_cuts), (20, 10));
    // With two fully unknown events the final set of ten states is already the widest.
    assert_eq!(narrower, 3);
}
