//! End-to-end model-checking tests for traits, opaque `any Trait` fields, multi-impl model
//! expansion, and linearity (`&self` vs `self`) across both CPU and VM backends.
//!
//! A trait of the model's file with no type parameters is an effect: the front end substitutes
//! the model's handler before lowering (`spock_types::effects`), so the program has no opaque
//! field and its handler operations carry op marks. SROA, COI and POR therefore leave such a
//! program as it is; the engine lays the handler struct out as its fields instead.

mod common;

use spock_engine::Outcome;

use common::{check_both, load};

const TOKEN_RING: &str = "
const N: Int;
type Node = 0..N;
type Sent = | Delivered | Lost;

trait Net {
    action init() -> Self;
    fn pending(&self) -> Int;
    spec fn in_flight(&self) -> Set<Node>;
    action send(self, to: Node) -> (Self, Sent);
    action recv(self) -> (Self, Node);
}

struct GoodNet {
    buf: Set<Node>,
}

impl Net for GoodNet {
    action init() -> Self { GoodNet { buf: {} } }
    fn pending(&self) -> Int { self.buf.len() }
    spec fn in_flight(&self) -> Set<Node> { self.buf }
    action send(self, to: Node) -> (Self, Sent) {
        (Self { buf: self.buf | {to} }, Sent::Delivered)
    }
    action recv(self) -> (Self, Node) {
        let to = one_of(self.buf);
        (Self { buf: self.buf - {to} }, to)
    }
}

struct ShittyNet {
    buf: Set<Node>,
    dropped: 0..=1,
}

impl Net for ShittyNet {
    action init() -> Self { ShittyNet { buf: {}, dropped: 0 } }
    fn pending(&self) -> Int { self.buf.len() }
    spec fn in_flight(&self) -> Set<Node> { self.buf }
    action send(self, to: Node) -> (Self, Sent) {
        any {
            (Self { ..self, buf: self.buf | {to} }, Sent::Delivered),
            (Self { ..self, dropped: 1 }, Sent::Lost),
        }
    }
    action recv(self) -> (Self, Node) {
        let to = one_of(self.buf);
        (Self { ..self, buf: self.buf - {to} }, to)
    }
}

struct State {
    has: Map<Node, Bool>,
    net: any Net,
    retries: 0..=2,
}

impl State {
    action init() -> State {
        let net = Net::init();
        State {
            has: { n -> n == 0 for n: Node },
            net,
            retries: 0,
        }
    }

    action pass(self, n: Node) -> State {
        require self.has[n];
        require self.net.pending() == 0;
        let (net2, res) = self.net.send((n + 1) % N);
        match res {
            Delivered => Self { ..self, has: self.has.update(n, false), net: net2 },
            Lost => Self {
                ..self,
                net: net2,
                retries: if self.retries < 2 { self.retries + 1 } else { 2 },
            },
        }
    }

    action deliver(self) -> State {
        let (net2, to) = self.net.recv();
        Self { ..self, has: self.has.update(to, true), net: net2 }
    }

    action next(self) -> State {
        any {
            any n: Node { self.pass(n) },
            self.deliver(),
        }
    }

    fn one_token(self) -> Bool {
        let held = { n for n: Node if self.has[n] }.len();
        held + self.net.in_flight().len() == 1
    }

    fn no_retries(self) -> Bool {
        self.retries == 0
    }
}

model ring {
    const N = 3;
    init = State::init;
    next = State::next;
    invariants = [State::one_token];
}

model strict {
    ..ring;
    invariants = [State::one_token, State::no_retries];
}
";

#[test]
fn trait_implementations_check_independently_on_both_backends() {
    // Safety (`one_token`) holds for BOTH GoodNet and ShittyNet.
    let p_good = load(TOKEN_RING, "ring[Net=GoodNet]");
    let p_shitty = load(TOKEN_RING, "ring[Net=ShittyNet]");
    let good = check_both(&p_good);
    assert_eq!(good.outcome, Outcome::Ok);
    assert_eq!(good.distinct, 6);

    let shitty = spock_engine::check(
        &p_shitty,
        &spock_engine::Options { workers: 1, coi: true, ..spock_engine::Options::default() },
    );
    assert_eq!(shitty.outcome, Outcome::Ok);
    // With COI (off by default in vrai), dead `retries` + `dropped` collapse ShittyNet to the
    // same 6 live states.
    assert_eq!(shitty.distinct, good.distinct);
    // Exact unreduced BFS explores retries 0, 1, 2 + dropped flag => strictly more distinct states.
    let exact_shitty = spock_engine::check(
        &p_shitty,
        &spock_engine::Options { workers: 1, ..spock_engine::Options::exact() },
    );
    assert!(
        exact_shitty.distinct > good.distinct,
        "exact_shitty={} good={}",
        exact_shitty.distinct,
        good.distinct
    );

    // `no_retries` passes on GoodNet, and FAILS on ShittyNet!
    let strict_good = check_both(&load(TOKEN_RING, "strict[Net=GoodNet]"));
    assert_eq!(strict_good.outcome, Outcome::Ok);

    let strict_shitty = check_both(&load(TOKEN_RING, "strict[Net=ShittyNet]"));
    assert!(
        matches!(strict_shitty.outcome, Outcome::InvariantViolated { ref name, .. } if name == "State::no_retries"),
        "expected no_retries violation on ShittyNet, got {:?}",
        strict_shitty.outcome
    );
}

#[test]
fn wrapper_impl_composes_over_inner_concrete_impl() {
    let src = "
        type Task = 0..2;
        type Status = | Missing | Open | Done;
        type Ack = | Ok | Failed;

        trait Db {
            action init() -> Self;
            action put(self, t: Task, s: Status) -> (Self, Ack);
            action get(&self, t: Task) -> Status;
        }

        struct Mem { rows: Map<Task, Status> }

        impl Db for Mem {
            action init() -> Self { Mem { rows: { t -> Status::Missing for t: Task } } }
            action put(self, t: Task, s: Status) -> (Self, Ack) {
                (Self { rows: self.rows.update(t, s) }, Ack::Ok)
            }
            action get(&self, t: Task) -> Status { self.rows[t] }
        }

        // Composition over inheritance: Flaky wraps Mem and fails every 2nd write.
        struct Flaky { inner: Mem, calls: 0..2 }

        impl Db for Flaky {
            action init() -> Self {
                let inner = Mem::init();
                Flaky { inner, calls: 0 }
            }
            action get(&self, t: Task) -> Status { self.inner.get(t) }
            action put(self, t: Task, s: Status) -> (Self, Ack) {
                if self.calls == 1 {
                    (Self { ..self, calls: 0 }, Ack::Failed)
                } else {
                    let (inner, ack) = self.inner.put(t, s);
                    (Self { inner, calls: self.calls + 1 }, ack)
                }
            }
        }

        struct App { shown: Map<Task, Status>, finished: Set<Task>, db: any Db }

        impl App {
            action init() -> App {
                let db = Db::init();
                App { shown: { t -> Status::Missing for t: Task }, finished: {}, db }
            }
            action add(self, t: Task) -> App {
                require self.shown[t] == Status::Missing;
                let (db, ack) = self.db.put(t, Status::Open);
                match ack {
                    Ack::Ok => App { ..self, shown: self.shown.update(t, Status::Open), db },
                    Ack::Failed => App { ..self, db },
                }
            }
            action complete(self, t: Task) -> App {
                require self.shown[t] == Status::Open;
                let (db, _) = self.db.put(t, Status::Done); // bug: ack ignored
                App {
                    ..self,
                    shown: self.shown.update(t, Status::Done),
                    finished: self.finished | {t},
                    db,
                }
            }
            action refresh(self, t: Task) -> App {
                let s = self.db.get(t);
                App { ..self, shown: self.shown.update(t, s) }
            }
            action next(self) -> App {
                any t: Task { self.add(t), self.complete(t), self.refresh(t) }
            }
            fn no_zombies(self) -> Bool {
                all t in self.finished { self.shown[t] != Status::Open }
            }
        }

        model app {
            init = App::init;
            next = App::next;
            invariants = [App::no_zombies];
        }
    ";

    let mem = check_both(&load(src, "app[Db=Mem]"));
    assert_eq!(mem.outcome, Outcome::Ok);

    let flaky = check_both(&load(src, "app[Db=Flaky]"));
    match &flaky.outcome {
        Outcome::InvariantViolated { name, trace } => {
            assert_eq!(name, "App::no_zombies");
            assert!(!trace.is_empty());
            // Verify SROA unflattening restored the nested `Flaky { inner: Mem { rows }, calls }` struct!
            for st in trace {
                assert_eq!(st.fields.len(), 3, "App has 3 top-level fields");
                assert!(
                    matches!(st.fields[2], spock_ir::Value::Struct(_, ref inner) if inner.len() == 2),
                    "db field must decode as nested Flaky struct, got {:?}",
                    st.fields[2]
                );
            }
        }
        other => panic!("expected App::no_zombies violation on Flaky wrapper, got {other:?}"),
    }
}

#[test]
fn sroa_flattens_opaque_traits_and_preserves_exact_counts_and_traces() {
    let prog = load(TOKEN_RING, "strict[Net=ShittyNet]");
    // The handler is an effect's (F0014): SROA flattens it as an opaque trait field, its
    // leaves plain fields, and leaves a commit point for each operation it inlines.
    let flat = spock_ir::sroa::flatten_with_handlers(&prog).expect("ShittyNet flattens");
    assert_eq!(flat.program.state_fields().len(), 4, "has, net$buf, net$dropped, retries");
    assert!(flat.program.opaque_fields.is_empty());
    assert!(
        flat.program.actions.iter().any(|a| a.op.as_ref().is_some_and(|op| op.inlined)),
        "commit points stand for the inlined operations"
    );

    // Unflattened report on violation preserves exact 3-field State with nested ShittyNet struct.
    let rep = check_both(&prog);
    match &rep.outcome {
        Outcome::InvariantViolated { name, trace } => {
            assert_eq!(name, "State::no_retries");
            for st in trace {
                assert_eq!(st.fields.len(), 3);
                assert!(
                    matches!(st.fields[1], spock_ir::Value::Struct(_, ref fs) if fs.len() == 2)
                );
            }
        }
        other => panic!("expected no_retries violation, got {other:?}"),
    }
}

#[test]
fn coi_projects_dead_trait_subfields_and_replays_concrete_counterexamples() {
    use spock_engine::{Backend, Options, check_on};

    // 1. `ring[Net=ShittyNet]`: BOTH `retries: 0..=2` and `net$dropped: 0..=1` are dead
    //    (in `ring`, only `one_token` is checked, not `no_retries`). COI projects both away
    //    and cuts distinct states dramatically while preserving `Outcome::Ok`.
    let ring_shitty = load(TOKEN_RING, "ring[Net=ShittyNet]");
    let flat_ring =
        spock_ir::sroa::flatten_with_handlers(&ring_shitty).expect("sroa flattens ShittyNet");
    let coi_ring =
        spock_ir::coi::project_dead_fields(&flat_ring.program).expect("coi projects dead fields");
    assert!(
        coi_ring.dead_fields.iter().any(|n| n == "retries")
            && coi_ring.dead_fields.iter().any(|n| n.ends_with("dropped")),
        "expected dead fields `retries` and `*dropped`, got {:?}",
        coi_ring.dead_fields
    );
    coi_ring.program.validate().expect("COI program validates");

    let base_opts = Options { workers: 1, ..Options::exact() };
    let coi_opts = Options { workers: 1, coi: true, por: false, ..Options::exact() };
    let base_ring = check_on(&ring_shitty, &base_opts, Backend::MachineCode);
    let red_ring = check_on(&ring_shitty, &coi_opts, Backend::MachineCode);
    assert!(matches!(base_ring.outcome, Outcome::Ok));
    assert!(matches!(red_ring.outcome, Outcome::Ok));
    assert!(
        red_ring.distinct * 3 <= base_ring.distinct,
        "COI should reduce distinct states by >=3x ({} vs {})",
        red_ring.distinct,
        base_ring.distinct
    );

    // 2. `strict[Net=ShittyNet]`: `net$dropped: 0..=1` is dead, `retries` is read by `no_retries`.
    //    COI must eliminate `net$dropped`, catch `State::no_retries`, and replay a real nested trace.
    let shitty = load(TOKEN_RING, "strict[Net=ShittyNet]");
    let flat_shitty =
        spock_ir::sroa::flatten_with_handlers(&shitty).expect("sroa flattens ShittyNet");
    let coi_shitty = spock_ir::coi::project_dead_fields(&flat_shitty.program)
        .expect("coi projects net$dropped");
    assert!(
        coi_shitty.dead_fields.iter().any(|n| n.ends_with("dropped")),
        "expected dead subfield `dropped`, got {:?}",
        coi_shitty.dead_fields
    );
    let base_shitty = check_on(&shitty, &base_opts, Backend::MachineCode);
    let red_shitty = check_on(&shitty, &coi_opts, Backend::MachineCode);
    let (base_name, base_trace) = match &base_shitty.outcome {
        Outcome::InvariantViolated { name, trace } => (name, trace),
        other => panic!("expected baseline violation, got {other:?}"),
    };
    let (red_name, red_trace) = match &red_shitty.outcome {
        Outcome::InvariantViolated { name, trace } => (name, trace),
        other => panic!("expected COI violation, got {other:?}"),
    };
    assert_eq!(base_name, red_name);
    assert_eq!(base_trace.len(), red_trace.len(), "COI violation must have shortest trace length");
    for st in red_trace {
        assert_eq!(st.fields.len(), 3, "replayed COI trace must restore full 3-field State");
        assert!(
            matches!(st.fields[1], spock_ir::Value::Struct(_, ref fs) if fs.len() == 2),
            "replayed COI trace must restore nested ShittyNet struct: {:?}",
            st.fields[1]
        );
    }
}

#[test]
fn por_reduces_disjoint_trait_pipelines_and_preserves_violations_deadlocks_and_c3_cycles() {
    use spock_engine::{Backend, Options, check_on};

    // 1. C3-BFS ignoring-problem test: independent invisible cycle `a: 0 <-> 1` alongside a
    //    buggy action `b = true` violating `inv: !self.b`. Without C3-BFS, POR would ignore `b`.
    let cycle_bug = r#"
struct State { a: 0..=1, b: Bool }
impl State {
    action init() -> State { State { a: 0, b: false } }
    action flip_a(self) -> State { Self { ..self, a: 1 - self.a } }
    action trip_b(self) -> State { require !self.b; Self { ..self, b: true } }
    action next(self) -> State { any { self.flip_a(), self.trip_b() } }
    fn inv(self) -> Bool { !self.b }
}
model m { init = State::init; next = State::next; invariants = [State::inv]; deadlock = false; }
"#;
    let p_cycle = load(cycle_bug, "m");
    let por_opts = Options { workers: 1, coi: false, por: true, ..Options::exact() };
    let red_opts = Options { workers: 1, coi: true, por: true, ..Options::exact() };
    for (label, opts) in [("por", &por_opts), ("reduce", &red_opts)] {
        for backend in [Backend::MachineCode, Backend::Vm] {
            let rep = check_on(&p_cycle, opts, backend);
            assert!(
                matches!(&rep.outcome, Outcome::InvariantViolated { name, .. } if name == "State::inv"),
                "C3-BFS ({label}, {backend:?}) must still catch State::inv across cycle: {:?}",
                rep.outcome
            );
        }
    }

    // 2. Deadlock preservation under POR: independent invisible counter `a: 0..=2` + deadlocking
    //    step `done: false -> true` (at `done == true && a == 2`, no action is enabled -> deadlock).
    let deadlock_spec = r#"
struct State { a: 0..=2, done: Bool }
impl State {
    action init() -> State { State { a: 0, done: false } }
    action inc_a(self) -> State { require self.a < 2; Self { ..self, a: self.a + 1 } }
    action finish(self) -> State { require !self.done; Self { ..self, done: true } }
    action next(self) -> State { any { self.inc_a(), self.finish() } }
    fn ok(self) -> Bool { true }
}
model m { init = State::init; next = State::next; invariants = [State::ok]; deadlock = true; }
"#;
    let p_dead = load(deadlock_spec, "m");
    let base_dead =
        check_on(&p_dead, &Options { workers: 1, ..Options::exact() }, Backend::MachineCode);
    let por_dead = check_on(&p_dead, &por_opts, Backend::MachineCode);
    let red_dead = check_on(&p_dead, &red_opts, Backend::MachineCode);
    assert!(matches!(base_dead.outcome, Outcome::Deadlock { .. }));
    assert!(matches!(por_dead.outcome, Outcome::Deadlock { .. }));
    assert!(matches!(red_dead.outcome, Outcome::Deadlock { .. }));
    assert!(
        por_dead.distinct < base_dead.distinct,
        "POR must reduce deadlock search states ({} < {})",
        por_dead.distinct,
        base_dead.distinct
    );

    // 3. Two fields of one effect trait (`left` and `right: any Pipeline`, F0014 rev 2.15)
    //    check, with Leo's state counts.
    let dual_src = include_str!("../../../bench/traits/dual_pipeline_traits.spock");
    for (model, states) in [("dual_8", 972), ("dual_20", 5_292), ("dual_50", 31_212)] {
        let dual = load(dual_src, model);
        let r = check_on(&dual, &Options { workers: 1, ..Options::default() }, Backend::MachineCode);
        assert_eq!((r.outcome, r.distinct), (Outcome::Ok, states), "{model}");
    }
    let p_dual = load(dual_src, "dual_20");
    let base_dual =
        check_on(&p_dual, &Options { workers: 1, ..Options::exact() }, Backend::MachineCode);
    let por_dual = check_on(&p_dual, &por_opts, Backend::MachineCode);
    let por_dual_vm = check_on(&p_dual, &por_opts, Backend::Vm);
    assert!(matches!(base_dual.outcome, Outcome::Ok));
    assert!(matches!(por_dual.outcome, Outcome::Ok));
    assert_eq!(por_dual.distinct, por_dual_vm.distinct);
    assert_eq!(por_dual.generated, por_dual_vm.generated);
    assert!(
        por_dual.distinct * 10 <= base_dual.distinct,
        "POR must reduce dual_20 by >=10x ({} vs {})",
        por_dual.distinct,
        base_dual.distinct
    );

    // Buggy version of dual_8 (`rounds <= 1` violated at round 2):
    let dual_bug_src = dual_src.replace("self.rounds <= 2", "self.rounds <= 1");
    let p_dual_bug = load(&dual_bug_src, "dual_8");
    let por_bug = check_on(&p_dual_bug, &por_opts, Backend::MachineCode);
    match &por_bug.outcome {
        Outcome::InvariantViolated { name, trace } => {
            assert_eq!(name, "State::rounds_bounded");
            assert!(!trace.is_empty());
            for st in trace {
                assert_eq!(st.fields.len(), 5, "trace must have unflattened 5-field State");
            }
        }
        other => panic!("POR must catch rounds_bounded violation: {other:?}"),
    }
}

#[test]
fn coi_and_por_match_exact_bfs_outcomes_across_corpus_and_trait_benchmarks() {
    use spock_engine::{Backend, Options, check_on};
    use std::path::PathBuf;

    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..");
    let cases: &[(&str, Option<&str>)] = &[
        ("specs/tcommit.spock", None),
        ("specs/two_phase.spock", None),
        ("specs/lock_hs.spock", Some("two_procs")),
        ("specs/simple.spock", None),
        ("bench/traits/token_ring_traits.spock", Some("ring_shitty")),
        ("bench/traits/token_ring_traits.spock", Some("ring_audited")),
        ("bench/traits/two_phase_traits.spock", Some("four_rms_audited")),
        ("bench/traits/kv_rpc_traits.spock", Some("kv_3")),
    ];
    let tag = |o: &Outcome| match o {
        Outcome::Ok => "ok".to_owned(),
        Outcome::InvariantViolated { name, .. } => format!("inv:{name}"),
        Outcome::Deadlock { .. } => "deadlock".to_owned(),
        Outcome::AssumptionViolated { name } => format!("assume:{name}"),
        Outcome::PropertyViolated { name, .. } => format!("prop:{name}"),
        Outcome::TemporalViolated { name, .. } => format!("temp:{name}"),
        Outcome::Error { message, .. } => format!("err:{message}"),
    };
    let exact_opts = Options { workers: 2, ..Options::exact() };
    let coi_opts = Options { workers: 2, coi: true, por: false, ..Options::exact() };
    let por_opts = Options { workers: 1, coi: false, por: true, ..Options::exact() };
    let red_opts = Options { workers: 1, coi: true, por: true, ..Options::exact() };

    for &(rel, model) in cases {
        let path = root.join(rel);
        let path_str = path.to_string_lossy().into_owned();
        let src = std::fs::read_to_string(&path).expect("read spec");
        let prog = spock_types::load(&path_str, &src, model)
            .unwrap_or_else(|d| panic!("load {rel}: {}", d.render(&path_str, &src)));
        let base = check_on(&prog, &exact_opts, Backend::MachineCode);
        let base_tag = tag(&base.outcome);
        for (mode, opts) in [("coi", &coi_opts), ("por", &por_opts), ("reduce", &red_opts)] {
            let r = check_on(&prog, opts, Backend::MachineCode);
            assert_eq!(
                tag(&r.outcome),
                base_tag,
                "{rel} ({model:?}) under {mode}: outcome mismatch vs exact BFS"
            );
            assert!(
                r.distinct <= base.distinct,
                "{rel} ({model:?}) under {mode}: distinct {} > exact {}",
                r.distinct,
                base.distinct
            );
        }
    }
}

#[test]
fn coi_and_por_adversarial_edge_cases() {
    use spock_engine::{Backend, Options, check_on};

    let exact_opts = Options { workers: 1, ..Options::exact() };
    let coi_opts = Options { workers: 1, coi: true, por: false, ..Options::exact() };
    let por_opts = Options { workers: 1, coi: false, por: true, ..Options::exact() };

    // 1. Fallible `let` whose binding is only written to a dead `Int` field (or unused):
    //    COI MUST NOT delete the fallible `let` and hide the division-by-zero runtime error!
    let dead_let_div_zero = r#"
struct State { live: 0..=1, dead: Int }
impl State {
    action init() -> State { State { live: 0, dead: 0 } }
    action next(self) -> State {
        let crash = 1 / self.live;
        State { live: 1, dead: crash }
    }
    fn inv(self) -> Bool { self.live <= 1 }
}
model m { init = State::init; next = State::next; invariants = [State::inv]; deadlock = false; }
"#;
    let p1 = load(dead_let_div_zero, "m");
    let b1 = check_on(&p1, &exact_opts, Backend::MachineCode);
    let c1 = check_on(&p1, &coi_opts, Backend::MachineCode);
    assert!(matches!(b1.outcome, Outcome::Error { .. }), "exact must fail: {:?}", b1.outcome);
    assert!(
        matches!(c1.outcome, Outcome::Error { .. }),
        "COI must preserve div/0: {:?}",
        c1.outcome
    );

    // 2. Dead field guarding a branch that raises a runtime error (`1 / 0`):
    //    COI MUST mark `dead` live because it controls reachability of the error!
    let guarded_div_zero = r#"
struct State { live: 0..=1, dead: Bool }
impl State {
    action init() -> State { State { live: 0, dead: false } }
    action next(self) -> State {
        if self.dead {
            let crash = 1 / 0;
            State { live: self.live, dead: crash == 0 }
        } else {
            State { live: self.live, dead: true }
        }
    }
    fn inv(self) -> Bool { self.live == 0 }
}
model m { init = State::init; next = State::next; invariants = [State::inv]; deadlock = false; }
"#;
    let p2 = load(guarded_div_zero, "m");
    let b2 = check_on(&p2, &exact_opts, Backend::MachineCode);
    let c2 = check_on(&p2, &coi_opts, Backend::MachineCode);
    assert!(matches!(b2.outcome, Outcome::Error { .. }), "exact must fail: {:?}", b2.outcome);
    assert!(
        matches!(c2.outcome, Outcome::Error { .. }),
        "COI must preserve guarded div/0: {:?}",
        c2.outcome
    );

    // 3. Dead boolean guarding a Range TypeViolation on another dead field:
    //    COI MUST keep both the guard and the overflowing field live!
    let guarded_range_overflow = r#"
struct State { live: 0..=1, arm: Bool, ctr: 0..=5 }
impl State {
    action init() -> State { State { live: 0, arm: false, ctr: 0 } }
    action next(self) -> State {
        if self.arm {
            State { live: self.live, arm: false, ctr: self.ctr + 10 }
        } else {
            State { live: self.live, arm: true, ctr: self.ctr }
        }
    }
    fn inv(self) -> Bool { self.live == 0 }
}
model m { init = State::init; next = State::next; invariants = [State::inv]; deadlock = false; }
"#;
    let p3 = load(guarded_range_overflow, "m");
    let b3 = check_on(&p3, &exact_opts, Backend::MachineCode);
    let c3 = check_on(&p3, &coi_opts, Backend::MachineCode);
    assert!(
        matches!(&b3.outcome, Outcome::InvariantViolated { name, .. } if name == "State.ctr: 0..=5"),
        "exact must catch range violation: {:?}",
        b3.outcome
    );
    assert!(
        matches!(&c3.outcome, Outcome::InvariantViolated { name, .. } if name == "State.ctr: 0..=5"),
        "COI must preserve guarded range violation: {:?}",
        c3.outcome
    );

    // 4. POR + `max_distinct` budget must NOT miss a depth-1 violation by delaying `trip_b`!
    let bounded_por = r#"
struct State { a: 0..=5, b: Bool }
impl State {
    action init() -> State { State { a: 0, b: false } }
    action inc_a(self) -> State { require self.a < 5; Self { ..self, a: self.a + 1 } }
    action trip_b(self) -> State { require !self.b; Self { ..self, b: true } }
    action next(self) -> State { any { self.inc_a(), self.trip_b() } }
    fn inv(self) -> Bool { !self.b }
}
model m { init = State::init; next = State::next; invariants = [State::inv]; deadlock = false; }
"#;
    let p4 = load(bounded_por, "m");
    let por_bounded =
        Options { workers: 1, por: true, max_distinct: Some(3), ..Options::default() };
    let r4 = check_on(&p4, &por_bounded, Backend::MachineCode);
    assert!(
        matches!(&r4.outcome, Outcome::InvariantViolated { name, .. } if name == "State::inv"),
        "POR with max_distinct=3 must still catch depth-1 violation: {:?}",
        r4.outcome
    );
    // Unbounded POR still catches it AND reduces states when safe.
    let r4_unbounded = check_on(&p4, &por_opts, Backend::MachineCode);
    assert!(
        matches!(&r4_unbounded.outcome, Outcome::InvariantViolated { name, .. } if name == "State::inv")
    );

    // 5. `inductive` invariant referencing an auxiliary field NOT in `invariants`:
    //    COI MUST keep `aux` live and only drop genuinely dead `noise`.
    let ind_aux = r#"
struct State { live: 0..=2, aux: 0..=2, noise: 0..=3 }
impl State {
    action init() -> State { State { live: 0, aux: 0, noise: 0 } }
    action next(self) -> State {
        State {
            live: if self.live < 2 { self.live + 1 } else { 2 },
            aux: if self.aux < 2 { self.aux + 1 } else { 2 },
            noise: if self.noise < 3 { self.noise + 1 } else { 3 },
        }
    }
    fn inv(self) -> Bool { self.live <= 2 }
    fn ind(self) -> Bool { self.live == self.aux }
}
model m {
    init = State::init;
    next = State::next;
    invariants = [State::inv];
    inductive = [State::ind];
    deadlock = false;
}
"#;
    let p5 = load(ind_aux, "m");
    let coi5 = spock_ir::coi::project_dead_fields(&p5).expect("expected `noise` to be dead");
    assert_eq!(coi5.dead_fields, vec!["noise"]);
    assert_eq!(coi5.live_fields, vec![0, 1], "`live` and `aux` must both stay live for `inductive`");
}

/// Effect models whose handler SROA flattens, with a dead handler counter for COI and an
/// independent `tick` for POR: a commit-rule error stays the same error under every
/// reduction, and SROA alone changes nothing at all.
const COMMIT: &str = include_str!("effect_reduce/commit.spock");

#[test]
fn reductions_keep_the_commit_check_on_effect_models() {
    use spock_engine::{Backend, Options, check_on};

    let exact = Options { workers: 1, ..Options::default() };
    let modes = [
        ("coi", Options { coi: true, ..exact }),
        ("por", Options { por: true, ..exact }),
        ("reduce", Options { coi: true, por: true, ..exact }),
    ];
    for model in ["ok", "once", "gap"] {
        let prog = spock_types::load("commit.spock", COMMIT, Some(model))
            .unwrap_or_else(|d| panic!("{}", d.render("commit.spock", COMMIT)));
        assert!(spock_ir::sroa::flatten_with_handlers(&prog).is_some(), "{model}");
        let base = check_both(&prog);
        match (model, &base.outcome) {
            ("ok", Outcome::Ok) => {}
            (_, Outcome::Error { message, .. })
                if model != "ok"
                    && message.contains(&format!("State::deliver_{model} did Net.recv and then took no step")) => {}
            other => panic!("{model}: {other:?}"),
        }
        for (mode, opts) in &modes {
            for backend in [Backend::MachineCode, Backend::Vm] {
                let red = check_on(&prog, opts, backend);
                let same = match (&base.outcome, &red.outcome) {
                    (Outcome::Error { message: a, .. }, Outcome::Error { message: b, .. }) => a == b,
                    (a, b) => a == b,
                };
                assert!(same, "{model} {mode}: {:?} vs {:?}", base.outcome, red.outcome);
                if base.outcome == Outcome::Ok {
                    assert!(red.distinct < base.distinct, "{model} {mode}: {} vs {}", red.distinct, base.distinct);
                }
            }
        }
    }
}
