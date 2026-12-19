//! Tests for traits, opaque `any Trait` fields, multi-impl model expansion, and linearity
//! (`&self` borrow vs `self` move). Local non-generic effects use the lift. These tests
//! pin the diagnostics from Vrai's effect checks and handler substitution.

use std::collections::HashMap;

const TOKEN_RING: &str = "
const N: Int;
type Node = 0..N;
type Sent = | Delivered | Lost;

effect Net {
    action init() -> Self;
    fn pending(&self) -> Int;
    spec fn in_flight(&self) -> Set<Node>;
    action send(self, to: Node) -> (Self, Sent);
    action recv(self) -> (Self, Node);
}

struct GoodNet {
    buf: Set<Node>,
}

impl GoodNet {
    fn secret(&self) -> Int { self.buf.len() }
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
}

impl Net for ShittyNet {
    action init() -> Self { ShittyNet { buf: {} } }
    fn pending(&self) -> Int { self.buf.len() }
    spec fn in_flight(&self) -> Set<Node> { self.buf }
    action send(self, to: Node) -> (Self, Sent) {
        any {
            (Self { buf: self.buf | {to} }, Sent::Delivered),
            (self, Sent::Lost),
        }
    }
    action recv(self) -> (Self, Node) {
        let to = one_of(self.buf);
        (Self { buf: self.buf - {to} }, to)
    }
}

struct State {
    has: Map<Node, Bool>,
    net: any Net,
}

impl State {
    action init() -> State {
        let net = Net::init();
        State {
            has: { n -> n == 0 for n: Node },
            net,
        }
    }

    action pass(self, n: Node) -> State {
        require self.has[n];
        require self.net.pending() == 0;
        let (net2, res) = self.net.send((n + 1) % N);
        match res {
            Delivered => Self { ..self, has: self.has.update(n, false), net: net2 },
            Lost => Self { ..self, net: net2 },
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
}

model ring {
    const N = 3;
    type Net = any Net;
    init = State::init;
    next = State::next;
    invariants = [State::one_token];
}

model good_only {
    ..ring;
    type Net = GoodNet;
}
";

fn err(source: &str, model: Option<&str>) -> String {
    spock_types::load("test.spock", source, model).expect_err("expected error").message
}

#[test]
fn models_expand_across_all_trait_implementations() {
    let file = spock_syntax::parse(TOKEN_RING).expect("parses");
    assert_eq!(
        spock_types::models(&file),
        vec!["ring[Net=GoodNet]", "ring[Net=ShittyNet]", "good_only"]
    );

    for m in ["ring[Net=GoodNet]", "ring[Net=ShittyNet]", "good_only"] {
        let prog = spock_types::load("ring.spock", TOKEN_RING, Some(m)).expect("lowers");
        assert_eq!(prog.validate(), Ok(()), "{m}");
        assert_eq!(prog.model.name, m);
    }

    // Bare `ring`, which asks for every implementation, binds none.
    let msg = err(TOKEN_RING, Some("ring"));
    assert!(msg.contains("gives no handler for Net"), "{msg}");

    // Without `type Net = any Net;` a model checks one implementation, the one it names.
    let unpinned = TOKEN_RING.replace("    type Net = any Net;\n", "");
    let file = spock_syntax::parse(&unpinned).expect("parses");
    assert_eq!(spock_types::models(&file), vec!["ring", "good_only"]);
    let msg = err(&unpinned, Some("ring"));
    assert!(msg.contains("gives no handler for Net"), "{msg}");
}

#[test]
fn multiple_traits_expand_as_cartesian_product() {
    let source = "
        effect Net { action init() -> Self; }
        effect Disk { action init() -> Self; }
        struct NetA { x: 0..=1 }
        struct NetB { x: 0..=1 }
        struct DiskA { y: 0..=1 }
        struct DiskB { y: 0..=1 }
        impl Net for NetA { action init() -> Self { NetA { x: 0 } } }
        impl Net for NetB { action init() -> Self { NetB { x: 1 } } }
        impl Disk for DiskA { action init() -> Self { DiskA { y: 0 } } }
        impl Disk for DiskB { action init() -> Self { DiskB { y: 1 } } }
        struct State { net: any Net, disk: any Disk }
        impl State {
            action init() -> State {
                let net = Net::init();
                let disk = Disk::init();
                State { net, disk }
            }
            action next(self) -> State { self }
        }
        model all_combos {
            type Net = any Net;
            type Disk = any Disk;
            init = State::init;
            next = State::next;
        }
    ";
    let file = spock_syntax::parse(source).expect("parses");
    assert_eq!(
        spock_types::models(&file),
        vec![
            "all_combos[Net=NetA, Disk=DiskA]",
            "all_combos[Net=NetA, Disk=DiskB]",
            "all_combos[Net=NetB, Disk=DiskA]",
            "all_combos[Net=NetB, Disk=DiskB]",
        ]
    );
    for m in spock_types::models(&file) {
        let prog = spock_types::load("combo.spock", source, Some(&m)).expect("lowers");
        assert_eq!(prog.validate(), Ok(()));
    }
}

#[test]
fn opacity_forbids_field_access_inherent_methods_concrete_literals_eq_and_spec_fn_in_actions() {
    // 1. Direct field access on `any Net`
    let bad_field = TOKEN_RING.replace("self.net.pending() == 0", "self.net.buf.len() == 0");
    assert!(err(&bad_field, Some("good_only")).contains("this is a Net, a trait"));

    // 2. Calling inherent method `GoodNet::secret` through `any Net`
    let bad_method = TOKEN_RING.replace("self.net.pending() == 0", "self.net.secret() == 0");
    assert!(err(&bad_method, Some("good_only")).contains("this is a Net, a trait"));

    // 3. Sneaking concrete `GoodNet` literal into `net: any Net` field
    let bad_ctor = TOKEN_RING.replace(
        "let net = Net::init();",
        "let net = GoodNet { buf: {} };",
    );
    assert!(err(&bad_ctor, Some("good_only")).contains("GoodNet is a handler"));

    // 4. Comparing opaque `any Net` with `==`
    let bad_eq = TOKEN_RING.replace("self.net.pending() == 0", "self.net == self.net");
    assert!(err(&bad_eq, Some("good_only")).contains("this is a Net, a trait"));

    // 5. Direct `spec fn` call in an action
    let bad_spec = TOKEN_RING.replace("self.net.pending() == 0", "self.net.in_flight().len() == 0");
    assert!(err(&bad_spec, Some("good_only")).contains("is a `spec fn`"));

    // 6. Indirect `spec fn` call through a helper `fn` from an action
    let bad_indirect_spec = TOKEN_RING.replace(
        "require self.net.pending() == 0;",
        "require self.one_token();",
    );
    assert!(err(&bad_indirect_spec, Some("good_only")).contains("is a `spec fn`"));

    // 7. `any Net` inside `Set<any Net>`
    let bad_container = "
        effect Net { action init() -> Self; }
        struct G { x: 0..=1 }
        impl Net for G { action init() -> Self { G { x: 0 } } }
        struct State { nets: Set<any Net> }
        impl State {
            action init() -> State { State { nets: {} } }
            action next(self) -> State { self }
        }
        model m { init = State::init; next = State::next; }
    ";
    assert!(
        err(bad_container, Some("m")).contains("a trait's type is only a struct field's type")
    );

    // 8. `enabled(self.net.recv())` inside an action
    let bad_enabled = TOKEN_RING.replace(
        "require self.net.pending() == 0;",
        "require !enabled(self.net.recv());",
    );
    assert!(err(&bad_enabled, Some("good_only")).contains("this is a Net, a trait"));
}

#[test]
fn linearity_enforces_move_must_use_borrow_and_init_only() {
    // 1. Duplication: calling consuming `self.net.send` twice on `self.net`
    let dup = TOKEN_RING.replace(
        "let (net2, res) = self.net.send((n + 1) % N);",
        "let (net1, _) = self.net.send(n);\n        let (net2, res) = self.net.send((n + 1) % N);",
    );
    assert!(err(&dup, Some("good_only")).contains("that an operation already used"));

    // 2. Borrow after move: `self.net.pending()` after `self.net.send()`
    let borrow_after_move = TOKEN_RING.replace(
        "let (net2, res) = self.net.send((n + 1) % N);",
        "let (net2, res) = self.net.send((n + 1) % N);\n        let p = self.net.pending();",
    );
    assert!(err(&borrow_after_move, Some("good_only")).contains("that an operation already used"));

    // 3. Forgot to replace `net` in `Self { ..self }` on one branch (`Lost => self`)
    let forgot_branch = TOKEN_RING.replace("Lost => Self { ..self, net: net2 },", "Lost => self,");
    assert!(err(&forgot_branch, Some("good_only")).contains("is dropped"));

    // 4. Forgot `net: net2` in struct update (`Self { ..self, has: ... }`)
    let forgot_update = TOKEN_RING.replace(
        "Delivered => Self { ..self, has: self.has.update(n, false), net: net2 },",
        "Delivered => Self { ..self, has: self.has.update(n, false) },",
    );
    assert!(err(&forgot_update, Some("good_only")).contains("is dropped"));

    // 5. Chained move works cleanly (`self.net -> n1 -> n2 -> State.net`)
    let chained = TOKEN_RING.replace(
        "let (net2, res) = self.net.send((n + 1) % N);",
        "let (net1, _) = self.net.send((n + 1) % N);\n        let (net2, res) = net1.send((n + 1) % N);",
    );
    let prog = spock_types::load("chained.spock", &chained, Some("good_only")).expect("chained ok");
    assert_eq!(prog.validate(), Ok(()));

    // 6. Calling `Net::init()` inside an action reachable from `next`
    let ctor_in_next = TOKEN_RING.replace(
        "let (net2, res) = self.net.send((n + 1) % N);",
        "let (net1, res) = self.net.send((n + 1) % N);\n        let net2 = Net::init();",
    );
    let msg = err(&ctor_in_next, Some("good_only"));
    assert!(msg.contains("only the model's `init` makes a Net"), "{msg}");

    // 6b. Even if old net is consumed into a dead state via another action? Pure Net::init() in
    // `next` when `State` wasn't a carrier in `next`? Actually let's test direct `Net::init()`
    // replacing a field in an action that takes no carrier param!
    let ctor_in_next_clean = "
        effect Net { action init() -> Self; action drop_it(self) -> Bool; }
        struct G { x: 0..=1 }
        impl Net for G {
            action init() -> Self { G { x: 0 } }
            action drop_it(self) -> Bool { true }
        }
        struct State { net: any Net }
        impl State {
            action init() -> State { let net = Net::init(); State { net } }
            action next(self) -> State {
                let _ = self.net.drop_it();
                let fresh = Net::init();
                State { net: fresh }
            }
        }
        model m { init = State::init; next = State::next; }
    ";
    // An operation gives the handler back: `drop_it(self) -> Bool` is refused where it is
    // declared, before `Net::init()` in `next` would be.
    assert!(err(ctor_in_next_clean, Some("m")).contains("an operation returns Net"));

    // 7. Moving out of `&self` borrowed receiver is rejected
    let move_from_borrow = "
        effect Net {
            action init() -> Self;
            action send(self) -> (Self, Bool);
        }
        struct G { x: 0..=1 }
        impl Net for G {
            action init() -> Self { G { x: 0 } }
            action send(self) -> (Self, Bool) { (self, true) }
        }
        struct State { net: any Net }
        impl State {
            action init() -> State { let net = Net::init(); State { net } }
            action peek(&self) -> (any Net, Bool) { self.net.send() }
            action next(self) -> State { let (net, b) = self.peek(); State { net } }
        }
        model m { init = State::init; next = State::next; }
    ";
    // `peek` is reached from `next`: a type no model reaches is not refused (F0014 rev 2.12).
    assert!(
        err(move_from_borrow, Some("m")).contains("a trait's type is only a struct field's type")
    );
}

#[test]
fn trait_conformance_errors_are_clear() {
    let missing = "
        effect Net {
            action init() -> Self;
            fn pending(&self) -> Int;
        }
        struct G { x: 0..=1 }
        impl Net for G { action init() -> Self { G { x: 0 } } }
        struct State { net: any Net }
        impl State {
            action init() -> State { let net = Net::init(); State { net } }
            action next(self) -> State { self }
        }
        model m { type Net = G; init = State::init; next = State::next; }
    ";
    assert!(err(missing, Some("m")).contains("G has no function pending, a read of Net"));

    let wrong_self = "
        effect Net {
            action init() -> Self;
            fn pending(&self) -> Int;
        }
        struct G { x: 0..=1 }
        impl Net for G {
            action init() -> Self { G { x: 0 } }
            fn pending(self) -> Int { 0 }
        }
        struct State { net: any Net }
        impl State {
            action init() -> State { let net = Net::init(); State { net } }
            action next(self) -> State { self }
        }
        model m { type Net = G; init = State::init; next = State::next; }
    ";
    assert!(err(wrong_self, Some("m")).contains("G::pending must be the read pending of Net"));

    let no_impls = "
        effect Net { action init() -> Self; }
        struct State { net: any Net }
        impl State {
            action init() -> State { let net = Net::init(); State { net } }
            action next(self) -> State { self }
        }
        model m { init = State::init; next = State::next; }
    ";
    assert!(err(no_impls, Some("m")).contains("model m gives no handler for Net"));
}

#[test]
fn commit_rule_forbids_require_after_consuming_trait_action() {
    let bad = TOKEN_RING.replace(
        "match res {\n            Delivered => Self { ..self, has: self.has.update(n, false), net: net2 },\n            Lost => Self { ..self, net: net2 },\n        }",
        "require res == Sent::Delivered;\n        Self { ..self, has: self.has.update(n, false), net: net2 }",
    );
    let msg = err(&bad, Some("good_only"));
    assert!(msg.contains("`require` after an operation"), "got: {msg}");
}

struct MemFiles(HashMap<&'static str, &'static str>);
impl spock_types::Files for MemFiles {
    fn read(&self, path: &str) -> Result<String, String> {
        self.0.get(path).map(|s| (*s).to_owned()).ok_or_else(|| "missing".into())
    }
    fn identity(
        &self,
        path: &str,
    ) -> Result<spock_types::FileIdentity, spock_types::FileIdentityError> {
        Ok(spock_types::FileIdentity::lexical(path))
    }
}

const DB_MOD: &str = "
        type Key = 0..2;
        type Ack = | Ok | Failed;
        effect Db {
            action init() -> Self;
            action put(self, k: Key) -> (Self, Ack);
            fn has(&self, k: Key) -> Bool;
        }
        struct Mem { keys: Set<Key> }
        impl Db for Mem {
            action init() -> Self { Mem { keys: {} } }
            action put(self, k: Key) -> (Self, Ack) { (Self { keys: self.keys | {k} }, Ack::Ok) }
            fn has(&self, k: Key) -> Bool { k in self.keys }
        }
        struct Flaky { inner: Mem }
        impl Db for Flaky {
            action init() -> Self { let inner = Mem::init(); Flaky { inner } }
            action put(self, k: Key) -> (Self, Ack) {
                any {
                    { let (inner, ack) = self.inner.put(k); (Self { inner }, ack) },
                    (self, Ack::Failed),
                }
            }
            fn has(&self, k: Key) -> Bool { self.inner.has(k) }
        }
    ";

const APP_SRC: &str = "
        use db;
        struct App { db: any db::Db }
        impl App {
            action init() -> App { let d = db::Db::init(); App { db: d } }
            action write(self, k: db::Key) -> App {
                let (d, _) = self.db.put(k);
                App { db: d }
            }
            action next(self) -> App { any k: db::Key { self.write(k) } }
        }
        model app { type db::Db = any db::Db; init = App::init; next = App::next; }
        model pinned { ..app; type db::Db = db::Mem; }
    ";

#[test]
fn cross_module_traits_expand_and_pin_cleanly() {
    let files = MemFiles(HashMap::from([("mem/db.spock", DB_MOD)]));
    let root = spock_types::SourceRoot::infer("mem/app.spock");
    let entry =
        spock_types::Entry { path: "mem/app.spock", source: APP_SRC, root: &root, files: &files };
    let parsed = spock_syntax::parse(APP_SRC).expect("parses");

    let expanded = spock_types::models_in_entry(&parsed, entry);
    assert_eq!(expanded, vec!["app[db::Db=db::Mem]", "app[db::Db=db::Flaky]", "pinned"]);

    for m in &expanded {
        let loaded = spock_types::load_entry(entry, Some(m), spock_types::Constants::Bound)
            .unwrap_or_else(|e| panic!("failed to lower {m}: {e:?}"));
        assert_eq!(loaded.program.validate(), Ok(()));
        // An imported effect keeps its operation marks (F0014): the bound
        // implementation's consuming actions are its operations; `&self` `has` is a read.
        let mut ops: Vec<(String, bool)> = loaded
            .program
            .actions
            .iter()
            .filter_map(|a| {
                a.op.as_ref().map(|op| (format!("{}.{}", op.interface, op.op), op.ctor))
            })
            .collect();
        ops.sort();
        assert_eq!(
            ops,
            [("db::Db.init".to_owned(), true), ("db::Db.put".to_owned(), false)],
            "{m}"
        );
    }
}

/// Vrai's typed checks hold for another module's trait (the walk sees the entry file only).
#[test]
fn cross_module_trait_actions_read_no_handler_state() {
    let files = MemFiles(HashMap::from([("mem/db.spock", DB_MOD)]));
    let root = spock_types::SourceRoot::infer("mem/app.spock");
    let entry =
        spock_types::Entry { path: "mem/app.spock", source: APP_SRC, root: &root, files: &files };
    let peek = APP_SRC.replace(
        "let (d, _) = self.db.put(k);",
        "require self.db.keys == {}; let (d, _) = self.db.put(k);",
    );
    let entry = spock_types::Entry { source: &peek, ..entry };
    let refused = spock_types::load_entry(entry, Some("pinned"), spock_types::Constants::Bound)
        .expect_err("refused");
    assert!(refused[0].message.contains("reads a handler's field"), "{}", refused[0].message);
}

#[test]
fn commit_rule_closes_interprocedural_one_of_and_partial_trait_loopholes() {
    let base = r#"
type Task = 0..=1;
type Ack = | Ok | Failed

effect Db {
    action init() -> Self;
    action put(self, t: Task) -> (Self, Ack);
    action take_any(self) -> (Self, Task);
}

struct Mem { done: Set<Task> }

impl Db for Mem {
    action init() -> Self { Mem { done: {} } }
    action put(self, t: Task) -> (Self, Ack) {
        any {
            (Mem { done: self.done | {t} }, Ack::Ok),
            (self, Ack::Failed),
        }
    }
    action take_any(self) -> (Self, Task) {
        let t = one_of(self.done);
        (Mem { done: self.done - {t} }, t)
    }
}

struct App { db: any Db, seen: Set<Task> }
"#;

    // 1. Direct `require` after consuming trait op -> rejected.
    let direct = format!(
        "{base}
impl App {{
    action init() -> App {{ let db = Db::init(); App {{ db, seen: {{}} }} }}
    action next(self) -> App {{
        let (db, ack) = self.db.put(0);
        require ack == Ack::Ok;
        App {{ db, seen: self.seen | {{0}} }}
    }}
}}
model m {{ type Db = Mem; init = App::init; next = App::next; }}"
    );
    let e = err(&direct, None);
    assert!(e.contains("`require` after an operation"), "{e}");

    // 2. `one_of(dynamic_set)` after consuming trait op -> rejected (empty set would drop failure).
    let one_of_bypass = format!(
        "{base}
impl App {{
    action init() -> App {{ let db = Db::init(); App {{ db, seen: {{}} }} }}
    action next(self) -> App {{
        let (db, ack) = self.db.put(0);
        let x = one_of(if ack == Ack::Ok {{ {{0}} }} else {{ {{}} }});
        App {{ db, seen: self.seen | {{x}} }}
    }}
}}
model m {{ type Db = Mem; init = App::init; next = App::next; }}"
    );
    let e = err(&one_of_bypass, None);
    assert!(e.contains("`one_of` over a set that may be empty after an operation"), "{e}");

    // 3. Helper performs effect, caller `require`s afterwards -> rejected.
    let helper_commits = format!(
        "{base}
impl App {{
    action init() -> App {{ let db = Db::init(); App {{ db, seen: {{}} }} }}
    action do_put(self, t: Task) -> (App, Ack) {{
        let (db, ack) = self.db.put(t);
        (App {{ ..self, db }}, ack)
    }}
    action next(self) -> App {{
        let (app, ack) = self.do_put(0);
        require ack == Ack::Ok;
        app
    }}
}}
model m {{ type Db = Mem; init = App::init; next = App::next; }}"
    );
    let e = err(&helper_commits, None);
    assert!(e.contains("cannot guard with `require`"), "{e}");

    // 4. Caller performs effect, then calls helper containing `require` -> rejected.
    let helper_guards = format!(
        "{base}
action guard_ok(ack: Ack) -> Bool {{
    require ack == Ack::Ok;
    true
}}
impl App {{
    action init() -> App {{ let db = Db::init(); App {{ db, seen: {{}} }} }}
    action next(self) -> App {{
        let (db, ack) = self.db.put(0);
        let _ = guard_ok(ack);
        App {{ db, seen: self.seen | {{0}} }}
    }}
}}
model m {{ type Db = Mem; init = App::init; next = App::next; }}"
    );
    let e = err(&helper_guards, None);
    assert!(e.contains("may fail"), "{e}");

    // 5. Partial second trait op (`take_any`, uses `one_of(set)`) after `put` -> rejected.
    let partial_second = format!(
        "{base}
impl App {{
    action init() -> App {{ let db = Db::init(); App {{ db, seen: {{}} }} }}
    action next(self) -> App {{
        let (db, _) = self.db.put(0);
        let (db2, t) = db.take_any();
        App {{ db: db2, seen: self.seen | {{t}} }}
    }}
}}
model m {{ type Db = Mem; init = App::init; next = App::next; }}"
    );
    let e = err(&partial_second, None);
    assert!(e.contains("may fail"), "{e}");

    // 6. Total second trait op (`put` followed by `put`) + explicit `match` -> ALLOWED!
    let total_second = format!(
        "{base}
impl App {{
    action init() -> App {{ let db = Db::init(); App {{ db, seen: {{}} }} }}
    action next(self) -> App {{
        require !(0 in self.seen);
        let (db, ack) = self.db.put(0);
        let (db2, _) = db.put(1);
        match ack {{
            Ack::Ok => App {{ db: db2, seen: self.seen | {{0}} }},
            Ack::Failed => App {{ ..self, db: db2 }},
        }}
    }}
}}
model m {{ type Db = Mem; init = App::init; next = App::next; }}"
    );
    let file = spock_syntax::parse(&total_second).expect("parses");
    let prog = spock_types::lower(&file, "test.spock", None).expect("total second op allowed");
    prog.validate().expect("validates");
    // An effect trait is substituted before lowering: no trait is left, and the handler's
    // operations carry their op marks.
    assert!(prog.traits.is_empty());
    let put = prog.actions.iter().find(|a| a.name.ends_with("::put")).unwrap();
    assert_eq!(put.op.as_ref().map(|o| (o.interface.as_str(), o.op.as_str())), Some(("Db", "put")));
    // `put` is total, `take_any` uses `one_of(self.rows)` so it is NOT total.
    let put_id = prog.actions.iter().position(|a| a.name.ends_with("::put")).unwrap() as u32;
    let take_id = prog.actions.iter().position(|a| a.name.ends_with("::take_any")).unwrap() as u32;
    assert!(prog.is_total_action(spock_ir::ActionId(put_id)));
    assert!(!prog.is_total_action(spock_ir::ActionId(take_id)));
}

#[cfg(feature = "experimental-ghost-carriers")]
#[test]
fn history_goal_uses_the_bound_imported_implementation() {
    let files = MemFiles(HashMap::from([(
        "mem/db.spock",
        "
        effect Db { action init() -> Self; spec fn pending(&self) -> Bool; }
        struct Mem { count: Int }
        impl Db for Mem {
            action init() -> Mem { Mem { count: 0 } }
            spec fn pending(&self) -> Bool { self.count > 0 }
        }
    ",
    )]));
    let source = "
        use db;
        struct App { #db: any db::Db }
        impl App {
            action init() -> App { let h = db::Db::init(); App { #db: h } }
            action next(self) -> App { self }
        }
        model m {
            type db::Db = db::Mem;
            init = App::init; next = App::next;
            covers = [db::Db::pending];
        }
    ";
    let path = "mem/app.spock";
    let root = spock_types::SourceRoot::infer(path);
    let entry = spock_types::Entry { path, source, root: &root, files: &files };
    let p =
        spock_types::load_entry(entry, Some("m"), spock_types::Constants::Bound).unwrap().program;
    let goal = &p.model.covers[0];
    assert_eq!(goal.name, "db::Db::pending");
    assert_eq!(p.fns[goal.pred.index()].name, "<db::Mem as db::Db>::pending");
}
