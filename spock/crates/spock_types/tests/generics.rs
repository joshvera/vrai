use std::collections::HashMap;
use spock_syntax::{Files, SourceRoot, parse};
use spock_types::{Constants, Entry, load_entry, lower, models, models_in_entry};

fn ok(src: &str) -> spock_ir::Program {
    let file = parse(src).expect("parses");
    match lower(&file, "test.spock", None) {
        Ok(p) => p,
        Err(es) => panic!(
            "expected ok, got:\n{}",
            es.iter().map(|d| d.message.as_str()).collect::<Vec<_>>().join("\n")
        ),
    }
}

fn ok_model(src: &str, model: &str) -> spock_ir::Program {
    let file = parse(src).expect("parses");
    match lower(&file, "test.spock", Some(model)) {
        Ok(p) => p,
        Err(es) => panic!(
            "expected ok for {model}, got:\n{}",
            es.iter().map(|d| d.message.as_str()).collect::<Vec<_>>().join("\n")
        ),
    }
}

fn fail(src: &str) -> String {
    let file = parse(src).expect("parses");
    match lower(&file, "test.spock", None) {
        Ok(_) => panic!("expected error, got ok"),
        Err(es) => es.into_iter().map(|d| d.message).collect::<Vec<_>>().join("\n"),
    }
}

#[test]
fn generic_variant_and_alias_monomorphize_independently() {
    let p = ok(r#"
type Result<T, E> =
    | Ok(T)
    | Err(E)

type Pair<A, B> = (A, B);

struct S {
    a: Result<0..=2, Bool>,
    b: Result<Bool, 0..=2>,
    p: Pair<0..=2, Bool>,
}

impl S {
    action init() -> S {
        S {
            a: Result::<0..=2, Bool>::Ok(0),
            b: Err(1),
            p: (0, true),
        }
    }

    action next(self) -> S {
        match self.a {
            Ok(n) => {
                require n < 2;
                S { ..self, a: Result::Ok(n + 1), b: Ok(true) }
            }
            Err(_) => S { ..self, a: Ok(0) },
        }
    }

    fn inv(self) -> Bool {
        match self.b {
            Ok(flag) => flag || self.p.1,
            Err(code) => code <= 2,
        }
    }
}

model m {
    init = S::init;
    next = S::next;
    invariants = S::inv;
}
"#);
    assert!(p.types.iter().any(|t| t.name.starts_with("Result<")));
}

#[test]
fn generic_struct_and_inherent_impl_monomorphize() {
    ok(r#"
struct Bag<K, V> {
    items: Map<K, V>,
}

impl<K, V> Bag<K, V> {
    fn empty() -> Self {
        Bag { items: {} }
    }

    fn put(self, k: K, v: V) -> Self {
        Self { items: self.items.update(k, v) }
    }

    fn count(self) -> Int {
        self.items.len()
    }
}

struct S {
    bag: Bag<0..=1, Bool>,
}

impl S {
    action init() -> S {
        S { bag: Bag::<0..=1, Bool>::empty() }
    }

    action next(self) -> S {
        S { bag: self.bag.put(0, true) }
    }

    fn ok(self) -> Bool {
        self.bag.count() <= 2
    }
}

model m {
    init = S::init;
    next = S::next;
    invariants = S::ok;
}
"#);
}

#[test]
fn generic_trait_expands_and_checks_both_impls_and_pins() {
    let src = r#"
type Node;
type Msg = | Ping | Pong

trait Net<N, M> {
    action init() -> Self;
    action send(self, to: N, m: M) -> Self;
    action recv(self, at: N) -> (Self, M);
    fn pending(&self) -> Int;
    spec fn flight(&self) -> Set<(N, M)>;
}

struct GoodNet<N, M> {
    msgs: Set<(N, M)>,
}

impl<N, M> Net<N, M> for GoodNet<N, M> {
    action init() -> Self { GoodNet { msgs: {} } }
    action send(self, to: N, m: M) -> Self {
        GoodNet { msgs: self.msgs | {(to, m)} }
    }
    action recv(self, at: N) -> (Self, M) {
        let pair = one_of(self.msgs);
        require pair.0 == at;
        (GoodNet { msgs: self.msgs - {pair} }, pair.1)
    }
    fn pending(&self) -> Int { self.msgs.len() }
    spec fn flight(&self) -> Set<(N, M)> { self.msgs }
}

struct ShittyNet<N, M> {
    msgs: Set<(N, M)>,
}

impl<N, M> Net<N, M> for ShittyNet<N, M> {
    action init() -> Self { ShittyNet { msgs: {} } }
    action send(self, to: N, m: M) -> Self {
        any {
            ShittyNet { msgs: self.msgs | {(to, m)} },
            self,
        }
    }
    action recv(self, at: N) -> (Self, M) {
        let pair = one_of(self.msgs);
        require pair.0 == at;
        (self, pair.1)
    }
    fn pending(&self) -> Int { self.msgs.len() }
    spec fn flight(&self) -> Set<(N, M)> { self.msgs }
}

struct S {
    net: any Net<Node, Msg>,
}

impl S {
    action init() -> S {
        let net = Net::<Node, Msg>::init();
        S { net }
    }

    action next(self) -> S {
        any n: Node {
            any {
                {
                    let net = self.net.send(n, Ping);
                    S { net }
                },
                {
                    let (net, _) = self.net.recv(n);
                    S { net }
                },
            }
        }
    }

    fn inv(self) -> Bool {
        self.net.pending() >= 0 && self.net.flight().len() == self.net.pending()
    }
}

model both {
    type Node = {a, b};
    type Net = any Net;
    init = S::init;
    next = S::next;
    invariants = S::inv;
}

model pinned_full {
    type Node = {a, b};
    type Net<Node, Msg> = GoodNet<Node, Msg>;
    init = S::init;
    next = S::next;
    invariants = S::inv;
}

model pinned_short {
    type Node = {a, b};
    type Net<Node, Msg> = ShittyNet;
    init = S::init;
    next = S::next;
    invariants = S::inv;
}
"#;
    let file = parse(src).expect("parses");
    let ms = models(&file);
    assert_eq!(
        ms,
        vec![
            "both[Net<Node, Msg>=GoodNet]",
            "both[Net<Node, Msg>=ShittyNet]",
            "pinned_full",
            "pinned_short",
        ]
    );
    for m in &ms {
        ok_model(src, m);
    }
}

#[test]
fn typed_let_allows_generic_trait_ctor_without_turbofish() {
    ok(r#"
type Node;

trait Net<N> {
    action init() -> Self;
    action touch(self, n: N) -> Self;
}

struct Bag<N> { seen: Set<N> }

impl<N> Net<N> for Bag<N> {
    action init() -> Self { Bag { seen: {} } }
    action touch(self, n: N) -> Self { Bag { seen: self.seen | {n} } }
}

struct S { net: any Net<Node> }

impl S {
    action init() -> S {
        let net: any Net<Node> = Net::init();
        S { net }
    }
    action next(self) -> S {
        any n: Node {
            let net = self.net.touch(n);
            S { net }
        }
    }
}

model m {
    type Node = {a};
    init = S::init;
    next = S::next;
}
"#);
}

#[test]
fn two_distinct_instantiations_of_same_generic_trait_stay_isolated() {
    let src = r#"
type Ctrl = | Heartbeat
type Data = | Payload

trait Pipe<M> {
    action init() -> Self;
    action push(self, m: M) -> Self;
}

struct Bag<M> { items: Set<M> }

impl<M> Pipe<M> for Bag<M> {
    action init() -> Self { Bag { items: {} } }
    action push(self, m: M) -> Self { Bag { items: self.items | {m} } }
}

struct S {
    ctrl: any Pipe<Ctrl>,
    data: any Pipe<Data>,
}

impl S {
    action init() -> S {
        let ctrl = Pipe::<Ctrl>::init();
        let data = Pipe::<Data>::init();
        S { ctrl, data }
    }
    action next(self) -> S {
        let ctrl = self.ctrl.push(Heartbeat);
        let data = self.data.push(Payload);
        S { ctrl, data }
    }
}

model m {
    init = S::init;
    next = S::next;
}
"#;
    ok(src);

    // Swapping `ctrl` and `data` fields must be rejected!
    let swapped = src.replace("S { ctrl, data }", "S { ctrl: data, data: ctrl }");
    let msg = fail(&swapped);
    assert!(msg.contains("expected") || msg.contains("any Pipe"), "{msg}");
}

#[test]
fn generic_trait_enforces_opacity_linearity_and_commit_rule() {
    let base = r#"
trait Store<V> {
    action init() -> Self;
    action put(self, v: V) -> (Self, Bool);
}

struct Mem<V> { last: Option<V> }

impl<V> Store<V> for Mem<V> {
    action init() -> Self { Mem { last: None } }
    action put(self, v: V) -> (Self, Bool) {
        any {
            (Mem { last: Some(v) }, true),
            (self, false),
        }
    }
}

struct S { db: any Store<0..=2> }
"#;

    // A quantifier's domain alone can reach a declaration with an opaque result.
    let temporal = format!("{base}
fn seeds() -> Set<Mem<0..=2>> {{ {{Mem {{ last: Some(0) }} }} }}
impl S {{
    action init() -> S {{ let db = Store::<0..=2>::init(); S {{ db }} }}
    action next(self) -> S {{ self }}
    fn prop() -> Temporal {{ all h in seeds() {{ always(|s: S| true) }} }}
}}
model m {{ type Store = Mem; init = S::init; next = S::next; properties = [S::prop]; }}");
    ok_model(&temporal.replace("properties = [S::prop];", ""), "m");
    for q in ["all", "exists"] {
        let e = fail_model(&temporal.replace("all h", &format!("{q} h")), "m");
        assert!(e.contains("a result type"), "{e}");
    }

    // 1. Opaque field read rejected (Vrai's typed opacity: an action reads no handler field).
    let opaque_err = fail(&format!(
        "{base}
impl S {{
    action init() -> S {{ let db = Store::<0..=2>::init(); S {{ db }} }}
    action next(self) -> S {{ let _ = self.db.last; self }}
}}
model m {{ init = S::init; next = S::next; }}"
    ));
    assert!(opaque_err.contains("reads a handler's field"), "{opaque_err}");

    // 2. Commit rule after consuming generic trait action rejected.
    let commit_err = fail(&format!(
        "{base}
impl S {{
    action init() -> S {{ let db = Store::<0..=2>::init(); S {{ db }} }}
    action next(self) -> S {{
        let (db, ok) = self.db.put(1);
        require ok;
        S {{ db }}
    }}
}}
model m {{ init = S::init; next = S::next; }}"
    ));
    assert!(commit_err.contains("cannot guard with `require`"), "{commit_err}");

    // 3. `any Trait` inside generic type argument rejected.
    let nested_err = fail(&format!(
        "{base}
type Box<T> = | Wrap(T)
struct Bad {{ b: Box<any Store<0..=2>> }}
impl Bad {{ action init() -> Bad {{ Bad {{ b: Wrap(Store::<0..=2>::init()) }} }} action next(self) -> Bad {{ self }} }}
model m {{ init = Bad::init; next = Bad::next; }}"
    ));
    assert!(nested_err.contains("cannot appear inside"), "{nested_err}");
}

#[test]
fn generic_state_struct_works_as_model_root() {
    ok(r#"
type Node;

struct Ring<N> {
    holder: N,
}

impl<N> Ring<N> {
    action init() -> Self {
        any n: N {
            Ring { holder: n }
        }
    }

    action next(self) -> Self {
        any n: N {
            Self { holder: n }
        }
    }

    fn inv(self) -> Bool {
        self.holder == self.holder
    }
}

model m {
    type Node = {a, b};
    init = Ring::<Node>::init;
    next = Ring::<Node>::next;
    invariants = Ring::<Node>::inv;
}
"#);
}

#[test]
fn cross_module_generic_trait_expands_and_lowers() {
    struct MemFiles(HashMap<String, String>);
    impl Files for MemFiles {
        fn read(&self, path: &str) -> Result<String, String> {
            self.0.get(path).cloned().ok_or_else(|| format!("missing {path}"))
        }
    }
    let net_src = r#"
trait Net<N, M> {
    action init() -> Self;
    action send(self, to: N, m: M) -> Self;
}

struct Good<N, M> { msgs: Set<(N, M)> }

impl<N, M> Net<N, M> for Good<N, M> {
    action init() -> Self { Good { msgs: {} } }
    action send(self, to: N, m: M) -> Self { Good { msgs: self.msgs | {(to, m)} } }
}

struct Lossy<N, M> { msgs: Set<(N, M)> }

impl<N, M> Net<N, M> for Lossy<N, M> {
    action init() -> Self { Lossy { msgs: {} } }
    action send(self, to: N, m: M) -> Self {
        any { Lossy { msgs: self.msgs | {(to, m)} }, self }
    }
}
"#;
    let app_src = r#"
use net;

type Node;
type Msg = | Ping

struct App {
    net: any net::Net<Node, Msg>,
}

impl App {
    action init() -> App {
        let net = net::Net::<Node, Msg>::init();
        App { net }
    }
    action next(self) -> App {
        any n: Node {
            let net = self.net.send(n, Ping);
            App { net }
        }
    }
}

model both {
    type Node = {a};
    type net::Net = any net::Net;
    init = App::init;
    next = App::next;
}
"#;
    let mut map = HashMap::new();
    map.insert("/proj/net.spock".to_owned(), net_src.to_owned());
    map.insert("/proj/app.spock".to_owned(), app_src.to_owned());
    let files = MemFiles(map);
    let root = SourceRoot::new("/proj");
    let app_file = parse(app_src).expect("parses");

    let entry = Entry { path: "/proj/app.spock", source: app_src, root: &root, files: &files };
    let ms = models_in_entry(&app_file, entry);
    assert_eq!(
        ms,
        vec!["both[net::Net<Node, Msg>=net::Good]", "both[net::Net<Node, Msg>=net::Lossy]"]
    );
    for m in &ms {
        load_entry(entry, Some(m), Constants::Bound)
            .unwrap_or_else(|es| panic!("failed for {m}: {es:?}"));
    }
}

/// A generic trait is an effect as a file's own trait is (F0014): its bound implementation's
/// consuming actions are operations, one instance per key is a field `Map<K, any Log<V>>`, and
/// Vrai's checks hold for it.
#[test]
fn generic_trait_instances_are_effects_with_per_key_instances() {
    let src = r#"
type Node = 0..2;
type Val = 0..3;

trait Log<V> {
    action new() -> Self;
    action append(self, x: V) -> Self;
    fn size(&self) -> Int;
}

struct Mem<V> { entries: Seq<V> }

impl<V> Log<V> for Mem<V> {
    action new() -> Self { Mem { entries: [] } }
    action append(self, x: V) -> Self { self.push(x) }
    fn size(&self) -> Int { self.entries.len() }
    // A helper of the implementation, not of the trait.
    action push(self, x: V) -> Self { Mem { entries: self.entries ++ [x] } }
}

struct State { logs: Map<Node, any Log<Val>> }

impl State {
    action init() -> State {
        let h = Log::<Val>::new();
        State { logs: { k -> h for k: Node } }
    }
    action next(self) -> State {
        any k: Node {
            require self.logs[k].size() < 2;
            let h = self.logs[k].append(1);
            State { logs: self.logs.update(k, h) }
        }
    }
    // A property reads the implementation's state.
    fn short(self) -> Bool { all k: Node { self.logs[k].entries.len() <= 2 } }
}

model m { type Log = Mem; init = State::init; next = State::next; invariants = State::short; }
"#;
    let p = ok_model(src, "m");
    let mut ops: Vec<String> = p
        .actions
        .iter()
        .filter_map(|a| a.op.as_ref().map(|op| format!("{}.{}", op.interface, op.op)))
        .collect();
    ops.sort();
    // The instance is named by its argument types, as lowering names it.
    assert_eq!(ops, ["Log<0..=2>.append", "Log<0..=2>.new"]);

    // Vrai's checks: an action reads no handler state, and puts each instance back.
    let peek =
        src.replace("require self.logs[k].size() < 2;", "require self.logs[k].entries == [];");
    assert!(fail_model(&peek, "m").contains("reads a handler's field"));
    let dropped = src.replace("State { logs: self.logs.update(k, h) }", "self");
    assert!(fail_model(&dropped, "m").contains("handler"));
}

/// Two fields of one generic trait (F0014 rev 2.16 for lifted ones): each instance goes back
/// only into the field it came from.
#[test]
fn two_fields_of_one_generic_trait_keep_their_instances_apart() {
    let src = r#"
type Val = 0..2;

trait Log<V> {
    action new() -> Self;
    action append(self, x: V) -> Self;
}

struct Mem<V> { entries: Seq<V> }

impl<V> Log<V> for Mem<V> {
    action new() -> Self { Mem { entries: [] } }
    action append(self, x: V) -> Self { Mem { entries: self.entries ++ [x] } }
}

struct State { n: Int, left: any Log<Val>, right: any Log<Val> }

impl State {
    action init() -> State {
        let a = Log::<Val>::new();
        let b = Log::<Val>::new();
        State { n: 0, left: a, right: b }
    }
    action next(self) -> State {
        require self.n < 2;
        let l = self.left.append(1);
        State { n: self.n + 1, left: l, right: self.right }
    }
}

model m { type Log = Mem; init = State::init; next = State::next; }
"#;
    ok_model(src, "m");
    let swapped = src.replace("left: l, right: self.right", "left: self.right, right: l");
    let message = fail_model(&swapped, "m");
    assert!(message.contains("(State.left)") && message.contains("(State.right)"), "{message}");
}

/// A model binds one implementation of a trait: `spock prove` and `spock check --symbolic`,
/// which leave abstract types abstract, don't pick the first of several either.
#[test]
fn abstract_lowering_binds_no_implementation_a_model_does_not() {
    let src = r#"
trait Net<N> {
    action new() -> Self;
    action send(self, n: N) -> Self;
}
struct Bag<N> { seen: Set<N> }
impl<N> Net<N> for Bag<N> {
    action new() -> Self { Bag { seen: {} } }
    action send(self, n: N) -> Self { Bag { seen: self.seen | {n} } }
}
struct Drop<N> { last: Option<N> }
impl<N> Net<N> for Drop<N> {
    action new() -> Self { Drop { last: None } }
    action send(self, n: N) -> Self { Drop { last: Some(n) } }
}
struct S { net: any Net<0..2> }
impl S {
    action init() -> S { let net = Net::<0..2>::new(); S { net } }
    action next(self) -> S { let net = self.net.send(1); S { net } }
}
model m { init = S::init; next = S::next; }
model pinned { ..m; type Net = Bag; }
"#;
    let file = parse(src).expect("parses");
    let abstract_load = |model: &str| {
        let root = SourceRoot::infer("test.spock");
        let entry =
            Entry { path: "test.spock", source: src, root: &root, files: &spock_types::Disk };
        load_entry(entry, Some(model), Constants::Abstract)
    };
    let refused = abstract_load("m").expect_err("no implementation is bound");
    assert!(refused[0].message.contains("has multiple implementations"), "{}", refused[0].message);
    assert!(abstract_load("pinned").is_ok());
    assert!(lower(&file, "test.spock", Some("m")).is_err());
}

fn fail_model(src: &str, model: &str) -> String {
    let file = parse(src).expect("parses");
    match lower(&file, "test.spock", Some(model)) {
        Ok(_) => panic!("expected error, got ok"),
        Err(es) => es.into_iter().map(|d| d.message).collect::<Vec<_>>().join("\n"),
    }
}
