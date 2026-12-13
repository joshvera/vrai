//! F0014 compatibility controls. These sources use public syntax and the real module loader.
use spock_types::{Constants, Disk, Entry, SourceRoot};

const CELL: &str = "trait Cell { action new() -> Self; action put(self, x: Bool) -> Self; }
struct Bit { v: Bool }
impl Cell for Bit {
    action new() -> Self { Bit { v: false } }
    action put(self, x: Bool) -> Self { Bit { v: x } }
}";
const SWAP: &str = "
struct S { a: any Cell, b: any Cell }
impl S {
    action init() -> S { let a = Cell::new(); let b = Cell::new(); S { a, b } }
    action next(self) -> S { let x = self.a.put(true); S { a: self.b, b: x } }
}
model m { type Cell = Bit; init = S::init; next = S::next; }";
const GENERIC: &str = "trait Cell<T> { action new() -> Self; action put(self, x: T) -> Self; }
struct Bit { v: Bool }
impl Cell<Bool> for Bit {
    action new() -> Self { Bit { v: false } }
    action put(self, x: Bool) -> Self { Bit { v: x } }
}
struct S { a: any Cell<Bool>, b: any Cell<Bool> }
impl S {
    action init() -> S { let a = Cell::<Bool>::new(); let b = Cell::<Bool>::new(); S { a, b } }
    action next(self) -> S { let x = self.a.put(true); S { a: self.b, b: x } }
}
model m { type Cell = Bit; init = S::init; next = S::next; }";

fn load(source: &str) -> Result<spock_ir::Program, String> {
    let path = "tests/opt_in/main.spock";
    let root = SourceRoot::infer(path);
    let entry = Entry { path, source, root: &root, files: &Disk };
    spock_types::load_entry(entry, Some("m"), Constants::Bound)
        .map(|l| l.program)
        .map_err(|e| e[0].message.clone())
}

fn pair(plain: &str, effect: &str, interface: &str, lifted: bool) {
    let ordered = |s: &str| s.replace("a: self.b, b: x", "a: x, b: self.b");
    for source in [plain, &ordered(plain)] {
        let p = load(source).unwrap();
        assert_eq!(p.validate(), Ok(()));
        assert!(p.actions.iter().all(|a| a.op.is_none()), "{interface} was marked");
    }
    let expected = if lifted {
        "a must get the Cell the last operation on it returned".to_owned()
    } else {
        format!(
            "a handler of {interface} (S.b) goes where {interface} (S.a)'s is: a trait's handler is only an operation's receiver, a state's field, or the state an action yields, once on each path (F0014)"
        )
    };
    assert_eq!(load(effect).unwrap_err(), expected);
    let p = load(&ordered(effect)).unwrap();
    let mut ops: Vec<_> = p
        .actions
        .iter()
        .filter_map(|a| a.op.as_ref())
        .map(|o| (o.interface.as_str(), o.op.as_str(), o.ctor))
        .collect();
    ops.sort();
    assert_eq!(ops, [(interface, "new", true), (interface, "put", false)]);
}

#[test]
fn local_swap() {
    let plain = format!("{CELL}{SWAP}");
    pair(&plain, &plain.replacen("trait", "effect", 1), "Cell", true);
}

#[test]
fn generic_swap() {
    pair(GENERIC, &GENERIC.replacen("trait", "effect", 1), "Cell<Bool>", false);
}

#[test]
fn imported_swap() {
    pair(&format!("use plain::*;{SWAP}"), &format!("use opted::*;{SWAP}"), "opted::Cell", false);
}

#[test]
fn law_belongs_to_a_plain_trait() {
    let source = "trait Max { fn max(self, o: Self) -> Self; law idem(a: Self) { a.max(a) == a } }
impl Max for Bool { fn max(self, o: Bool) -> Bool { self || o } }
struct S { v: Bool }
impl S { action init() -> S { S { v: false } } action next(self) -> S { self } }
model m { init = S::init; next = S::next; }";
    let laws = spock_types::load("t.spock", source, Some("m_laws")).unwrap();
    assert_eq!(laws.model.invariants.len(), 1);
    assert!(laws.actions.iter().all(|a| a.op.is_none()));
    assert_eq!(
        load(&source.replacen("trait", "effect", 1)).unwrap_err(),
        "Max is an effect, which has no laws: a trait of `fn`s and laws is `trait Max`"
    );
}

#[test]
fn mixed_declarations_are_rejected_before_substitution() {
    let ordered = SWAP.replace("a: self.b, b: x", "a: x, b: self.b");
    load(&format!("{CELL}{ordered}")).unwrap();
    for source in [
        format!("effect Cell {{ action new() -> Self; }}\n{CELL}{ordered}"),
        format!("{CELL}\neffect Cell {{ action new() -> Self; }}{ordered}"),
    ] {
        assert_eq!(load(&source).unwrap_err(), "Cell is declared as both trait and effect");
    }
}

#[test]
fn opaque_plain_fields_stay_private_even_in_properties() {
    let source = format!("{CELL}{SWAP}")
        .replace("a: self.b, b: x", "a: x, b: self.b")
        .replace("impl S {", "impl S { fn prop(self) -> Bool { self.a.v }")
        .replace("model m {", "model m { invariants = S::prop;");
    assert_eq!(
        load(&source).unwrap_err(),
        "`any Cell` is opaque; its fields cannot be read directly"
    );
    load(&source.replacen("trait", "effect", 1)).unwrap();
}

#[test]
fn keyed_instances_require_effect() {
    let source = format!(
        "{CELL}
struct S {{ cells: Map<Bool, any Cell> }}
impl S {{
    action init() -> S {{ let h = Cell::new(); S {{ cells: {{ k -> h for k: Bool }} }} }}
    action next(self) -> S {{ self }}
}}
model m {{ type Cell = Bit; init = S::init; next = S::next; }}"
    );
    assert_eq!(
        load(&source).unwrap_err(),
        "`any Cell` cannot appear inside `Map`; store it directly in a struct field"
    );
    load(&source.replacen("trait", "effect", 1)).unwrap();
}

#[test]
fn separate_interfaces_keep_separate_rules() {
    let source = format!(
        "use opted;
{CELL}{SWAP}"
    )
    .replace("struct S {", "struct S { c: any opted::Cell,")
    .replace("S { a, b }", "let c = opted::Cell::new(); S { a, b, c }")
    .replace("S { a: self.b", "let c = self.c.put(true); S { c, a: self.b")
    .replace("model m {", "model m { type opted::Cell = opted::Bit;");
    let p = load(&source).unwrap();
    let marks: Vec<_> =
        p.actions.iter().filter_map(|a| a.op.as_ref()).map(|m| m.interface.as_str()).collect();
    assert_eq!(marks, ["opted::Cell", "opted::Cell"]);
}

#[test]
fn imports_cannot_change_the_kind_of_a_local_binding() {
    let ordered = SWAP.replace("a: self.b, b: x", "a: x, b: self.b");
    let local = CELL.replacen("trait", "effect", 1).replace("Bit", "Local");
    let source = format!("use plain::*;\n{local}{}", ordered.replace("Bit", "Local"));
    for imports in ["use plain::*; use opted::*;", "use opted::*; use plain::*;"] {
        assert_eq!(
            load(&format!("{imports}{ordered}")).unwrap_err(),
            "Cell is bound as both trait and effect"
        );
    }
    for import in ["use plain::*;", "use plain::{Cell as Alias, Cell};", "use plain::Cell;"] {
        let collision = source.replace("use plain::*;", import);
        assert_eq!(load(&collision).unwrap_err(), "Cell is bound as both trait and effect");
    }
}

#[test]
fn plain_impls_cannot_add_handler_helpers() {
    for (plain, key) in [(format!("{CELL}{SWAP}"), "Cell"), (GENERIC.to_owned(), "Cell<Bool>")] {
        let source = plain
            .replace("a: self.b, b: x", "a: x, b: self.b")
            .replace("for Bit {", "for Bit { fn secret(&self) -> Bool { self.v }");
        assert_eq!(
            load(&source).unwrap_err(),
            format!("`secret` is not a member of trait `{key}`")
        );
        load(&source.replacen("trait", "effect", 1)).unwrap();
    }
}

#[test]
fn plain_opaque_actions_still_commit_and_move() {
    let ordered = format!("{CELL}{SWAP}").replace("a: self.b, b: x", "a: x, b: self.b");
    for (bad, expected) in [
        (
            "require false;",
            "cannot guard with `require` after consuming trait action `<Bit as Cell>::put`; handle its result explicitly with `match` or `if`",
        ),
        ("let y = self.a.put(false);", "use of moved value `self.a`"),
    ] {
        let source = ordered.replace("S { a: x", &format!("{bad} S {{ a: x"));
        let error = load(&source).unwrap_err();
        assert_eq!(error, expected);
    }
}

#[test]
fn unpinned_plain_models_expand_across_implementations() {
    let other = CELL.split_once("struct Bit").unwrap().1.replace("Bit", "Other");
    let plain = format!("{CELL}\nstruct Other{other}{SWAP}").replace("type Cell = Bit;", "");
    let models = |s: &str| spock_types::models(&spock_syntax::parse(s).unwrap());
    assert_eq!(models(&plain), ["m[Cell=Bit]", "m[Cell=Other]"]);
    for name in models(&plain) {
        let p = spock_types::load("t.spock", &plain, Some(&name)).unwrap();
        assert_eq!(p.model.name, name);
        assert!(!p.has_ops());
    }
    let effect = plain.replacen("trait", "effect", 1);
    assert_eq!(models(&effect), ["m"]);
}

#[test]
fn a_pure_local_cannot_hide_an_imported_effect() {
    for import in ["use opted::*;", "use opted::Cell;", "use opted::{Cell as C};"] {
        let name = if import.ends_with("as C};") { "C" } else { "Cell" };
        let source = format!(
            "{import}
trait {name} {{ fn value(self) -> Bool; }}
struct S {{ x: Bool }}
impl S {{ action init() -> S {{ S {{ x: false }} }} action next(self) -> S {{ self }} }}
model m {{ init = S::init; next = S::next; }}"
        );
        assert_eq!(load(&source).unwrap_err(), format!("{name} is bound as both trait and effect"));
    }
}

#[test]
fn an_enumeration_names_the_same_resolved_interface_on_both_sides() {
    let local = format!("{CELL}{SWAP}").replace("a: self.b, b: x", "a: x, b: self.b");
    for source in [
        format!("use opted;{local}").replace("= Bit;", "= any opted::Cell;"),
        format!("use opted::Cell as E;{local}").replace("= Bit;", "= any E;"),
        format!("use plain;{local}").replace("= Bit;", "= any plain::Cell;"),
        format!("use opted;{GENERIC}").replace("= Bit;", "= any opted::Cell;"),
        format!("use plain;{local}")
            .replacen("trait", "effect", 1)
            .replace("= Bit;", "= any plain::Cell;"),
        GENERIC.replace("= Bit;", "= any Cell<Bool>;"),
    ] {
        assert_eq!(
            load(&source).unwrap_err(),
            "enumeration of Cell must name the same interface on both sides"
        );
    }
    let alias = format!("use plain; use plain::Cell as C;{}", SWAP.replace("Cell", "C"))
        .replace("= Bit;", "= any plain::Cell;");
    load(&alias).unwrap();
    let missing = alias.replace("use plain;", "use plain as other;");
    assert_eq!(
        load(&missing).unwrap_err(),
        "enumeration of C must name the same interface on both sides"
    );
}
