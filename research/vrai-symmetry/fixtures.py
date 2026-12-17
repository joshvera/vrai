"""V1 fixture bytes. Kinds 0,1 are context parents, 2,3 are K,L."""
SYMMETRIC = """type Tag;
struct State { kind: Int, tag: Tag }
impl State {
    action init() -> State {
        any x: Tag { any { State { kind: 0, tag: x }, State { kind: 1, tag: x } } }
    }
    action next(self) -> State {
        if self.kind == 0 { State { kind: 2, tag: self.tag } }
        else { any y: Tag { require y != self.tag; State { kind: 2, tag: y } } }
    }
    fn valid(self) -> Bool { self.kind < LIMIT }
}
model m {
    type Tag = {a, b};
    init = State::init; next = State::next;
    symmetry = [Tag]; invariants = [State::valid];
}
"""

VIEW = """struct State { kind: Int, tag: Int }
impl State {
    action init() -> State {
        any i in 0..2 { State { kind: i * SECOND, tag: i } }
    }
    action next(self) -> State {
        if self.kind == 0 { State { kind: 2, tag: 0 } }
        else { State { kind: TARGET, tag: 1 } }
    }
    fn key(self) -> Int { self.kind }
    fn valid(self) -> Bool { PREDICATE }
}
model m {
    init = State::init; next = State::next;
    view = State::key; invariants = [State::valid];
}
"""


def view(second: int, target: int, predicate: str) -> str:
    return (VIEW.replace("SECOND", str(second)).replace("TARGET", str(target))
            .replace("PREDICATE", predicate))


FIXTURES = {
    "BothBad": SYMMETRIC.replace("LIMIT", "2"),
    "BothGood": SYMMETRIC.replace("LIMIT", "3"),
    "Drop": view(1, 2, "self.kind != 2 || self.tag == 0"),
    "Find": view(1, 2, "self.kind != 2 || self.tag == 1"),
    "Separate": view(1, 3, "self.kind != 3"),
    "Seen": view(2, 3, "self.kind <= 3"),
}
