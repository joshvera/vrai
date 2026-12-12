"""Check R16 edits and write standalone inputs into a new directory."""
import random
import sys
from pathlib import Path

root = Path(__file__).resolve().parents[3] / "spock"
sys.path.insert(0, str(root / "redteam"))
import rewrite as R

net = """trait Net {
    action new() -> Self;
    action send(self, x: Bool) -> Self;
}
struct Bag { b: Bool }
impl Net for Bag {
    action new() -> Bag { Bag { b: false } }
    action send(self, x: Bool) -> Bag { Bag { b: x } }
}
"""
cell = "struct Cell<T> { v: T }"
state = """struct State { c: Cell<Bool>, net: any Net }
impl State {
    action init() -> State {
        let net = Net::new();
        State { c: Cell { v: true }, net }
    }
    action next(self) -> State {
        let net = self.net.send(self.c.v);
        State { ..self, net }
    }
}
model m { type Net = Bag; init = State::init; next = State::next; deadlock = false; }
"""
local = net + cell + "\n" + state
imported = ("use wire;\n" + cell + "\n" + state.replace("Net", "wire::Net").replace("Bag", "wire::Bag"))
generic = (net.replace("trait Net", "trait Net<T>").replace("x: Bool", "x: T", 1)
           .replace("impl Net", "impl Net<Bool>") +
           state.replace("c: Cell<Bool>", "c: Bool").replace("Cell { v: true }", "true")
           .replace("self.c.v", "self.c").replace("any Net", "any Net<Bool>")
           .replace("Net::new", "Net::<Bool>::new").replace("type Net", "type Net<Bool>"))
keyed = ("type Key = 0..2;\n" + local.replace("any Net", "Map<Key, any Net>")
         .replace("true }, net", "true }, net: { k -> net for k: Key }")
         .replace("let net = self.net.send", "let k: Key = 0;\n        let h = self.net[k].send")
         .replace("..self, net", "..self, net: self.net.update(k, h)"))

out = Path(sys.argv[1])
out.mkdir()
for kind, src, names in [
    ("local", local, ["Net", "Bag", "State"]),
    ("imported", imported, ["Net"]),
    ("generic", generic, ["Bag"]),
    ("keyed", keyed, ["Net"]),
]:
    folder = out / kind
    folder.mkdir()
    files = {"base.spock": src}
    if kind == "imported":
        files["wire.spock"] = net
        (folder / "wire.spock").write_text(net)
    (folder / "base.spock").write_text(src)
    for name in names:
        expected = src.replace("Cell<T> { v: T", f"Cell<{name}> {{ v: {name}")
        if kind == "generic":
            expected = src.replace("Net<T>", "Net<Bag>").replace("x: T", "x: Bag")
        if expected == src:
            sys.exit(f"{kind}/{name}: expected rename changed nothing")
        edit = R._alpha_rename(R.Closure(files, "base.spock"), random.Random(0), {name})
        if edit is None or edit.closure.files != {**files, "base.spock": expected}:
            sys.exit(f"{kind}/{name}: R16 did not produce the expected edit")
        (folder / f"as_{name}.spock").write_text(expected)

# Moving the binder to Net here would capture the previously free field type.
bad = local.replace(cell, "struct Cell<T> { v: Net }")
if R._alpha_rename(R.Closure({"bad.spock": bad}, "bad.spock"), random.Random(0), {"Net"}) is not None:
    sys.exit("local/free.spock: R16 accepted capturing rename")
(out / "local/free.spock").write_text(bad)
(out / "local/captured.spock").write_text(local.replace(cell, "struct Cell<Net> { v: Bag }"))
print("6 alpha edits matched, 1 capturing edit refused")
