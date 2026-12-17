"""One process per search. A state limit would silently disable POR."""
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys

mode, backend = sys.argv[1:]
root = Path.cwd()
labels = ("main", "fix")
pins = {label: (root / f"bin/{label}.sha").read_text().strip() for label in labels}
ledger = [line.split(" | ")[0] for line in Path("ci/props_expected.txt").read_text().splitlines()
          if " | model | " in line and not line.startswith("#")]
os.chdir("spock")
files = sorted(str(p) for d in ("examples", "specs") for p in Path(d).rglob("*.spock"))
for label in labels:
    names = subprocess.check_output([root / "bin" / label, "list", *files], text=True).splitlines()
    if sorted(names) != sorted(ledger) or not names or len(set(names)) != len(names):
        raise ValueError((label, len(names), set(names) ^ set(ledger)))


def run(label, model, seconds, prefix=False):
    args = [root / "bin" / label, *model.split(), mode, backend]
    try:
        env = dict(os.environ)
        if prefix:
            env["PREFIX_ONLY"] = "1"
        p = subprocess.run(args, capture_output=True, timeout=seconds, env=env)
        err = p.stderr
        data = json.loads(p.stdout) if p.returncode == 0 else {"exit": p.returncode}
    except subprocess.TimeoutExpired as ex:
        data, err = {"timeout": seconds}, ex.stderr or b""
    plans, other, levels = [], [], []
    for line in err.splitlines():
        tag, _, body = line.partition(b" ")
        if tag == b"LEVEL":
            levels.append(list(map(int, body.split())))
        elif tag == b"IR":
            data["ir"] = sha256(body).hexdigest()
        elif tag == b"PROJECTION":
            data["projection"] = body.decode()
        elif tag == b"ARITH":
            data["sum"], data["min"] = (v == b"true" for v in body.split())
        elif tag == b"AMPLE":
            plans.append(sha256(body).hexdigest())
        else:
            other.append(line.decode(errors="replace"))
    data["levels"] = levels
    data["por"] = plans
    if other:
        data["stderr"] = other[-6:]
    return data


def classify(a, b):
    if "refused" in a or "refused" in b:
        return "refused" if a == b else "refusal-change"
    if "ir" not in a or "ir" not in b:
        return "missing-ir"
    changed = [k for k in ("projection", "ir", "por") if a.get(k) != b.get(k)]
    if "verdict" not in a or "verdict" not in b:
        changed.append("incomplete")
    else:
        changed += [k for k in ("verdict", "distinct", "generated", "depth", "unchecked")
                    if a[k] != b[k]]
    return "+".join(changed) or "equal"


# Same write-only overflow as #492. Keep it separate from the corpus totals.
fixture = Path("impact-control.spock")
fixture.write_text("""struct State { live: Bool, spare: Int }
impl State {
    action init() -> State { State { live: true, spare: 0 } }
    action next(self) -> State {
        any { self, State { live: self.live, spare: sum n in [9223372036854775807, 1] { n } } }
    }
    fn holds(self) -> Bool { self.live }
}
model m { init = State::init; next = State::next; invariants = [State::holds]; }
""")
control = [run(label, f"{fixture} m", 30) for label in labels]
print("CONTROL", json.dumps(control))
retry = (root / "ci/experimental/reduction492/retry.txt").read_text().splitlines()
if len(set(retry)) != 18 or not set(retry) <= set(ledger):
    raise ValueError("retry coverage")
# These five completed in at least two JIT configurations on run 50026194398.
longer = {"aba_asyn_byz", "bosco", "boulanger", "dijkstra_mutex", "slush"}
with (root / "impact.jsonl").open("w") as out:
    for model in sorted(ledger):
        prefix = model in retry and Path(model.split()[0]).stem not in longer
        a, b = [run(label, model, 240, prefix) for label in labels]
        kind = classify(a, b)
        if kind == "equal" and a["levels"] != b["levels"]:
            kind = "level-mismatch"
        elif kind == "incomplete" and a.get("exit") == b.get("exit") == 42:
            kind = "prefix" if a["levels"] and a["levels"] == b["levels"] else "prefix-mismatch"
        row = dict(model=model, mode=mode, backend=backend, pins=pins, main=a, fix=b, result=kind)
        print(json.dumps(row), file=out, flush=True)
        print(kind, model, a["levels"][-1:], b["levels"][-1:])
if mode == "coi" and (control[0]["verdict"] != ["ok"] or
                      control[1]["verdict"][:2] != ["error", "Undefined"] or
                      control[0]["projection"] == control[1]["projection"]):
    raise ValueError("sum control")

fixture.write_text("""struct State { live: Bool, spare: Int }
impl State {
    action init() -> State { State { live: true, spare: 0 } }
    action next(self) -> State { self }
    fn holds(self) -> Bool {
        self.live && State { live: self.live, spare: 0 } == State { live: self.live, spare: 1 }
    }
}
model m { init = State::init; next = State::next; invariants = [State::holds]; }
""")
identity = [run(label, f"{fixture} m", 30) for label in labels]
print("IDENTITY", json.dumps(identity))
if mode == "coi" and (identity[0]["verdict"] != ["ok"] or
                      identity[1]["verdict"][0] != "invariant" or
                      "STATE_FLOW_DECLINED" not in identity[1].get("stderr", [])):
    raise ValueError("identity control")
