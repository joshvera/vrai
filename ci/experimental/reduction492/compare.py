"""One process per search. A state limit would silently disable POR."""
from collections import Counter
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


def run(label, model, seconds):
    args = [root / "bin" / label, *model.split(), mode, backend]
    try:
        p = subprocess.run(args, capture_output=True, timeout=seconds)
        err = p.stderr
        data = json.loads(p.stdout) if p.returncode == 0 else {"exit": p.returncode}
    except subprocess.TimeoutExpired as ex:
        data, err = {"timeout": seconds}, ex.stderr or b""
    plans, other = [], []
    for line in err.splitlines():
        tag, _, body = line.partition(b" ")
        if tag == b"IR":
            data["ir"] = sha256(body).hexdigest()
        elif tag == b"PROJECTION":
            data["projection"] = body.decode()
        elif tag == b"ARITH":
            data["sum"], data["min"] = (v == b"true" for v in body.split())
        elif tag == b"AMPLE":
            plans.append(sha256(body).hexdigest())
        else:
            other.append(line.decode(errors="replace"))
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
counts = Counter()
with (root / "impact.jsonl").open("w") as out:
    for model in sorted(ledger):
        seconds = 120 if model.startswith(("specs/ewd998.spock ", "examples/effects/token_ring.spock ")) else 30
        a, b = [run(label, model, seconds) for label in labels]
        kind = classify(a, b)
        row = dict(model=model, mode=mode, backend=backend, pins=pins, main=a, fix=b, result=kind)
        counts[kind] += 1
        print(json.dumps(row), file=out, flush=True)
        if kind != "equal" or a.get("sum") or a.get("min"):
            print(kind, model, a.get("verdict"), b.get("verdict"), a.get("distinct"), b.get("distinct"))
            if kind not in ("equal", "refused", "incomplete"):
                print("DETAIL", json.dumps(row))
print("TOTAL", mode, backend, len(files), len(ledger), dict(counts))
if counts["missing-ir"] or counts["refusal-change"]:
    raise ValueError("coverage")
if mode == "coi" and (control[0]["verdict"] != ["ok"] or
                      control[1]["verdict"][:2] != ["error", "Undefined"] or
                      control[0]["projection"] == control[1]["projection"]):
    raise ValueError("sum control")
