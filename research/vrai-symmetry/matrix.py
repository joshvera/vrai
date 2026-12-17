"""Full reports on both backends, with a separate pinned one-worker reference."""
from __future__ import annotations

import json
import os
from pathlib import Path
import subprocess

from schedules import PANELS, Json, require
from v1 import DRIVER, OUT, ROOT, digest, save
from verify import equal

SPOCK = ROOT / "spock"
CORPUS = SPOCK / "redteam/engine/symmetry_corpus"
ERROR = """struct State { m: Map<Int, Int> }
impl State {
    action init() -> State { State { m: {} } }
    action next(self) -> State { self }
    fn valid(self) -> Bool { self.m[1] == 0 }
}
model m {
    init = State::init; next = State::next;
    invariants = [State::valid];
}
"""


def cases() -> dict[str, tuple[str, str]]:
    models = {name: (name, "m") for name in PANELS}
    (OUT / "Undefined.spock").write_text(ERROR)
    models["Undefined"] = ("Undefined", "m")
    partial = (CORPUS / "pr55_partial_reads.spock").read_text()
    group = "[State::all_, State::any_, State::choose_, State::enabled_]"
    equal(partial.count(group), 1, "pr55 inventory")
    for fn in ("all", "any", "choose", "enabled"):
        case = "pr55-" + ("exists" if fn == "any" else fn)
        (OUT / f"{case}.spock").write_text(partial.replace(group, f"[State::{fn}_]"))
        for model in ("plain", "sym"):
            models[f"{case}-{model}"] = (case, model)
    for case in ("c2", "c3", "c4"):
        (OUT / f"{case}.spock").write_bytes((CORPUS / f"{case}_choose_ties.spock").read_bytes())
        models[case] = (case, "sym")
    models["c4-plain"] = ("c4", "plain")
    # Reuse the actual race model from the targeted engine suite.
    src = (SPOCK / "crates/spock_engine/tests/symmetry.rs").read_text()
    meet = src.split('const MEET: &str = "', 1)[1].split('";', 1)[0]
    for case in ("Meet", "MeetSuccessor", "MeetInitial"):
        init = "meet_at_once" if case == "MeetInitial" else "init"
        invariant = "" if case == "Meet" else "invariants = [State::before_the_meeting];"
        (OUT / f"{case}.spock").write_text(meet + f"""
model m {{
    type Proc = {{a, b}}; init = State::{init}; next = State::next;
    deadlock = false; symmetry = [Proc]; {invariant}
}}
""")
        models[case] = (case, "m")
    equal(len(models), 25, "matrix model count")
    return models


def normalized(report: Json) -> Json:
    require(report["search"] is not None, "missing search")
    equal(report["unchecked"], [], "unchecked properties")
    require("elapsed" in report, "missing timing")
    return {k: v for k, v in report.items() if k != "elapsed"}


def check_hand(case: str, report: Json) -> None:
    outcome = report["outcome"]
    if case in ("Undefined", "c2", "c3", "c4") or case.startswith("pr55-"):
        err = outcome["Error"]
        if case.startswith("c"):
            require("this `choose` has several matches" in err["message"], case)
        else:
            equal(err["kind"], "Undefined", case)
            require("the key isn't in the map" in err["message"], case)
        if case == "Undefined":
            span = err["span"]
            equal(span["file"], 0, "error file")
            equal(ERROR[span["lo"]:span["hi"]], "self.m[1]", "missing-key expression")
            (initial,) = err["trace"]
            equal(initial, {"action": None, "args": [], "fields": [{"Map": []}]}, "error state")
        return
    if case in ("BothGood", "Drop", "Split", "Seen", "Meet", "c4-plain"):
        equal(outcome, "Ok", case)
        if case in ("Meet", "c4-plain"):
            equal((report["distinct"], report["depth"]), (1002 if case == "Meet" else 5, 3), case)
        return
    violation = outcome["InvariantViolated"]
    trace = violation["trace"]
    if case.startswith("Meet"):
        equal(violation["name"], "State::before_the_meeting", case)
        equal(len(trace), 1 if case == "MeetInitial" else 3, case)
        if case == "MeetSuccessor":
            equal(trace[1]["fields"][0], {"Int": 0}, "first spread parent")
        equal(trace[-1]["fields"][0], {"Int": 0}, "meeting n")
        (owner,) = trace[-1]["fields"][1]["Ctor"][2]
        equal(owner["Atom"][1], 0, "first owner")
    else:
        equal(violation["name"], "State::valid", case)
        equal(len(trace), 1 if case == "Roots" else 2, case)


def matrix(binary: Path, folder: Path) -> Json:
    folder.mkdir()
    semantic = {}
    for case, (fixture, model) in cases().items():
        path = OUT / f"{fixture}.spock"
        print("matrix", case, flush=True)
        reference = subprocess.run([DRIVER, "expect", path, model], text=True,
                                   stdout=subprocess.PIPE, check=True, timeout=60)
        expected = json.loads(reference.stdout)
        save(folder / f"{case}-reference.json", expected)
        check_hand(case, expected["report"])
        baseline = normalized(expected["report"])
        cells = {}
        for backend in ("Vm", "MachineCode"):
            for workers in (1, 4):
                label = f"{backend}-{workers}"
                env = dict(os.environ, KEEP_MODEL=model, KEEP_WORKERS=str(workers),
                           KEEP_FIXTURE=str(path), SPOCK_VM="1" if backend == "Vm" else "0")
                result = subprocess.run([binary, "--ignored", "--exact",
                                         "search::keep_bridge::end_to_end", "--nocapture"],
                                        text=True, stdout=subprocess.PIPE, env=env, timeout=60)
                (raw,) = [s[5:] for s in result.stdout.splitlines() if s.startswith("KEEP ")]
                observed = json.loads(raw)
                save(folder / f"{case}-{label}.json", observed)
                require(result.returncode == 0 and "test result: ok. 1 passed;" in result.stdout,
                        f"{case} {label} invocation failed")
                equal((observed["backend"], observed["workers"], observed["model"]),
                      (backend, workers, model), label)
                cells[label] = normalized(observed["report"])
                equal(cells[label], baseline, f"{case} {label} vs one-worker reference")
        semantic[case] = {"fixture": digest(path), "reports": cells}
    equal(sum(len(row["reports"]) for row in semantic.values()), 100, "completed cells")
    return semantic
