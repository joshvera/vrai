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
# Declaration containing the refusal, and how the model reaches it.
TIES = {
    "c2": (b"fn keep(", b"constraints = [State::keep];"),
    "c3": (b"fn prop(", b"step_properties = [State::prop];"),
    "c4": (b"action low(", b"self.low(),"),
}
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
    for case in TIES:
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


def check_tie(case: str, err: Json, source: bytes) -> None:
    declaration, use = TIES[case]
    equal(source.count(use), 1, f"{case} stage registration")
    if case == "c4":
        start = source.index(b"action next(")
        require(b"next = State::next;" in source and
                start < source.index(use) < source.index(b"self.high(),") < source.index(b"\n    }", start),
                "c4 enabled branch order")
    start = source.index(declaration)
    end = source.index(b"\n    }", start)
    tie = b"(choose p: P { true })"
    lo = source.index(tie, start, end)
    equal(err["kind"], "Internal", case)
    require("this `choose` has several matches" in err["message"], case)
    # Byte offsets must identify the expression in this declaration. In
    # particular, the identical expression in c4's high branch cannot pass.
    equal(err["span"], {"file": 0, "lo": lo, "hi": lo + len(tie)}, f"{case} refusal site")
    initial, picked = err["trace"]
    equal(initial["fields"], [{"Set": []}, {"Int": 0}], case)
    equal(picked["fields"], [{"Set": [{"Atom": [0, 0]}]}, {"Int": 1}], case)


def check_hand(case: str, report: Json, source: bytes) -> None:
    outcome = report["outcome"]
    if case in TIES:
        check_tie(case, outcome["Error"], source)
        return
    if case == "Undefined" or case.startswith("pr55-"):
        err = outcome["Error"]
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


def check_barriers(case: str, report: Json, barriers: list[Json]) -> None:
    outcome = report["outcome"]
    if outcome == "Ok":
        levels = report["depth"] + 1  # Includes the final empty expansion.
    else:
        (problem,) = outcome.values()
        levels = len(problem["trace"]) + int(case in TIES)
    equal([b["level"] for b in barriers], list(range(levels)), f"{case} barriers")
    previous = []
    for b in barriers:
        counts = b["counts"]
        units = len(previous) if b["level"] else len(counts)
        equal([i for i, _ in counts], list(range(units)), f"{case} generation counts")
        for row in b["rows"]:
            i, j = row["pos"]
            require(0 <= i < units and 0 <= j < counts[i][1], f"{case} discovery position")
            equal(row["parent"], previous[i]["state"] if b["level"] else None, f"{case} parent")
        previous = b["rows"]
    last = barriers[-1]
    rows = last["rows"]
    if case in TIES:
        # c4 stops while testing the guard, c2 after generating but before
        # admitting a child, c3 after admitting it and testing the step.
        generated, admitted = {"c2": (1, 0), "c3": (1, 1), "c4": (0, 0)}[case]
        equal(last["counts"], [[0, generated]], f"{case} attempted successors")
        equal(len(rows), admitted, f"{case} admitted successors")
        err = outcome["Error"]
        equal(last["errors"], [{"pos": [0, generated], "kind": err["kind"],
                                "message": err["message"], "span": err["span"]}], f"{case} stage")
        if admitted:
            equal(rows[0]["state"], [err["trace"][-1]["fields"][0], {"Int": 2}], "c3 child")
    if case == "c4-plain":
        equal(barriers[2]["counts"], [[0, 1], [1, 1]], "one enabled branch per pick")
        equal([r["state"] for r in barriers[2]["rows"]],
              [[{"Set": [{"Atom": [0, p]}]}, {"Int": 2}] for p in (0, 1)], "both plain guards")
    if case == "Roots":
        equal([r["pos"] for r in rows], [[0, 0], [0, 1]], "both retained roots")
        equal(sum(n for _, n in last["counts"]), 4, "all initial emissions")
        equal((report["distinct"], report["generated"]), (1, 1), "first problem prefix")
    if case in ("MeetInitial", "MeetSuccessor"):
        equal(len(rows), 1000 if case == "MeetInitial" else 1, f"{case} retained classes")
        equal(sum(n for _, n in last["counts"]), 2000, f"{case} all emissions")
    if case == "Undefined":
        (row,) = rows
        equal(row["issue"]["error"], "Undefined", "initial evaluation failed")
        equal(row["issue"]["span"], outcome["Error"]["span"], "initial evaluation site")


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
        source = path.read_bytes()
        check_hand(case, expected["report"], source)
        baseline = normalized(expected["report"])
        cells = {}
        for backend in ("Vm", "MachineCode"):
            for workers in (1, 4):
                label = f"{backend}-{workers}"
                evidence = (folder / f"{case}-{label}.barriers.jsonl").resolve()
                require(not evidence.exists(), f"stale barrier evidence: {evidence}")
                env = dict(os.environ, KEEP_MODEL=model, KEEP_WORKERS=str(workers),
                           KEEP_BARRIER_FILE=str(evidence),
                           KEEP_FIXTURE=str(path), SPOCK_VM="1" if backend == "Vm" else "0")
                result = subprocess.run([binary, "--ignored", "--exact",
                                         "search::keep_bridge::end_to_end", "--nocapture"],
                                        text=True, stdout=subprocess.PIPE, env=env, timeout=60)
                (raw,) = [s[5:] for s in result.stdout.splitlines() if s.startswith("KEEP ")]
                observed = json.loads(raw)
                barriers = [json.loads(line) for line in evidence.read_text().splitlines()]
                observed["barriers"] = barriers
                save(folder / f"{case}-{label}.json", observed)
                require(result.returncode == 0 and "test result: ok. 1 passed;" in result.stdout,
                        f"{case} {label} invocation failed")
                equal((observed["backend"], observed["workers"], observed["model"]),
                      (backend, workers, model), label)
                report = observed["report"]
                check_hand(case, report, source)
                check_barriers(case, report, barriers)
                cells[label] = {"report": normalized(report), "barriers": barriers}
                equal(cells[label]["report"], baseline, f"{case} {label} vs one-worker reference")
                equal(barriers, cells["Vm-1"]["barriers"], f"{case} {label} vs one-worker barriers")
        semantic[case] = {"fixture": digest(path), "reports": cells}
    equal(sum(len(row["reports"]) for row in semantic.values()), 100, "completed cells")
    return semantic
