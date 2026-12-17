"""Public development and historical controls only. Run from the pinned checkout."""
from __future__ import annotations

from dataclasses import asdict
import json
import os
from pathlib import Path
import re
import subprocess
import sys

# This entry point is copied into the disposable candidate checkout.
# Reject any module shadowing before running a single control.
import adapter
from adapter import drive
from fixtures import FIXTURES, FOUR
from four import verify_four
from matrix import cases, check_hand, normalized
from schedules import Json, SLOTS, require
from v1 import DRIVER, OUT, ROOT, SEARCH, Mutant, build, digest, save, trial
from verify import differences, equal, replay, verify

WORK = ROOT / "spock"
COMPILE = "crates/spock_engine/src/compile.rs"
LOWER = "&& seen.lower_mark(id, pos)"
CHOOSE = "ExprKind::Choose { local, domain, body } if self.atom_ordered(domain) =>"
FIRST = (CHOOSE, CHOOSE.replace("if self.", "if false && self."))
# Restrict the #55 fault to the old short-circuit behavior. Keep the
# refinement exception. #56 uses first-match choose on the three separate models.
EDITS = {
    "M1": [(LOWER, "&& false " + LOWER)],
    "M2": [(".flat_map(|f| std::mem::take(&mut f.kept))",
            ".flat_map(|f| std::mem::take(&mut f.kept)).take(0)")],
    "M3": [(LOWER, "&& !found.kept.iter().any(|(prior, _, _)| *prior == id) " + LOWER)],
    "M4": [("if id.index() >= level.watermarks[id.worker()]\n                        " + LOWER,
            "if seen.lower_mark(id, pos)")],
    "M5": [("self.trace(depth, parent_of(mark))", "self.trace(depth, level.frontier[1])")],
    "M6": [("let changed = changes(shared.compiled, &state, parent.as_deref());",
            "if frontier.is_some() { continue; }\n"
            "            let changed = changes(shared.compiled, &state, parent.as_deref());")],
    "pr55": [("let every = binders.iter().any(|(_, d)| self.atom_ordered(d));",
              "let every = false;"), FIRST,
             # The pre-commit shortcut checks symmetry separately from
             # Yield::Flag.all. Restore early exit at both sites.
             ("if self.permuted.is_none() && !all {", "if !all {"),
             ("let all = self.permuted.is_some()\n            || p.model.refinements",
              "let all = p.model.refinements")],
    **{name: [FIRST] for name in ("c2", "c3", "c4")},
}
PANELS = {"M1": ("BothGood", "93"), "M2": ("BothBad", "93"), "M3": ("Descent", "9735"),
          "M4": ("Seen", "93"), "M5": ("BothBad", "93"), "M6": ("BothBad", "93")}
BATCHES = {"dev1": ("M1", "M2", "M3"), "dev2": ("M4", "M5", "M6"),
           "history": ("pr55", "c2", "c3", "c4")}


def mutation(name: str) -> Mutant:
    path = SEARCH if name in PANELS else COMPILE
    source = (WORK / path).read_text()
    edits = EDITS[name]
    for before, _ in edits:
        equal(source.count(before), 1, f"{name} unique site {before}")
    # One atomic Mutant span includes the unchanged text between #55 sites.
    start = min(source.index(a) for a, _ in edits)
    end = max(source.index(a) + len(a) for a, _ in edits)
    before = after = source[start:end]
    for old, new in edits:
        after = after.replace(old, new)
    return Mutant("keep." + name, "keep", path, source[:start].count("\n") + 1,
                  start, before, after, digest(WORK / path))


def invoke(binary: Path, test: str, env: dict[str, str], inputs: str = "") -> list[Json]:
    result = subprocess.run([binary, "--ignored", "--exact", "search::keep_bridge::" + test,
                             "--nocapture"], text=True, input=inputs, env={**os.environ, **env},
                            stdout=subprocess.PIPE, timeout=60, check=True)
    require("test result: ok. 1 passed;" in result.stdout, "missing test completion")
    return [json.loads(s[5:]) for s in result.stdout.splitlines() if s.startswith("KEEP ")]


def observe(binary: Path, name: str, order: str, label: str) -> Json:
    panel = PANELS[name][0]
    fixture = OUT / f"{panel}.spock"
    folder = OUT / f"{name}-{order}-{label}"
    folder.mkdir()
    save(folder / "binding.json", {"candidate": os.environ["GITHUB_SHA"], "panel": panel,
         "order": order, "delivery": "controlled", "backend": "VM",
         "sha256": {p.name: digest(p) for p in (binary, fixture, DRIVER)}})
    # An edited prior or impossible parent cannot be converted to a legal
    # publication. Check the actual bridge output before that projection.
    if name in ("M4", "M5") and label != "clean":
        inputs = ["begin", *(SLOTS[int(i)] for i in order), "finish", "inspect"]
        data = {"inputs": inputs, "engine": invoke(binary, "serve",
                {"KEEP_FIXTURE": str(fixture), "KEEP_PANEL": panel}, "\n".join(inputs) + "\n")}
    else:
        data = drive(DRIVER, binary, fixture, panel, order, folder)
    save(folder / "evidence.json", data)
    if label == "clean" or order == "39" or name == "M2":
        if panel in FOUR:
            verify_four(data, panel, order, DRIVER, fixture)
        else:
            verify(data, panel, order, name == "M2" and label != "clean" and order == "93",
                   DRIVER, fixture)
        save(folder / "evidence.json", data)
    return data


def discrepancy(name: str, clean: Json, data: Json) -> str:
    raw, expected = data["engine"], clean["engine"]
    n = len(PANELS[name][1])
    equal(raw[0], expected[0], "actual regime, parents and initial checks")
    for got, want in zip(raw[1:n+1], expected[1:n+1], strict=True):
        for key in ("parent", "pos", "state", "worker", "lookup", "renamer_inputs",
                    "checks", "inserted", "violations"):
            equal(got[key], want[key], f"{name} delivery {key}")
    finish = raw[n+1]
    barrier = finish["barrier"]
    if name in ("M4", "M5"):
        equal(raw[n+2:], [barrier], "actual inspected publication")
    else:
        equal(data["drive"]["status"], "rejected", name)
        equal(data["drive"]["step"], n + 2, "rejection at finish")
        equal(len(raw), n + 2, "shortest observations")
        equal([json.loads(line) for line in data["drive"]["trace"].splitlines()],
              data["events"], "shortest prefix")
    if name == "M1":
        equal(raw[2]["lowered"], [], "first retained")
        equal(barrier["rows"], raw[1]["inserted"], "retains 9")
    elif name == "M2":
        return data["first_difference"]
    elif name == "M3":
        equal(raw[2]["lowered"], expected[2]["lowered"], "reached 7")
        equal(raw[3]["lowered"], [], "missed 3")
        (row,) = barrier["rows"]
        equal((row["pos"], row["state"]), (raw[2]["pos"], raw[2]["state"]), "retains 7")
    elif name == "M4":
        old = expected[0]["parents"][1]
        equal(old["state"], [2, 1], "prior KB")
        equal(barrier["parents"][1], {**old, "pos": [0, 0], "state": [2, 0]}, "prior edited")
    elif name == "M5":
        equal(barrier, expected[-2]["barrier"], "correct barrier")
        parent, child = finish["problem"]["trace"]
        equal((parent["state"], child["state"]), ([1, 0], [2, 0]), "wrong parent Q")
        save(OUT / "wrong-edge.json", replay(DRIVER, OUT / "BothBad.spock", True,
             parent["state"], child["state"], "impossible", child["action"], child["args"]))
    elif name == "M6":
        equal(raw[:3], expected[:3], "lowered to KA")
        equal(barrier["rows"], expected[-2]["barrier"]["rows"], "KA stored")
        equal((finish["rechecks"], barrier["violations"], finish["problem"]),
              ([], [], None), "KA check and violation lost")
    else:
        raise ValueError(name)
    return differences(expected[-2], finish, "finish")[0]


def replay_evidence(data: Json) -> Json:
    """Compare every observation and the full diagnostics except elapsed seconds."""
    if "drive" not in data:
        return data
    report = data["drive"].copy()
    for field in ("message", "replay"):
        report[field] = re.sub(
            r"(?m)^(keep_protocol: a behavior matches \d+ of \d+ states of the trace "
            r"\(at most \d+ candidate states?, \d+ generated in )\d+(?:\.\d+)?( s\))$",
            r"\g<1><elapsed>\g<2>", report[field])
    return {**data, "drive": report}


def development(name: str, binary: Path, clean: Json) -> str:
    order = PANELS[name][1]
    observed = observe(binary, name, order, "fault")
    if observed["engine"] == clean[order]["engine"]:
        return ""
    detail = discrepancy(name, clean[order], observed)
    if name in ("M2", "M6"):
        reverse = observe(binary, name, "39", "control")
        equal(reverse["engine"], clean["39"]["engine"], "3,9 control")
    again = observe(binary, name, order, "replay")
    equal(discrepancy(name, clean[order], again), detail, "semantic replay")
    equal(replay_evidence(again), replay_evidence(observed), "independent process")
    return detail


def history(binary: Path, name: str, label: str, clean: Json | None = None) -> Json:
    result = {}
    for case, (fixture, model) in cases().items():
        if not (case == name or case.startswith(name + "-")):
            continue
        path = OUT / f"{fixture}.spock"
        if clean is None:
            proc = subprocess.run([DRIVER, "expect", path, model], text=True,
                                  stdout=subprocess.PIPE, check=True, timeout=60)
            reference = json.loads(proc.stdout)
            save(OUT / f"{case}-reference.json", reference)
            check_hand(case, reference["report"], path.read_bytes())
            baseline = normalized(reference["report"])
        for backend in ("Vm", "MachineCode"):
            for workers in (1, 4):
                key = f"{case}-{backend}-{workers}"
                (record,) = invoke(binary, "end_to_end", {
                    "KEEP_MODEL": model, "KEEP_WORKERS": str(workers), "KEEP_FIXTURE": str(path),
                    "SPOCK_VM": "1" if backend == "Vm" else "0"})
                save(OUT / f"{key}-{label}.json", record)
                equal((record["backend"], record["workers"], record["model"]),
                      (backend, workers, model), key)
                report = normalized(record["report"])
                if clean is None:
                    equal(report, baseline, key)
                elif model == "plain":
                    equal(report, clean[key], f"{key} unchanged plain guard")
                else:
                    equal(clean[key]["outcome"]["Error"]["kind"],
                          "Undefined" if name == "pr55" else "Internal", key)
                    # The old first-match evaluator picks a. pr55 never
                    # reads b, c2 excludes n=2, c3 passes and c4 takes low.
                    equal((report["outcome"], report["distinct"], report["depth"]),
                          ("Ok", 2, 2) if name in ("pr55", "c2") else ("Ok", 3, 3), key)
                result[key] = report
    equal(len(result), {"pr55": 32, "c2": 4, "c3": 4, "c4": 8}[name], "history cells")
    return result


def control(name: str, clean: Path) -> Json:
    m = mutation(name)
    save(OUT / f"{name}-sites.json", asdict(m))
    if name in PANELS:
        orders = ["93", "39"] if name in ("M2", "M6") else [PANELS[name][1]]
        baseline = {order: observe(clean, name, order, "clean") for order in orders}
    else:
        baseline = history(clean, name, "clean")

    def compare() -> str:
        binary = build(WORK, name)
        require(digest(binary) != digest(clean), f"{name} identical binary")
        if name in PANELS:
            return development(name, binary, baseline)
        observed = history(binary, name, "fault", baseline)
        equal(history(binary, name, "replay", baseline), observed, "history replay")
        changed = [k for k in baseline if observed[k] != baseline[k]]
        equal(len(changed), 16 if name == "pr55" else 4, "changed symmetric cells")
        return f"{name}: registered error lost in {len(changed)} cells"

    status, detail = trial(WORK, m, compare)
    equal(digest(WORK / m.path), m.source_sha256, "restored candidate")
    return {"name": name, "status": status, "detail": detail}


if __name__ == "__main__":
    equal(ROOT.resolve(), OUT.parents[2], "only use the pinned candidate modules")
    expected = (Path.cwd() / "adapter.py").resolve(strict=True)
    loaded = Path(adapter.__file__).resolve(strict=True)
    equal(loaded, expected, "loaded adapter must belong to the candidate")
    equal(digest(loaded), "6c033f2580221f8df483bab4bca4f980b206455cb12bec58deb2d34fc92ca645",
          "f0207aa4 adapter SHA-256")
    binding = {"path": str(loaded), "sha256": digest(loaded), "candidate": os.environ["GITHUB_SHA"]}
    save(OUT / "adapter.json", binding)
    print("loaded adapter", binding, flush=True)
    arm = sys.argv[1]
    for panel, text in {**FIXTURES, **FOUR}.items():
        (OUT / f"{panel}.spock").write_text(text)
    outcomes = []
    for name in BATCHES[arm]:
        row = control(name, OUT / "clean")
        print(json.dumps(row), flush=True)
        outcomes.append(row)
        save(OUT / f"{arm}.json", {"controls": outcomes})
    equal([r["status"] for r in outcomes], ["killed"] * len(BATCHES[arm]), arm)
