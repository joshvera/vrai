"""Compare the CLI, interpreter probe, exported IR and parsed-source observations."""

import json
import os
import subprocess
import sys
from copy import deepcopy
from pathlib import Path

from cases import CASES, OVER, ZERO, Event


class Difference(Exception):
    pass


def same(label: str, got: object, expected: object) -> None:
    if got != expected:
        raise Difference(f"{label}: got {got!r}, expected {expected!r}")


def normalize(event: Event) -> Event:
    if type(event) is int or event in (ZERO, OVER):
        return event
    if isinstance(event, str) and event.startswith(OVER + ": "):
        return OVER
    raise Difference(f"unexpected event {event!r}")


def cli(binary: Path, spec: Path, vm: str) -> tuple[str, int, int]:
    run = subprocess.run(
        [binary, "check", "--json", "--no-config", "--workers", "1",
         "--ignore-expect", "--no-cache", spec],
        env={**os.environ, "SPOCK_VM": vm}, text=True, stdout=subprocess.PIPE,
        timeout=20,
    )
    report = json.loads(run.stdout)
    outcome = report["outcome"]
    kind = outcome["kind"]
    same("exit", run.returncode, {"error": 150, "invariant": 12, "ok": 0}[kind])
    if kind == "error":
        same("cause", outcome["cause"], "undefined")
        kind = {
            "computing the initial states: division by zero": "init division by zero",
            "computing the successors of a state: integer overflow": "next overflow",
            "computing the successors of a state: evaluating S::positive: division by zero":
                "constraint division by zero",
        }[outcome["message"]]
    elif kind == "invariant":
        same("violated invariant", outcome["name"], "S::positive")
    return kind, report["generated"], report["distinct"]


def export(work: Path, binary: Path, specs: list[Path]) -> None:
    version = subprocess.check_output([binary, "--version"], text=True).strip()
    print(version)
    same("vendored version", version.split()[1], "0.18.0")
    tools = binary.parent / "examples"
    ir = work / "ir"
    ir.mkdir()
    subprocess.run([tools / "ir_dump", ir, *specs], check=True, stdout=subprocess.DEVNULL)
    graphs = subprocess.check_output([tools / "ast_dump", *specs], text=True)
    with (work / "inputs.jsonl").open("w") as output:
        for path, line in zip(specs, graphs.splitlines(), strict=True):
            graph = json.loads(line)
            same("entry", graph["entry"], str(path))
            same("accepted model", graph["lowered"], {"test": None})
            case = CASES[path.stem]
            # Include all possible one-step values, even after a fault. Any
            # unlisted state reached below fails instead of truncating the run.
            states = sorted({v for v in [case.init, *case.first_step] if type(v) is int})
            program = json.loads(ir_path(work, path).read_text())
            print(json.dumps(dict(graph=graph, ir=program, states=states)), file=output)


def ir_path(work: Path, spec: Path) -> Path:
    return work / "ir" / (str(spec.with_suffix("")).replace("/", "_") + "__test.json")


def split(events: list[Event]) -> tuple[list[int], str | None]:
    values = []
    for event in events:
        if isinstance(event, str):
            return values, event
        values.append(event)
    return values, None


def check_action(obs: dict, expected: list[Event], vm: dict | None) -> bool:
    events = [normalize(x) for x in obs["events"]]
    same("IR ordered events", events, expected)
    prefix, error = split(events)
    collected = obs["collected"]
    same("IR runAction", normalize(collected) if isinstance(collected, str) else collected,
         error if error else prefix)
    values = [x for x in events if type(x) is int]
    same("source ordered values", obs["raw"]["values"], values)
    same("source fault bit", obs["raw"]["fault"], error is not None)
    if vm is not None:
        same("VM yields", vm["values"], prefix)
        same("VM first fault", vm["fault"], error)
    return values != prefix


def result(doc: dict, raw: bool) -> str:
    """One-state-field fixtures, deadlock off. Raw only promises safe/unsafe."""
    rows = {r["n"]: r for r in doc["rows"]}
    pending = [None]
    visited = set()
    while pending:
        origin = pending.pop(0)
        batch = doc["init"] if origin is None else rows[origin]["step"]
        if raw and batch["raw"]["fault"]:
            return "fault"
        for event in batch["raw"]["values"] if raw else batch["events"]:
            if isinstance(event, str):
                if origin is None and event == ZERO:
                    return "init division by zero"
                if origin is not None and normalize(event) == OVER:
                    return "next overflow"
                raise Difference(f"unrecognized fault {event}")
            # Search checks an invariant even on an excluded successor.
            state = rows[event]
            if state["inv"] is False:
                return "invariant"
            if state["constraint"] == ZERO:
                return "constraint division by zero"
            if state["constraint"] is not False and event not in visited:
                visited.add(event)
                pending.append(event)
    return "ok"


def compare(name: str, actual: str, doc: dict, vm: list[dict]) -> bool:
    case = CASES[name]
    ir = result(doc, False)
    source = result(doc, True)
    same("safety (CLI, IR, source)", (actual == "ok", ir == "ok", source == "ok"),
         (case.verdict == "ok",) * 3)
    same("exact CLI and IR verdict", (actual, ir), (case.verdict, case.verdict))
    same("VM stages", len(vm), 1 if case.init == ZERO else 2)
    check_action(doc["init"], [case.init], vm[0])
    gap = False
    for row in doc["rows"]:
        if row["n"] == case.init:
            gap = check_action(row["step"], case.first_step, vm[1])
    return gap


def check(work: Path, binary: Path, specs: list[Path]) -> None:
    gaps = []
    lines = (work / "lean.jsonl").read_text().splitlines()
    for path, line in zip(specs, lines, strict=True):
        name = path.stem
        doc = json.loads(line)
        vm = json.loads(ir_path(work, path).with_suffix(".vm").read_text())
        native = cli(binary, path, "0")
        interpreted = cli(binary, path, "1")
        same(f"{name} VM vs default", interpreted, native)
        try:
            if compare(name, native[0], doc, vm):
                gaps.append(name)
        except Difference as exc:
            raise Difference(f"{path}: {exc}") from exc
        print(f"{name}: {native[0]}, generated={native[1]}, distinct={native[2]}, "
              f"VM={vm[-1]}, Raw={next((r['step']['raw'] for r in doc['rows'] if r['n'] == CASES[name].init), doc['init']['raw'])}")
        if name == "binder_first":
            control = (doc, vm, native[0])
    same("post-fault suffixes", sorted(gaps), ["binder_first", "mixed", "nested", "posxz", "xz"])
    print(f"{len(specs)} safety verdicts and exact CLI/IR outcomes agree. "
          f"Extra source candidates after a fault: {', '.join(gaps)}.")
    mutation(*control)


def mutation(doc: dict, vm: list[dict], actual: str) -> None:
    # Removing the alarm while retaining the self-loop makes this model pass.
    bad = deepcopy(doc)
    bad["rows"][0]["step"]["raw"]["fault"] = False
    same("swallowed error changes safety", result(bad, True), "ok")
    try:
        compare("binder_first", actual, bad, vm)
    except Difference as exc:
        if not str(exc).startswith("safety ("):
            raise
        print(f"Swallowed error caught on binder_first: {exc}")
        return
    raise Difference("swallowed error escaped")


if __name__ == "__main__":
    mode, directory, spock = sys.argv[1:]
    files = sorted(Path(".").glob("*.spock")) + sorted(Path("controls").glob("*.spock"))
    same("case inventory", sorted(f.stem for f in files), sorted(CASES))
    {"export": export, "check": check}[mode](Path(directory), Path(spock), files)
