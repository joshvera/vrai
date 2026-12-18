"""Translate actual engine snapshots to the six fields of the registered State."""
from __future__ import annotations

import json
import os
from pathlib import Path
import subprocess
from typing import Any, TextIO

from schedules import PANELS, SLOTS

Json = dict[str, Any]


def require(ok: bool, why: str) -> None:
    if not ok:
        raise ValueError(why)


def item(entry: Json, initial: bool = False) -> Json:
    outer, inner = entry["pos"]
    kind, tag = entry["state"]
    return {"pos": {"outer": outer, "inner": inner},
            "parent": "Initial" if initial else {0: "P", 1: "Q"}[outer],
            "key": {2: "K", 3: "L"}[kind], "rep": {0: "A", 1: "B"}[tag]}


def prior(parents: list[Json], initial: list[list]) -> list[Json]:
    rows = []
    for parent in parents:
        if parent["state"][0] in (2, 3):
            (held,) = (held for _, state, held in initial if state == parent["state"])
            rows.append({"item": item(parent, True), "violated": not held})
    return rows


def publication(snapshot: Json, initial: list[list], problem: Json | None) -> Json:
    violations = [ident for ident, _ in snapshot["violations"]]
    roots = not snapshot["parents"]
    frontier = [{"item": item(row, roots), "violated": row["id"] in violations}
                for row in snapshot["rows"]]
    witness = []
    if problem is not None:
        *parents, child = problem["trace"]
        index = None
        if not roots:
            (parent,) = parents
            (index,) = (i for i, p in enumerate(snapshot["parents"]) if p["state"] == parent["state"])
        (row,) = (row for row in snapshot["rows"] if row["state"] == child["state"]
                  and (roots or row["pos"][0] == index))
        witness.append({"item": item(row, roots), "violated": True})
    return {"prior": prior(snapshot["parents"], initial), "frontier": frontier, "witness": witness}


def send(stream: TextIO, line: str) -> None:
    print(line, file=stream, flush=True)


def drive(driver: Path, binary: Path, fixture: Path, panel: str, order: str, out: Path,
          seed: int | None = None) -> Json:
    """Every accepted drive input synchronously calls the candidate before observation."""
    raw: list[Json] = []
    lines: list[Json] = []
    arrivals: list[Json] = []
    pending: list[str] = []
    provisional: list[Json] = []
    empty = {"prior": [], "frontier": [], "witness": []}
    result = observed = empty
    phase, active = "Ready", "BothGood"
    roots = panel == "Roots"
    slots = [SLOTS[int(s)] for s in order]
    args = [driver, "keep_protocol.spock", panel, order]
    if seed is not None:
        args.append(str(seed))
    commands = ["begin", *slots, "finish", "inspect"]
    expected = [{"init": True}, {"action": "State::begin_level", "args": [panel]},
                *[{"action": "State::discover", "args": [s]} for s in slots],
                {"action": "State::finish_level", "args": []},
                {"action": "State::inspect", "args": []}]
    options = dict(text=True, stdin=subprocess.PIPE, stdout=subprocess.PIPE)
    test = "search::keep_bridge::serve"
    with (out / "session.jsonl").open("x") as log, subprocess.Popen(
            [binary, "--ignored", "--exact", test, "--nocapture"],
            env={**os.environ, "KEEP_FIXTURE": str(fixture), "KEEP_PANEL": panel}, **options) as engine, subprocess.Popen(
            args, **options) as oracle:
        try:
            for line in oracle.stdout:
                request = json.loads(line)
                if "drive" in request:
                    report = request["drive"]
                    break
                i = len(lines)
                if seed is not None and 2 <= i < 2 + len(slots):
                    (slot,) = request["args"]
                    require(slot in pending, "disabled seeded delivery")
                    commands[i-1] = slot
                    expected[i]["args"] = [slot]
                require(request == expected[i], f"unexpected input {request}")
                event = {} if i == 0 else request.copy()
                if i:
                    command = commands[i - 1]
                    send(engine.stdin, command)
                    response = next((s[5:] for s in engine.stdout if s.startswith("KEEP ")), "")
                    require(bool(response), f"missing {command} observation")
                    data = json.loads(response)
                    raw.append(data)
                    print(json.dumps([request, data]), file=log, flush=True)
                    if command == "begin":
                        phase, active = "Open", request["args"][0]
                        pending = [SLOTS[k] for k in PANELS[panel].columns]
                        result = {**empty, "prior": prior(data["parents"], data["initial"])}
                    elif command in pending:
                        pending.remove(command)
                        arrivals.append({"worker": {0: "Left", 1: "Right"}[data["worker"]],
                                         "item": item(data, roots)})
                        for row in data["inserted"]:
                            ((_, state, held),) = data["checks"]
                            require(state == row["state"], "provisional state mismatch")
                            provisional.append({"item": item(row, roots), "violated": not held})
                    elif command == "finish":
                        require(not pending, "incomplete batch")
                        phase, provisional = "Closed", []
                        result = publication(data["barrier"], raw[0]["initial"], data["problem"])
                    elif command == "inspect":
                        phase = "Inspected"
                        observed = publication(data, raw[0]["initial"], raw[-2]["problem"])
                    else:
                        raise ValueError(command)
                event["state"] = {"phase": phase, "panel": active, "pending": pending.copy(),
                                  "batch": {"arrivals": arrivals.copy(), "result": result},
                                  "provisional": provisional.copy(), "observed": observed}
                lines.append(event)
                print(json.dumps(event), file=log, flush=True)
                send(oracle.stdin, json.dumps(event["state"]))
            else:
                raise ValueError("missing drive verdict")
            engine.stdin.close()
            tail = engine.stdout.read()
            require(engine.wait() == 0 and "test result: ok. 1 passed;" in tail,
                    f"candidate failed: {tail}")
            require(oracle.wait() == 0, "reference driver failed")
        finally:
            for child in (engine, oracle):
                if child.poll() is None:
                    child.kill()
    (out / "trace.jsonl").write_text("".join(json.dumps(e) + "\n" for e in lines))
    return {"events": lines, "engine": raw, "drive": report}
