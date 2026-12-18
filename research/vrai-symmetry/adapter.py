"""Translate actual engine snapshots to the six fields of the registered State."""
from __future__ import annotations

from dataclasses import asdict
import json
import os
from pathlib import Path
import subprocess
from typing import Any, TextIO

from projection import Projection, Unmodelled
from schedules import PANELS, SLOTS

Json = dict[str, Any]


def require(ok: bool, why: str) -> None:
    if not ok:
        raise ValueError(why)


def send(stream: TextIO, line: str) -> None:
    print(line, file=stream, flush=True)


def drive(driver: Path, binary: Path, fixture: Path, panel: str, order: str, out: Path,
          seed: int | None = None) -> Json:
    """Every accepted drive input synchronously calls the candidate before observation."""
    raw: list[Json] = []
    requests: list[Json] = []
    drain: list[str] = []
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
        def observe(command: str, request: Json) -> Json:
            send(engine.stdin, command)
            response = next((s[5:] for s in engine.stdout if s.startswith("KEEP ")), "")
            require(bool(response), f"missing {command} observation")
            data = json.loads(response)
            raw.append(data)
            print(json.dumps([request, data]), file=log, flush=True)
            return data

        try:
            for line in oracle.stdout:
                request = json.loads(line)
                if "drive" in request:
                    report = request["drive"]
                    break
                i = len(requests)
                requests.append(request)
                if seed is not None and 2 <= i < 2 + len(slots):
                    (slot,) = request["args"]
                    require(slot in pending, "disabled seeded delivery")
                    commands[i-1] = slot
                    expected[i]["args"] = [slot]
                require(request == expected[i], f"unexpected input {request}")
                event = {} if i == 0 else request.copy()
                if i:
                    command = commands[i - 1]
                    data = observe(command, request)
                    project = Projection(i, roots)
                    try:
                        if command == "begin":
                            phase, active = "Open", request["args"][0]
                            pending = [SLOTS[k] for k in PANELS[panel].columns]
                            initial = project.checks(data, "initial")
                            result = {**empty, "prior": project.prior(data, initial)}
                        elif command in pending:
                            pending.remove(command)
                            arrival, inserted = project.delivery(data)
                            arrivals.append(arrival)
                            provisional.extend(inserted)
                        elif command == "finish":
                            require(not pending, "incomplete batch")
                            phase, provisional = "Closed", []
                            problem = project.read(data, "problem")
                            result = project.publication(project.read(data, "barrier"), initial, problem)
                        elif command == "inspect":
                            phase = "Inspected"
                            observed = project.publication(data, initial, problem)
                        else:
                            raise ValueError(command)
                    except Unmodelled as rejection:
                        reply = {"unmodelled": asdict(rejection)}
                        print(json.dumps(reply, sort_keys=True), file=log, flush=True)
                        send(oracle.stdin, json.dumps(reply, sort_keys=True))
                        continue
                event["state"] = {"phase": phase, "panel": active, "pending": pending.copy(),
                                  "batch": {"arrivals": arrivals.copy(), "result": result},
                                  "provisional": provisional.copy(), "observed": observed}
                lines.append(event)
                print(json.dumps(event), file=log, flush=True)
                send(oracle.stdin, json.dumps(event["state"]))
            else:
                raise ValueError("missing drive verdict")
            # A rejected observation ends the oracle prefix. Continue *only*
            # the engine, in increasing slot order, to retain the whole barrier.
            if report["status"] != "match":
                require(len(raw) == report["step"], "drive step differs from raw prefix")
                drain = [SLOTS[k] for k in sorted(SLOTS) if SLOTS[k] in pending]
                if len(raw) < len(slots) + 2:
                    drain.append("finish")
                if len(raw) < len(slots) + 3:
                    drain.append("inspect")
                for command in drain:
                    observe(command, {"drain": command})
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
    return {"events": lines, "engine": raw, "drive": report,
            "requests": requests, "drain": drain}
