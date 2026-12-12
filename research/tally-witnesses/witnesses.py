"""Experimental F0024 batch witnesses for the recorded seed 867 prefix."""

import argparse
import hashlib
import json
import subprocess
from pathlib import Path

CHECKER = "5f0f116408eecdcf20362f4dde949174af984ed59746e1bb0cd5ca2061e2326c"
MODEL = "a80d02275b3014bfd7214e5394eed9ce05e13fb38cd2c05d8b37733c5d42d7d0"
BACKEND = "recorded-backend"
CLIENT = "synthetic-client"
CLEAN = "synthetic-clean"
DIGESTS = {
    BACKEND: "c77a4798f1b3adb018cce43dc8fb81348735242d5e4aa64271dfd49ac770dd57",
    CLIENT: "f590de9b13cf4e06bcb1a94eef4611259224546c0408bbbbb68572989013f164",
    CLEAN: "4b15c32cdbce0f0674efe7a31202e0b34d4a1cab53bfa1b53c4937e927160835",
}


def pinned(name: str, data: bytes, expected: str) -> None:
    actual = hashlib.sha256(data).hexdigest()
    if actual != expected:
        raise ValueError(f"{name}: expected SHA-256 {expected}, got {actual}")


def replace_last(trace: bytes, row: dict) -> bytes:
    prefix, _ = trace.rsplit(b"\n", 1)
    return prefix + b"\n" + json.dumps(row, separators=(",", ":")).encode()


def fixtures() -> dict[str, bytes]:
    backend = Path(__file__).with_name("backend-867.jsonl").read_bytes()
    pinned(BACKEND, backend, DIGESTS[BACKEND])
    row = json.loads(backend.splitlines()[-1])
    row["state"].update(store={"counts": [2, 0], "total": 2}, display=[2, 0])
    client = replace_last(backend, row)
    row["state"]["ack"] = [2, 0]
    return {BACKEND: backend, CLIENT: client, CLEAN: replace_last(backend, row)}


def evidence(name: str, trace: bytes) -> None:
    rows = trace.splitlines()
    if len(rows) != 17:
        raise ValueError(f"{name}: expected 17 rows, got {len(rows)}")
    for line, raw in enumerate(rows, 1):
        state = json.loads(raw)["state"]
        for path in (
            "store.total",
            "store.counts",
            "local",
            "sent",
            "ack",
            "display",
            "net.pending",
        ):
            value = state
            for key in path.split("."):
                value = value.get(key) if isinstance(value, dict) else None
            if value is None:
                raise ValueError(f"{name}: line {line} missing {path}")
    # Exact bytes also bind the action sequence, vector shapes and all values.
    pinned(name, trace, DIGESTS[name])


def delivery(count: int) -> dict:
    return {
        "action": "State::deliver",
        "args": [0, count],
        "state": {
            "store": {"total": 2, "counts": [2, 0]},
            "delivered": [2, 0],
            "local": [3, 0],
            "sent": [2, 0],
            "ack": [2, 0],
            "display": [2, 0],
            "peak": [2, 0],
            "net": {"pending": [[0, 1]] if count == 2 else []},
        },
    }


def expected_outcome(name: str) -> dict:
    if name == CLEAN:
        return {"kind": "matches"}
    ack = {"path": "ack", "seen": [1, 0], "spec": [2, 0]}
    store = {
        "path": "store",
        "seen": {"total": 1, "counts": [1, 0]},
        "spec": {"total": 2, "counts": [2, 0]},
    }
    differences = [store, ack, {**ack, "path": "display"}] if name == BACKEND else [ack]
    why = {"kind": "differs", "step": delivery(1), "differences": differences}
    return {
        "kind": "diverges",
        "line": 17,
        "misses": [{"from": delivery(2), "why": why}],
    }


def batch(demo: Path, trace: bytes) -> tuple[int, dict]:
    checker = demo / ".spock/bin/spock"
    pinned("checker", checker.read_bytes(), CHECKER)
    pinned("model", (demo / "model/sync.spock").read_bytes(), MODEL)
    result = subprocess.run(
        [
            checker,
            "trace",
            "check",
            "model/sync.spock",
            "-",
            "--root",
            "model",
            "--model",
            "system",
            "--json",
            "--max-states",
            "1000000",
        ],
        cwd=demo,
        input=trace,
        stdout=subprocess.PIPE,
        timeout=30,
    )
    return result.returncode, json.loads(result.stdout)


def verify(name: str, code: int, report: dict) -> None:
    matched = 17 if name == CLEAN else 16
    expected = {
        "exit": 0 if name == CLEAN else 14,
        "version": 3,
        "mode": "trace",
        "search": "breadth_first",
        "model": "system",
        "unchecked": [],
        "matched": matched,
        "outcome": expected_outcome(name),
    }
    actual = {key: report[key] for key in expected if key != "exit"}
    actual["exit"] = code
    # JSON comparison keeps booleans distinct from integers.
    if json.dumps(actual, sort_keys=True) != json.dumps(expected, sort_keys=True):
        raise ValueError(f"{name}: expected {expected}, got {actual}")
    if [step["line"] for step in report["behavior"]] != list(range(1, matched + 1)):
        raise ValueError(f"{name}: incomplete behavior")


def reject_partial_report(code: int, report: dict) -> None:
    outcome = report["outcome"]
    miss = outcome["misses"][0]
    why = miss["why"]
    partial = {**why, "differences": why["differences"][:-1]}
    for misses in ([], [miss, miss], [{**miss, "why": partial}]):
        changed = {**report, "outcome": {**outcome, "misses": misses}}
        try:
            verify(BACKEND, code, changed)
        except ValueError:
            continue
        raise ValueError(f"accepted altered backend misses: {misses}")
    print("rejected missing miss, duplicate miss and truncated differences")


def negative(demo: Path, name: str, trace: bytes, reason: str) -> None:
    # Show why a raw batch match is insufficient for these two controls.
    code, report = batch(demo, trace)
    if code != 0 or report["outcome"] != {"kind": "matches"}:
        raise ValueError(
            f"{name}: unexpected raw batch result {code} {report['outcome']}"
        )
    try:
        evidence(name, trace)
    except ValueError as error:
        if str(error) != f"{name}: {reason}":
            raise
        print(f"{error} (rejected despite batch exit 0)")
        return
    raise ValueError(f"{name}: accepted incomplete evidence")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--experimental",
        action="store_true",
        required=True,
        help="enable experimental batch witnesses",
    )
    parser.add_argument("demo", type=Path)
    demo = parser.parse_args().demo.resolve()
    traces = fixtures()
    for name in (BACKEND, CLIENT, CLEAN):
        trace = traces[name]
        evidence(name, trace)
        code, report = batch(demo, trace)
        verify(name, code, report)
        if name == BACKEND:
            reject_partial_report(code, report)
        outcome = report["outcome"]
        print(f"{name}: exit {code}, matched {report['matched']}, {outcome['kind']}")
        for miss in outcome.get("misses", []):
            print(
                f"  line {outcome['line']} from {miss['from']['args']}: {miss['why']['differences']}"
            )

    client = traces[CLIENT]
    row = json.loads(client.splitlines()[-1])
    del row["state"]["ack"]
    negative(demo, CLIENT, replace_last(client, row), "line 17 missing ack")
    negative(
        demo, BACKEND, traces[BACKEND].rsplit(b"\n", 1)[0], "expected 17 rows, got 16"
    )


if __name__ == "__main__":
    main()
