"""Serve an immutable Tally witness on the experimental M1 protocol pipes."""

import json
import os
from pathlib import Path
import sys

SEED = 867
FAULTS = {
    "missing-divergent": ("recorded-backend", "finalization"),
    "missing-clean": ("synthetic-clean", "observations"),
    "encoder-missing-display": ("synthetic-clean", "observations"),
    "reordered": ("recorded-backend", "failure-prefix"),
    "partial-done": ("recorded-backend", "delivery"),
    "wrong-differences": ("recorded-backend", "report"),
}


def same(label: str, actual: object, expected: object) -> None:
    # JSON equality keeps booleans distinct from integers.
    if json.dumps(actual, sort_keys=True) != json.dumps(expected, sort_keys=True):
        raise ValueError(f"{label}: expected {expected!r}, got {actual!r}")


def reply(row: dict, index: int, fault: str) -> dict:
    state = row["state"]
    if fault == "encoder-missing-display" and index == 16 and state.get("ack") == [2, 0]:
        state = {field: value for field, value in state.items() if field != "display"}
    return {"applied": "took", "state": state} if index else {"state": state}


def alphabet() -> list[dict]:
    return [
        {"action": f"State::{name}", "args": args}
        for device in (0, 1)
        for name, args in (
            [(name, [device]) for name in ("increment", "send", "retry", "refresh")]
            + [(name, [device, count]) for count in (1, 2, 3) for name in ("deliver", "drop")]
        )
    ]


def serve(fault: str) -> int:
    rows = [json.loads(line) for line in Path("trace.jsonl").read_bytes().splitlines()]
    same("fixture rows", len(rows), 17)
    if fault == "missing-divergent":
        del rows[-1]["state"]["display"]
    if fault == "missing-clean":
        del rows[-1]["state"]["ack"]
    if fault == "reordered":
        rows[-2]["state"], rows[-1]["state"] = rows[-1]["state"], rows[-2]["state"]
    if fault == "wrong-differences":
        rows[-1]["state"].update(store={"total": 2, "counts": [2, 0]}, display=[2, 0])

    source, sink = sys.stdin.buffer, sys.stdout.buffer
    with Path("requests.jsonl").open("wb") as requests, Path("replies.jsonl").open("wb") as replies:
        line = source.readline()
        requests.write(line)
        handshake = json.loads(line)
        same("protocol", handshake["protocol"], 1)
        order = lambda item: (item["action"], item["args"])
        same("alphabet", sorted(handshake["inputs"], key=order), sorted(alphabet(), key=order))
        index = 0
        while True:
            if fault == "partial-done" and index == len(rows):
                line = source.readline(16)
                requests.write(line)
                if len(line) != 16 or not line.startswith(b'{"done":') or line.endswith(b"\n"):
                    raise ValueError("partial-done did not read an incomplete terminal")
                return 150
            line = source.readline()
            requests.write(line)
            if not line.endswith(b"\n"):
                raise ValueError("incomplete checker request")
            request = json.loads(line)
            if "done" in request:
                # M1 needs reply EOF before it closes the request stream.
                os.close(sink.fileno())
                same("request EOF after done", source.read().hex(), "")
                Path("terminal.jsonl").write_bytes(line)
                return {"conformance": 14, None: 0}.get(request["done"].get("failure"), 150)
            row = rows[index]
            expected = {"apply": {key: row[key] for key in ("action", "args")}} if index else {
                "start": {"seed": SEED}
            }
            same(f"request at row {index + 1}", request, expected)
            wire = json.dumps(reply(row, index, fault), separators=(",", ":")).encode() + b"\n"
            sink.write(wire)
            sink.flush()
            replies.write(wire)
            index += 1


if __name__ == "__main__":
    sys.exit(serve(sys.argv[1]))
