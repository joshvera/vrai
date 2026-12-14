"""Experimental one-call driver for refusal.spock."""
import json
import os
import sys
from pathlib import Path


def drive(name: str) -> None:
    with (Path(os.environ["PROBE_LOG"]) / f"{name}.jsonl").open("x") as log:
        for line in sys.stdin:
            request = json.loads(line)
            match request["op"]:
                case "reset":
                    reply = {"state": {"tx": []}}
                case "step":
                    reply = {
                        "outcome": "took" if name == "disabled_success" else "refused",
                        "state": {"tx": ["t1"] if name == "mutation" else []},
                    }
                case "quit":
                    print(json.dumps({"request": request}), file=log)
                    return
                case other:
                    raise ValueError(other)
            print(json.dumps({"request": request, "reply": reply}), file=log, flush=True)
            print(json.dumps(reply), flush=True)


if __name__ == "__main__":
    drive(sys.argv[1])
