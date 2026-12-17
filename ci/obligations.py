"""Record or replay experimental temporal evidence on one bound source graph."""

import argparse
import hashlib
import json
import subprocess
from pathlib import Path

PIPELINE = Path("formal/Pipeline/.lake/build/bin/pipeline")


def evidence(graph: Path, model: str) -> dict:
    raw = graph.read_bytes()
    result = subprocess.run(
        [PIPELINE, "props", "--experimental-obligations", graph, model],
        stdout=subprocess.PIPE, check=False,
    )
    if raw != graph.read_bytes():
        raise RuntimeError("graph changed during the check")
    row = json.loads(result.stdout)
    if row["model"] != model or row["closure"] not in ("established", "inconclusive"):
        raise ValueError(row)
    if result.returncode != int(row["closure"] != "established"):
        raise RuntimeError((model, result.returncode, row))
    return {"graphSha256": hashlib.sha256(raw).hexdigest(), "report": row}


def matches(saved: dict, computed: dict) -> bool:
    # Ignore object key order only. In particular, false and 0 are different.
    return json.dumps(saved, sort_keys=True) == json.dumps(computed, sort_keys=True)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("graph", type=Path)
    parser.add_argument("model")
    parser.add_argument("--recheck", type=Path)
    args = parser.parse_args()
    current = evidence(args.graph, args.model)
    if args.recheck and not matches(json.loads(args.recheck.read_bytes()), current):
        parser.error("stale or modified evidence")
    print(json.dumps(current, sort_keys=True))
    return int(current["report"]["closure"] != "established")


if __name__ == "__main__":
    raise SystemExit(main())
