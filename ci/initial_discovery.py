"""D3: compare both CLIs on every determinism input, with no speed cutoff."""
from collections import Counter
import json
import os
from pathlib import Path
import re
import subprocess
import sys

from determinism import CHECK, corpus


def check(binary: Path, path: str, vm: bool, output: Path) -> tuple[int, list[dict]]:
    env = os.environ.copy()
    env.pop("SPOCK_VM", None)
    if vm:
        env["SPOCK_VM"] = "1"
    run = subprocess.run(
        [binary, *CHECK, "--workers", "1" if vm else "4", path],
        env=env, capture_output=True, text=True,
    )
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(run.stdout)
    output.with_suffix(".stderr").write_text(run.stderr)
    output.with_suffix(".exit").write_text(f"{run.returncode}\n")
    rows = [json.loads(line) for line in run.stdout.splitlines()]
    for row in rows:
        # A field named seconds inside a trace is model data.
        del row["seconds"]
    return run.returncode, rows


def validate(path: str, code: int, rows: list[dict]) -> None:
    if path == "examples/effects/ring_spec.spock":
        if (code == 150 and len(rows) == 1 and rows[0]["model"] is None
                and rows[0]["outcome"]["message"] == "this file has no model"):
            return
        raise ValueError("expected the library-only diagnostic")
    models = re.findall(r"^\s*model\s+(\w+)\s*\{", Path(path).read_text(), re.M)
    if not models or Counter(models) != Counter(row["model"] for row in rows):
        raise ValueError(f"missing or unexpected models, expected {models}")
    if code not in (0, 10, 11, 12, 13):
        raise ValueError(f"incomplete or failed check (exit {code})")
    for row in rows:
        if row["outcome"]["kind"] in ("error", "unknown"):
            raise ValueError(str(row["outcome"]))
        if "obligations" not in row:
            if not isinstance(row["trace"], list) or not all(
                type(row[key]) is int for key in ("distinct", "generated", "depth")
            ):
                raise ValueError("missing trace or counts")


def main(before: Path, after: Path, out: Path) -> int:
    paths = corpus(".")
    if not paths or before.samefile(after):
        raise ValueError("need a corpus and two independent builds")
    failed = []
    for backend in ("jit4", "vm1"):
        totals = Counter()
        for path in paths:
            print(backend, path, flush=True)
            try:
                old, new = [
                    check(binary, path, backend == "vm1", out / backend / side / (path + ".jsonl"))
                    for side, binary in (("before", before), ("after", after))
                ]
                if json.dumps(old, sort_keys=True) != json.dumps(new, sort_keys=True):
                    raise ValueError("exit or JSON report differs")
                validate(path, *old)
            except (KeyError, TypeError, ValueError) as error:
                failed.append(f"{backend} {path}: {error}")
                print(failed[-1], flush=True)
                continue
            totals["files"] += 1
            for row in old[1]:
                if row["model"] is None:
                    totals["libraries"] += 1
                elif "obligations" in row:
                    totals["proofs"] += 1
                else:
                    totals["checks"] += 1
                    totals["nonempty_traces"] += bool(row["trace"])
                    totals["trace_steps"] += len(row["trace"])
        print(backend, len(paths), dict(totals), flush=True)
    print(f"{len(failed)} differing or incomplete comparisons", *failed, sep="\n")
    return int(bool(failed))


if __name__ == "__main__":
    sys.exit(main(*(Path(arg).resolve() for arg in sys.argv[1:])))
