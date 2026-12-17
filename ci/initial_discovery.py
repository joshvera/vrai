"""D3: compare all determinism models. Every timeout or missing report is a failure."""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import re
import subprocess
import sys

from determinism import CHECK, corpus


def check(binary: Path, path: str, model: str, vm: bool, output: Path) -> tuple[int, dict]:
    env = os.environ.copy()
    env.pop("SPOCK_VM", None)
    if vm:
        env["SPOCK_VM"] = "1"
    cmd = [binary, *CHECK, "--workers", "1" if vm else "4", path]
    if model:
        cmd.extend(["--model", model])
    output.parent.mkdir(parents=True, exist_ok=True)
    status = output.with_suffix(".exit")
    with output.open("w") as stdout, output.with_suffix(".stderr").open("w") as stderr:
        try:
            run = subprocess.run(cmd, env=env, stdout=stdout, stderr=stderr, timeout=120)
        except subprocess.TimeoutExpired:
            status.write_text("timeout\n")
            raise ValueError("timeout (120s)") from None
    status.write_text(f"{run.returncode}\n")
    row = json.loads(output.read_text())
    # A field named seconds inside a trace is model data.
    del row["seconds"]
    return run.returncode, row


def validate(model: str, code: int, row: dict) -> None:
    if not model:
        if (code == 150 and row["model"] is None
                and row["outcome"]["message"] == "this file has no model"):
            return
        raise ValueError("expected the library-only diagnostic")
    if row["model"] != model or code not in (0, 10, 11, 12, 13):
        raise ValueError(f"unexpected model or incomplete check (exit {code})")
    if row["outcome"]["kind"] in ("error", "unknown"):
        raise ValueError(str(row["outcome"]))
    if "obligations" not in row:
        if not isinstance(row["trace"], list) or not all(
            type(row[key]) is int for key in ("distinct", "generated", "depth")
        ):
            raise ValueError("missing trace or counts")


def shard_cases(index: int) -> dict[str, list[tuple[str, str]]]:
    if index not in (0, 1):
        raise ValueError("expected shard 0 or 1")
    paths = corpus(".")
    models = []
    libraries = []
    for path in paths:
        names = re.findall(r"^\s*model\s+(\w+)\s*\{", Path(path).read_text(), re.M)
        if path == "examples/effects/ring_spec.spock" and not names:
            libraries.append((path, ""))
            continue
        if not names:
            raise ValueError(f"no models in {path}")
        models.extend((path, name) for name in names)
    pairs = {(r["spock"], r["model"]) for r in json.loads(Path("specs/pairs.json").read_text())}
    if (len(models) != 293 or len(set(models)) != 293 or len(libraries) != 1
            or len(pairs) != 179 or not pairs <= set(models)):
        raise ValueError("expected 293 distinct models including 179 oracles and one separate library")
    return {
        "oracle": sorted(pairs)[index::2],
        "additional": sorted(set(models) - pairs)[index::2],
        "library": libraries[index::2],
    }


def main(before: Path, after: Path, out: Path, backend: str, index: int) -> int:
    if backend not in ("jit4", "vm1") or before.samefile(after):
        raise ValueError("need a known backend and two independent builds")
    groups = shard_cases(index)
    (out / "inventory.json").write_text(json.dumps(groups, indent=2) + "\n")
    failed = []
    for group, cases in groups.items():
        totals = Counter()
        # Overlap one-worker VM checks of known oracle pairs only. The larger
        # proof models and four-worker checks have the whole runner each.
        with ThreadPoolExecutor(2 if backend == "vm1" and group == "oracle" else 1) as pool:
            for path, model in cases:
                label = f"{group} {backend} {path} {model}"
                print(label, flush=True)
                tasks = {
                    side: pool.submit(check, binary, path, model, backend == "vm1",
                                      out / backend / side / path / ((model or "library") + ".jsonl"))
                    for side, binary in (("before", before), ("after", after))
                }
                results = []
                for side, task in tasks.items():
                    try:
                        results.append(task.result())
                    except (KeyError, TypeError, ValueError) as error:
                        failed.append(f"{label} {side}: {error}")
                        print(failed[-1], flush=True)
                if len(results) != 2:
                    continue
                try:
                    old, new = results
                    if json.dumps(old, sort_keys=True) != json.dumps(new, sort_keys=True):
                        raise ValueError("exit or JSON report differs")
                    validate(model, *old)
                except (KeyError, TypeError, ValueError) as error:
                    failed.append(f"{label}: {error}")
                    print(failed[-1], flush=True)
                    continue
                row = old[1]
                totals["matched"] += 1
                if not model:
                    totals["libraries"] += 1
                elif "obligations" in row:
                    totals["proofs"] += 1
                else:
                    totals["checks"] += 1
                    totals["nonempty_traces"] += bool(row["trace"])
                    totals["trace_steps"] += len(row["trace"])
        print(group, backend, len(cases), dict(totals), flush=True)
    print(f"{len(failed)} differing or incomplete results", *failed, sep="\n")
    return int(bool(failed))


if __name__ == "__main__":
    _, base, head, output, backend, shard = sys.argv
    sys.exit(main(Path(base).resolve(), Path(head).resolve(), Path(output).resolve(), backend, int(shard)))
