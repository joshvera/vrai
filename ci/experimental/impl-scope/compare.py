"""Compare the same corpus with two Rust checkers, including lowering refusals."""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import subprocess

OUT = Path("comparison")
ROOT = Path("spock")
FILES = sorted(str(path.relative_to(ROOT)) for d in ["specs", "examples"]
               for path in (ROOT / d).rglob("*.spock"))


def export(binary, side):
    directory = OUT / side
    directory.mkdir()
    run = subprocess.run([binary / "examples/ir_dump", directory.resolve(), *FILES],
                         cwd=ROOT, text=True, stdout=subprocess.PIPE, check=True)
    models = {}
    for line in run.stdout.splitlines():
        row = json.loads(line)
        path, name = row["spec"], row["model"]
        key = f"{path} {name}"
        if key in models:
            raise ValueError(f"duplicate {key}")
        if "error" in row:
            models[key] = {"refused": row["error"]}
        else:
            stem = path.removesuffix(".spock").replace("/", "_")
            data = (directory / f"{stem}__{name}.json").read_bytes()
            models[key] = {"sha256": sha256(data).hexdigest()}
    expected = [line.split(" | ")[0] for line in Path("ci/props_expected.txt").read_text().splitlines()
                if " | model | " in line and not line.startswith("#")]
    if not expected or sorted(models) != sorted(expected):
        raise ValueError(f"{side}: corpus keys differ: {set(expected) ^ models.keys()}")
    return models


def check(binary, key):
    spec, model = key.split(" ", 1)
    cmd = [binary / "spock", "check", spec, "--model", model, "--json", "--no-cache",
           "--ignore-expect", "--max-distinct", "5000000", "--max-memory", "5G", "--workers", "2"]
    try:
        run = subprocess.run(cmd, cwd=ROOT, stdout=subprocess.PIPE, timeout=150)
    except subprocess.TimeoutExpired:
        return {"limit": "150s"}
    report = json.loads(run.stdout)
    if (report["spec"], report["model"]) != (spec, model) or run.returncode < 0:
        raise ValueError(f"{key}: unexpected result {report['outcome']}")
    outcome = report["outcome"]
    if outcome.get("cause") in ("budget", "limit"):
        return {"limit": outcome["cause"]}
    return {"outcome": outcome, "exit": run.returncode, "unchecked": report["unchecked"]}


def main():
    OUT.mkdir()
    bins = {"base": Path("base-bin").resolve(), "head": (ROOT / "target/release").resolve()}
    lowered = {side: export(binary, side) for side, binary in bins.items()}
    changes = {"lowering": [], "verdict": [], "limited": []}
    counts = Counter()
    with (OUT / "models.jsonl").open("w") as out:
        for key in sorted(lowered["head"]):
            ir = {s: lowered[s][key] for s in bins}
            if ir["base"] != ir["head"]:
                changes["lowering"].append(key)
            row = {s: ir[s] if "refused" in ir[s] else check(binary, key)
                   for s, binary in bins.items()}
            if any("limit" in r for r in row.values()):
                changes["limited"].append(key)
            if row["base"] != row["head"]:
                changes["verdict"].append(key)
            print(json.dumps({"key": key, "ir": ir, **row}), file=out, flush=True)
            head = row["head"]
            counts[head["outcome"]["kind"] if "outcome" in head else next(iter(head))] += 1
    summary = {"files": len(FILES), "models": len(lowered["head"]), "counts": counts, **changes}
    text = json.dumps(summary, indent=2)
    (OUT / "changes.json").write_text(text + "\n")
    print(text)


if __name__ == "__main__":
    main()
