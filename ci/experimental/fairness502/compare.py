"""Compare lowered programs and explicit exact outcomes on the same sources."""
import hashlib
import json
import re
import subprocess
import tempfile
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

OUT = Path("evidence")
SIDES = [Path(s) / "spock" for s in ("base", "candidate")]


def inventory(root: Path):
    files = sorted(str(p.relative_to(root)) for d in ("examples", "specs")
                   for p in (root / d).rglob("*.spock"))
    run = subprocess.run(["target/gate/examples/ast_dump", *files], cwd=root,
                         stdout=subprocess.PIPE, check=True, timeout=180)
    rows = [json.loads(line) for line in run.stdout.splitlines()]
    assert files and [row["entry"] for row in rows] == files
    result = {}
    for row in rows:
        if "error" in row:
            result[row["entry"], None] = row["error"]
            continue
        assert sorted(row["models"]) == sorted(row["lowered"])
        for name, error in row["lowered"].items():
            result[row["entry"], name] = error
    print(root, len(files), "files", len(result), "entries including file errors")
    return result


def observe(root: Path, case: tuple[str, str], error: str | None):
    if error is not None:
        return {"refused": error}
    path, model = case
    command = ["target/gate/spock", "check", "--local", "--no-config", "--no-cache",
               "--workers", "1", "--model", model, path]
    with tempfile.TemporaryDirectory() as tmp:
        file = Path(tmp) / "ir.json"
        subprocess.run([*command, "--ir-json", str(file)], cwd=root, check=True, timeout=60)
        program = json.loads(file.read_bytes())
        for i, name in enumerate(program["files"]):
            program["files"][i] = name.removeprefix(str(root.resolve()) + "/")
        digest = hashlib.sha256(json.dumps(program, sort_keys=True).encode()).hexdigest()
        row = {"ir": digest, "fairness": len(program["model"]["fairness"])}
    try:
        run = subprocess.run([*command, "--exact", "--ignore-expect", "--json",
                              "--max-memory", "2G"], cwd=root, capture_output=True, timeout=120)
    except subprocess.TimeoutExpired:
        return row | {"limit": "timeout"}
    if run.returncode < 0 or not run.stdout.strip():
        return row | {"invalid": run.returncode}
    report = json.loads(run.stdout)
    assert (report["spec"], report["model"]) == case
    verdict = report["outcome"]
    if "out of available memory" in str(verdict.get("message", "")).lower():
        return row | {"limit": "memory"}
    return row | {"exit": run.returncode, "unchecked": report["unchecked"],
                  "verdict": {k: verdict[k] for k in ("kind", "name", "message", "cause")
                              if k in verdict}}


def tests():
    def results(side: str):
        text = (OUT / f"{side}.tests").read_text()
        return dict(re.findall(r"^test (\w+) \.\.\. (ok|FAILED)$", text, re.M))
    red, green = results("base"), results("candidate")
    failed = {name for name, result in red.items() if result == "FAILED"}
    assert len(red) == 8 and len(green) == 9 and red.keys() <= green.keys()
    assert failed == {n for n in red if n.startswith("fairness_of_")} | {
        "a_quantified_name_is_local_to_its_fairness_clause"}
    assert len(failed) == 5 and set(green.values()) == {"ok"}
    assert [int((OUT / f"{s}.status").read_text()) for s in ("base", "candidate")] == [101, 0]


def main():
    sources = [inventory(root) for root in SIDES]
    assert sources[0].keys() == sources[1].keys()
    def pair(case):
        a, b = [observe(root, case, source[case]) for root, source in zip(SIDES, sources)]
        return {"case": case, "base": a, "candidate": b}
    counts = Counter()
    with (OUT / "models.jsonl").open("w") as output, ThreadPoolExecutor(2) as pool:
        for row in pool.map(pair, sources[0]):
            print(json.dumps(row), file=output, flush=True)
            a, b = row["base"], row["candidate"]
            if a != b or "limit" in a or "invalid" in a:
                print(row)
            counts["total"] += 1
            counts["invalid"] += int("invalid" in a or "invalid" in b)
            counts["different"] += int(a != b)
            counts["same_ir"] += int("ir" in a and a["ir"] == b.get("ir"))
            counts["same_refusal"] += int("refused" in a and a == b)
            counts["same_report"] += int("verdict" in a and a == b)
            counts["fairness"] += int(bool(a.get("fairness")))
            if counts["total"] % 50 == 0:
                print(counts)
    print(counts)
    tests()
    assert counts["total"] > 100 and counts["same_report"] > 100 and not counts["invalid"]


if __name__ == "__main__":
    main()
