"""Exercise the experimental report executable against isolated capture mutations."""
import json
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

from gaps import directory, require

FERRY = "examples/tide_ferry.spock recurring_windows"
TRACE = "examples/sensor_trace.spock stale_at_start"
LEASE = "examples_lease_deadline__one_change"
BAG = "examples_effects_token_ring__bag"


def report(d: Path):
    return subprocess.run([sys.executable, "gaps.py", "--experimental", d],
                          capture_output=True, text=True)


def fixture(source: Path, d: Path):
    for name in ("graphs", "exports", "pins", "export.sha256.json", "base/formal", "target"):
        path = d / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.symlink_to(source / name)
    shutil.copytree(source / "base/ci", d / "base/ci", ignore=shutil.ignore_patterns("__pycache__"))
    shutil.copytree(source / "ir", d / "ir")
    for folder in ("examples", "specs"):
        shutil.copytree(source / "base/spock" / folder, d / "base/spock" / folder)
    for name in ("lower.json", "census", "capture.sha256.json"):
        shutil.copyfile(source / name, d / name)


def faults(d: Path):
    ledger = d / "base/ci/props_expected.txt"
    original = ledger.read_text()
    ledger.write_text(original.replace(TRACE + " | model | run ", TRACE + " | model | run stale "))
    yield TRACE + ": model settings differ"
    prop = "temporal State::starts_empty"
    ledger.write_text("".join(line for line in original.splitlines(True)
                              if not line.startswith(f"{TRACE} | {prop} |")))
    yield f"property ledger: missing {[(TRACE, prop)]}, unexpected []"
    ledger.write_text(original)

    lower = d / "lower.json"
    raw = lower.read_bytes()
    data = json.loads(raw)
    rows = data["models"]
    bag = next(r for r in rows if r["model"] == BAG)
    lease = next(r for r in rows if r["model"] == LEASE)
    bag["class"] = "match"
    lower.write_text(json.dumps(data))
    yield f"spike exceptions: missing {[BAG]}, unexpected []"
    bag["class"] = "differ"
    lower.write_text(json.dumps(dict(data, models=[r for r in rows if r != lease])))
    yield f"lowering: missing {[LEASE]}, unexpected []"
    lease["proved"]["checked"] = False
    lower.write_text(json.dumps(data))
    yield f"F0020 proved: missing {[LEASE]}, unexpected []"
    lower.write_bytes(raw + b" ")
    yield "stale capture: lower.json"
    lower.write_bytes(raw)

    census = d / "census"
    raw = census.read_bytes()
    records = [json.loads(line) for line in raw.splitlines() if line.startswith(b"{")]
    models = {r["spec"] + " " + r["model"]: r for r in records if "spec" in r}
    ferry = models[FERRY]
    require(ferry["translated"] == ["eventually_across"] and ferry["ignored"] == [],
            "expected a translated ferry property and no ignored settings")

    def write(rows):
        census.write_text("".join(json.dumps(r) + "\n" for r in rows))

    write(r for r in records if r != models[TRACE])
    yield f"Lean models: missing {[tuple(TRACE.split())]}, unexpected []"
    for change, field in [
        ({"translated": [], "unsupported": [["eventually_across", None]]}, "unsupported"),
        ({"translated": [], "unsupported": [["eventually_across", "  "]]}, "unsupported"),
        ({"ok": False, "error": ""}, "error"),
        ({"ok": 1}, "ok"), ({"fairness": True}, "fairness"),
        ({"translated": "eventually_across"}, "translated"),
        ({"ignored": [False]}, "ignored"), ({}, "ignored"),
    ]:
        changed = {**ferry, **change}
        if not change:
            del changed["ignored"]
        write(changed if r is ferry else r for r in records)
        yield f"{FERRY}: invalid {field}"
    write(dict(ferry, ignored=["fairness"]) if r is ferry else r for r in records)
    yield FERRY + ": ignored fairness"
    entry = next(r for r in records if r.get("entry") == ferry["spec"])
    request = next(r for r in entry["requests"] if r["model"] == ferry["model"])
    request["fairness"] = 1
    write(records)
    yield FERRY + ": invalid fairness request"
    write([])
    yield "empty Lean census"
    census.write_bytes(raw + b"\n")
    yield "stale capture: census"
    census.write_bytes(raw)

    lease_file = d / "base/spock/examples/lease_deadline.spock"
    original = lease_file.read_bytes()
    prefix, marker, declaration = original.partition(b"model one_change {")
    require(marker and b"model two_changes {" in prefix and declaration.strip().endswith(b"}"),
            "expected one_change as the last model")
    lease_file.write_bytes(prefix)
    expected = "stale capture: examples/lease_deadline.spock"
    attempt = subprocess.run([sys.executable, "capture.py", "--experimental", d],
                             capture_output=True, text=True)
    require(attempt.returncode == 1 and attempt.stderr.splitlines()[-1:] == ["ValueError: " + expected],
            "capture accepted changed source or failed elsewhere")
    print("capture rejected exit=1", expected)
    yield expected
    lease_file.write_bytes(original)

    ir = d / "ir" / (LEASE + ".json")
    ir.write_bytes(b"")
    yield "stale capture: ir/" + ir.name


def main():
    source = directory().resolve()
    require(sys.flags.optimize == 2, "controls require PYTHONOPTIMIZE=2")
    clean = report(source)
    require(clean.returncode == 0, clean.stderr)
    totals, *rows = map(json.loads, clean.stdout.splitlines())
    counts = totals["counts"]
    ranked = {reason: n for n, reason in totals["affected_models"]}
    require(all(type(n) is int for n in [*counts.values(), *ranked.values()]),
            "expected integer model counts")
    structural = {row["model"] for row in rows for diff in row["differences"]
                  if isinstance(diff, dict) and diff["diagnostic"] == "structural"}
    checks = {
        "one_change": any(row["model"] == "examples/lease_deadline.spock one_change"
                          and row["proved"] is True for row in rows),
        "models": len(rows) == counts["models"] == 264,
        "fairness": counts.get("ignored fairness") == 0,
        "normalisation": counts.get("spike normalizer succeeds") == 6,
        "structural": counts.get("structural differences") == 2 and structural == {
            "specs/bosco.spock four", "specs/sliding_puzzles.spock klotski"},
        "next": ranked.get("spike difference: next") == 6,
        "stepProps": ranked.get("spike difference: stepProps") == 1,
    }
    failed = [label for label, passed in checks.items() if not passed]
    print(f"clean exit=0 models={len(rows)} failed={failed}")
    passed = total = 0
    with TemporaryDirectory(dir=source) as tmp:
        d = Path(tmp)
        fixture(source, d)
        for expected in faults(d):
            total += 1
            result = report(d)
            error = result.stderr.splitlines()[-1] if result.stderr else ""
            detected = (result.returncode == 1 and not result.stdout
                        and error == "ValueError: " + expected)
            passed += detected
            print("detected" if detected else "MISSED", f"exit={result.returncode}", expected)
            if not detected and result.returncode:
                print(error)
    print(f"detected {passed}/{total} faults, optimize={sys.flags.optimize}")
    require(not failed and passed == total > 0, "incomplete report checks")


if __name__ == "__main__":
    main()
