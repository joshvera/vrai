"""G2 accounting controls. No kernel evidence is produced here."""

from pathlib import Path
import json
import subprocess
import sys
from tempfile import TemporaryDirectory

from cohort import classify, run_cases, summarize
from cohort_sources import Case, manifest
from driver import require
from driver_transport import cases as transport


def refusal_round(root: Path) -> None:
    """Exercise every Rust binding with a test boundary that cannot certify."""
    worker = root / "proof-only" / "driver.py"
    worker.write_text('''import json, sys
if sys.argv[1] == "pins":
    print(json.dumps("0" * 64))
elif sys.argv[1] == "propose":
    q = json.load(sys.stdin)["request"]
    if q["requests"]:
        result = dict(status="unsupported", reason="model frame or policy", affected=[])
    else:
        result = dict(status="inconclusive", obligation="more than 1024 states")
    print(json.dumps(dict(conclusion=result, artifact=None)))
else:
    sys.exit("a refusal cannot enter verification")
''')
    out = root / "transport-only"
    print("Synthetic refusals for accounting only. No kernel run.", flush=True)
    subprocess.run([sys.executable, "-B", "-OO", str(Path(__file__).with_name("cohort.py")),
                    str(root), "current", str(out)], check=True)
    results = [json.loads(line) for line in (out / "results.jsonl").read_text().splitlines()]
    summary = json.loads((out / "summary.json").read_text())
    require([(r["entry"], r["model"]) for r in results] == list(manifest()), "coverage drift")
    require(summary["automated"] == summary["unreported"] == 0
            and summary["categories"] == {"unsupported_syntax": 35, "resource_limit": 7}
            and summary["requests"] == {"unsupported": 70}
            and sum(summary["mandatory"].values()) == 140, "incorrect rejection totals")


def controls(installation: Path, root: Path) -> None:
    rows = manifest()
    require(len(rows) == 42, "wrong denominator")
    for status, reason, category in [
        ("unsupported", "model frame or policy", "unsupported_syntax"),
        ("unsupported", "typing of a resolved declaration or request", "missing_generic_machinery"),
        ("inconclusive", "more than 1024 states", "resource_limit"),
        ("inconclusive", "initial frontier exceeds 1024 states", "resource_limit"),
        ("inconclusive", "InductionAdvance: open step", "model_specific_reasoning"),
    ]:
        require(classify(status, reason) == category, reason)

    # The real G1 CLI and exporter with a disposable guard double. Exercise
    # ordered capture, malformed evidence and continuation after a failure.
    transport(installation, root)
    mode = root / "proof-only" / "case"
    mode.write_text("normal")
    sample = Case("sample.spock", "one_proc", "control", "atoms",
                  ("State::no_lost_update",), ("initialization", "type_checks"))
    missing = Case("absent.spock", "none", "control", "atoms", (), ())
    omitted = Case("sample.spock", "one_proc", "control", "atoms", (), sample.mandatory)
    out = root / "measure"
    results = run_cases(root / "spock", root, [missing, sample, omitted], out, {})
    require([r["status"] for r in results] == ["evidence_failure", "safe", "invalid_report"],
            "incorrect failure accounting")
    require(results[0]["reason"] and "request" in results[2]["reason"], "missing diagnostic")
    require(results[1]["states"] == 1 and results[1]["strategy"] == "finite", "lost closure")
    require(all(r["command"][-1] == "--experimental-certify" for r in results), "pinned fallback")
    saved = [json.loads(s) for s in (out / "results.jsonl").read_text().splitlines()]
    require(results == saved and summarize(saved)["automated"] == 1, "bad saved totals")
    try:
        run_cases(root / "spock", root, [sample], out, {})
    except FileExistsError:
        pass
    else:
        raise RuntimeError("overwrote a previous run")
    refusal_round(root)
    print("cohort controls passed, disposable transport only")


if __name__ == "__main__":
    with TemporaryDirectory(dir="/private/tmp") as directory:
        controls(Path(sys.argv[1]).resolve(), Path(directory))
