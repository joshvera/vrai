"""G2 accounting controls. No kernel evidence is produced here."""

from pathlib import Path
import json
import subprocess
import sys
from tempfile import TemporaryDirectory

from cohort import classify, rescore, run_cases, score, summarize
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
    again = rescore(out, root / "rescored")
    require(results == again, "rescore changed captured results")
    (out / "01.stdout").write_bytes((out / "01.stdout").read_bytes() + b" ")
    changed = rescore(out, root / "changed")
    require(changed[0]["status"] == "invalid_report" and changed[1:] == results[1:],
            "changed capture credited or intact siblings lost")


def corruptions(root: Path, case: Case) -> None:
    for mode in ("pair", "replay"):
        (root / "proof-only" / "case").write_text(mode)
        proc = subprocess.run([str(root / "spock"), "check", str(root / case.entry),
                               "--model", case.model, "--experimental-certify"], capture_output=True)
        require(summarize([score(case, proc, 1)])["automated"] == 1, "lost intact report")
        for mutation in ("truncate", "conclusion", "metrics", "phase", "filter", "rows"):
            r = json.loads(proc.stdout)
            evidence = r["artifact"]["evidence"]
            conclusion = r["evidence"]["conclusion"]
            if mutation == "truncate":
                (evidence["closure"]["states"] if mode == "pair" else evidence["failure"]["trace"]).pop()
            elif mutation == "conclusion":
                if mode == "pair":
                    conclusion["covered"] = []
                else:
                    conclusion["slot"] += 1
            elif mutation == "metrics":
                r["verification"][0]["peak_bytes"] = -1
            elif mutation == "phase":
                r["verification"][0]["phase"] = "FiniteGenerate"
            elif mutation == "filter":
                r["verification"][0]["phase"] = ("FiniteVerify" if "constraints" in case.mandatory
                                                  else "FilteredVerify")
            else:
                r["evidence"]["mandatory"][0]["status"] = "refuted"
            bad = subprocess.CompletedProcess(proc.args, proc.returncode, json.dumps(r).encode(), b"")
            row = score(case, bad, 1)
            require(row["status"] == "invalid_report" and summarize([row])["automated"] == 0,
                    f"{mode} credited {mutation}")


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
    corruptions(root, sample)
    corruptions(root, Case("filtered.spock", "one_proc", "control", "atoms",
                           sample.invariants, ("constraints", *sample.mandatory)))
    refusal_round(root)
    print("cohort controls passed, disposable transport only")


if __name__ == "__main__":
    with TemporaryDirectory(dir="/private/tmp") as directory:
        controls(Path(sys.argv[1]).resolve(), Path(directory))
