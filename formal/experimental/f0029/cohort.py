"""Observe one automatic experimental certification attempt per G2 selection."""

import argparse
from collections import Counter
from dataclasses import asdict
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory
import time

from cohort_packet import verify_report
from cohort_sources import Case, LIST, census, git, manifest
from driver import digest, encode, require
from driver_report import report_for


def classify(status: str, reason: str) -> str:
    """First observed boundary. Preserve the original diagnostic for triage."""
    if status == "unsupported":
        if reason in ("model frame or policy", "unit count", "only state invariant requests are supported",
                      "fairness is outside the safety fragment") or "Machine.Stop." in reason:
            return "unsupported_syntax"
    if status == "inconclusive":
        if re.fullmatch(r"(initial frontier exceeds|more than) [0-9]+ states", reason):
            return "resource_limit"
        if reason.startswith(("InductionAdvance:", "InductionSafety:", "ParametricStep:")):
            return "model_specific_reasoning"
    return "missing_generic_machinery"


def observe(case: Case, proc: subprocess.CompletedProcess) -> dict:
    result = report_for(proc.stdout, proc.returncode, Path(case.entry).name, case.model, "auto")
    if proc.returncode == 150:
        failure = dict(status="evidence_failure", reason=result["error"])
        # Preserve exit 150. A guard stop is also a resource observation.
        if re.search(r'"stop_reason":\s*"(wall time|CPU limit reached|RSS limit|pressure or swap growth)',
                     result["error"]):
            failure["category"] = "resource_limit"
        return failure
    report = result["evidence"]
    require(result["strategy"] == "finite" and report["domain"] == "instance"
            and result["limits"] == dict(states=1024, threads=1, memory_mib=16384),
            "expected default fixed-instance limits and strategy")
    keys = [r["subject"]["key"] for r in report["claims"]]
    require([k["name"] for k in keys] == list(case.invariants)
            and all(k["kind"] == "invariant" and k["occurrence"] == i
                    and k["model"] == report["identity"]["model"] and not k["specialization"]
                    and k["origin"]["setting"]["position"] == i for i, k in enumerate(keys)),
            "missing, reordered or changed invariant request")
    require(sorted(r["subject"] for r in report["mandatory"]) == list(case.mandatory),
            "missing or changed mandatory check")
    conclusion = report["conclusion"]
    status = conclusion["status"]
    data = dict(status=status, strategy=result["strategy"], method=report["method"],
                invocation=result["invocation"], graph=report["identity"]["graph"],
                cli_ms=result["wall_ms"], claims=[r["status"] for r in report["claims"]],
                unresolved=[i for i, r in enumerate(report["claims"])
                            if r["subject"]["resolution"] != "resolved"],
                checks={r["subject"]: r["status"] for r in report["mandatory"]})
    if proc.returncode == 15:
        reason = conclusion["reason" if status == "unsupported" else "obligation"]
        return dict(data, reason=reason, category=classify(status, reason))
    artifact = result["artifact"]
    require(artifact["selection"] == case.model and artifact["surface"]["entry"] == Path(case.entry).name,
            "wrong artifact subject")
    evidence = artifact["evidence"]
    data.update(receipt=report["receipt"], artifact_bytes=len(encode(artifact)),
                verifier_peak_bytes=verify_report(result))
    if status == "safe":
        require(not data["unresolved"], "unresolved request in safety result")
        require(all(s == "established" for s in data["claims"] + list(data["checks"].values())),
                "unestablished safety obligation")
        count = len(evidence["closure"]["states"])
        require(0 < count <= 1024, "closure size outside budget")
        return dict(data, states=count)
    trace = evidence["failure"]["trace"]
    return dict(data, trace_states=len(trace), failure=conclusion.get("failure", conclusion.get("key")),
                slot=conclusion.get("slot"))


def score(case: Case, proc: subprocess.CompletedProcess, wall: float,
          retained_sha256: str | None = None) -> dict:
    sha = digest(proc.stdout)
    try:
        require(retained_sha256 is None or retained_sha256 == sha, "changed stdout capture")
        observed = observe(case, proc)
    except (ValueError, KeyError, TypeError, AttributeError, IndexError, OverflowError) as exc:
        observed = dict(status="invalid_report", reason=str(exc))
        if proc.returncode not in (0, 1, 15, 150):
            observed = dict(status="process_failure",
                            reason=proc.stderr.decode(errors="replace") or f"exit {proc.returncode}")
    return dict(entry=case.entry, model=case.model, family=case.family, batch=case.batch,
                expected=len(case.invariants), command=proc.args, exit=proc.returncode,
                wall_seconds=round(wall, 3), stdout_sha256=sha, **observed)


def run_cases(cli: Path, root: Path, cases: list[Case], out: Path, inventory: dict) -> list[dict]:
    require(cases, "empty cohort")
    out.mkdir(mode=0o700)
    (out / "inventory.json").write_text(json.dumps(inventory, indent=2) + "\n")
    rows = []
    with (out / "results.jsonl").open("x") as stream:
        for index, case in enumerate(cases, 1):
            command = [str(cli), "check", str(root / case.entry), "--model", case.model,
                       "--experimental-certify"]
            start = time.monotonic()
            try:
                proc = subprocess.run(command, capture_output=True)
            except OSError as exc:
                proc = subprocess.CompletedProcess(command, -1, b"", str(exc).encode())
            wall = time.monotonic() - start
            stem = out / f"{index:02}"
            stem.with_suffix(".stdout").write_bytes(proc.stdout)
            stem.with_suffix(".stderr").write_bytes(proc.stderr)
            row = score(case, proc, wall)
            rows.append(row)
            print(json.dumps(row), file=stream, flush=True)
            print(index, case.entry, case.model, row["status"], row.get("reason", ""), flush=True)
    return rows


def summarize(rows: list[dict]) -> dict:
    counts = Counter(r["status"] for r in rows)
    claims = Counter(s for r in rows for s in r.get("claims", []))
    automated = counts["safe"] + counts["violation"] + counts["required_violation"]
    return dict(attempts=len(rows), automated=automated, manual=0, outcomes=counts,
                categories=Counter(r["category"] for r in rows if "category" in r),
                infrastructure=len(rows) - automated - counts["unsupported"] - counts["inconclusive"],
                requests=claims, unreported=sum(r["expected"] for r in rows) - sum(claims.values()),
                unresolved=sum(len(r.get("unresolved", [])) for r in rows),
                mandatory=Counter(s for r in rows for s in r.get("checks", {}).values()),
                total_seconds=round(sum(r["wall_seconds"] for r in rows), 3),
                max_verifier_bytes=max((r["verifier_peak_bytes"] for r in rows
                                        if "verifier_peak_bytes" in r), default=None))


def rescore(source: Path, out: Path) -> list[dict]:
    """Retain provenance and elapsed times, discard every old classification."""
    inventory = json.loads((source / "inventory.json").read_bytes())
    saved = (source / "results.jsonl").read_text().splitlines()
    expected = manifest()
    require(inventory["manifest_sha256"] == digest(LIST.read_bytes())
            and len(saved) == len(inventory["cases"]) == len(expected), "incomplete or changed cohort")
    rows = []
    for index, (key, raw, line) in enumerate(zip(expected, inventory["cases"], saved, strict=True), 1):
        case = Case(**raw)
        old = json.loads(line)
        require(key == (case.entry, case.model) == (old["entry"], old["model"])
                and (case.batch, case.family) == expected[key], "changed cohort order")
        stem = source / f"{index:02}"
        proc = subprocess.CompletedProcess(old["command"], old["exit"],
                                           stem.with_suffix(".stdout").read_bytes(),
                                           stem.with_suffix(".stderr").read_bytes())
        rows.append(score(case, proc, old["wall_seconds"], old["stdout_sha256"]))
    out.mkdir(mode=0o700)
    (out / "results.jsonl").write_text("".join(json.dumps(r) + "\n" for r in rows))
    (out / "source.json").write_text(json.dumps(dict(capture=str(source.resolve()),
        revision=git("rev-parse", "HEAD").decode().strip())) + "\n")
    return rows


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("installation", type=Path, help="installation or retained run for rescore")
    parser.add_argument("version", choices=["pinned", "current", "rescore"])
    parser.add_argument("out", type=Path, nargs="?", help="new run directory, omit for source audit")
    args = parser.parse_args()
    if args.version == "rescore":
        require(args.out is not None, "rescoring needs a fresh output path")
        rows = rescore(args.installation, args.out)
    else:
        cli = args.installation.resolve() / "spock"
        dump = cli.parent / "proof-only" / "surface_ast_dump"
        with TemporaryDirectory(dir="/private/tmp") as folder:
            root = Path(folder)
            cases, meta = census(dump, root, args.version)
            print(json.dumps({k: v for k, v in meta.items() if k != "outside"}), flush=True)
            if args.out is None:
                return 0
            meta.update(revision=git("rev-parse", "HEAD").decode().strip(), cli_sha256=digest(cli.read_bytes()),
                        exporter_sha256=digest(dump.read_bytes()), cases=[asdict(c) for c in cases])
            rows = run_cases(cli, root / "spock", cases, args.out, meta)
    totals = summarize(rows)
    for field in ("batch", "family"):
        totals[field] = {k: summarize([r for r in rows if r[field] == k])
                         for k in sorted({r[field] for r in rows})}
    (args.out / "summary.json").write_text(json.dumps(totals, indent=2) + "\n")
    print(json.dumps(totals))
    return 1 if totals["infrastructure"] else 0


if __name__ == "__main__":
    raise SystemExit(main())
