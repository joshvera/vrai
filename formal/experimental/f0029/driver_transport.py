"""Exercise the real CLI, exporter and supervisor with a guard double.

Run only in a disposable test installation. These are process contract
tests. No result here is evidence for any Spock model.
"""

import json
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
from unittest.mock import patch


def guard(args: list, *, cwd: Path, capture_output: bool) -> subprocess.CompletedProcess:
    if not capture_output:
        raise ValueError("guard output must be captured")
    mode = Path("case").read_text()
    leaf = Path(args[-1]).stem
    raw = json.loads((cwd / "surface.json").read_text())
    model = (cwd / "selection").read_text()
    proposal = cwd / "proposal.json"
    claim = cwd / "claim.json"
    scope = dict(entry=raw["entry"], selection=model, deadlock=False, generated=0,
                 invariants=[["State", "no_lost_update"]], assumptions=[])
    states = ["transport fixture"] * (2 if mode in ("replay", "pair") else 1)
    cause = dict(invariant=dict(owner="State", member="no_lost_update", occurrence=0, slot=0))
    outcome = 0
    message = b""
    if leaf in ("FiniteGenerate", "FilteredGenerate"):
        # Opaque stand-in for a tree. Only the test double treats this as evidence.
        proposal.write_text(json.dumps({"outcome": "candidate"}))
        evidence = (dict(failure=dict(reason=cause, trace=states)) if mode == "replay" else
                    dict(closure=dict(states=states)))
        artifact = dict(surface=raw, selection=model, evidence=evidence)
        (cwd / "candidate.json").write_text(json.dumps(artifact))
    elif leaf in ("FiniteVerify", "FilteredVerify"):
        if leaf == "FilteredVerify":
            filters = [["State", "admits"]]
            if mode == "filter-name":
                filters = [["State", "terminated"]]
            if mode == "filter-count":
                filters *= 2
            if mode != "filter-missing":
                scope["constraints"] = filters
        if json.loads((cwd / "candidate.json").read_text())["surface"] != raw:
            raise ValueError("transport changed the candidate graph")
        if mode == "drift":
            Path("DriverProbe.lean").write_text("changed during verification")
        if mode == "source":
            Path("../sample.spock").write_text(Path("../sample.spock").read_text() + "\n")
        if mode == "wrong":
            scope["invariants"] = [["State", "wrong"]]
        if mode == "exit":
            outcome = 1
        if mode != "missing":
            summary = (dict(candidate="failure", traceStates=len(states), failure=cause)
                       if mode == "replay" else dict(candidate="closure", entries=len(states)))
            claim.write_text(json.dumps(dict(scope, scope="finite safety", **summary)))
    elif leaf == "DriverProbe":
        proposal.write_text(json.dumps({"outcome": "candidate"}))
    elif leaf == "InductionSafety" and mode == "open":
        outcome = 1
        message = b"InductionSafety.lean:12:1: error: unsolved goals\nx : Int\nh : x = 3\n"
    elif leaf == "DriverResult":
        claim.write_text(json.dumps(dict(scope, inductive=[])))
    status = dict(exit=outcome, stop_reason="wall time" if mode == "timeout" else None,
                  mode="direct", peak_bytes=1234, wall=1.5)
    return subprocess.CompletedProcess(args, outcome, message, json.dumps(status).encode())


def supervisor() -> None:
    if sys.argv[1] == "propose" and Path("case").read_text() == "short":
        # Closing before a large witness is written must defeat a well-formed reply.
        sys.stdin.close()
        print(json.dumps(dict(conclusion=dict(status="unsupported", reason="early", affected=[]),
                              artifact=None)))
        return
    with patch.object(subprocess, "run", guard):
        runpy.run_path("worker.py", run_name="__main__")


def corrupt_reports(result: dict, pending: dict, rejected: dict) -> None:
    """Corrupt only the process boundary after observing real CLI replies."""
    from driver_cases import check

    invalid = {
        "certified with incomplete exit": dict(result, exit=15),
        "incomplete with receipt": dict(pending, evidence=dict(
            pending["evidence"], receipt=result["evidence"]["receipt"])),
        "missing receipt": dict(result, evidence=dict(result["evidence"], receipt=None)),
        "violation with safe conclusion": dict(result, exit=1, verdict="certified_violation"),
        "evidence on tool error": dict(rejected, evidence=result["evidence"]),
    }
    accepted = []
    for fault, report in invalid.items():
        proc = subprocess.CompletedProcess([], report["exit"], json.dumps(report).encode(), b"")
        with patch.object(subprocess, "run", return_value=proc):
            try:
                check(Path("unused"), Path("sample.spock"), "one_proc", proc.returncode,
                      strategy=report["requested_strategy"])
            except ValueError:
                continue
        accepted.append(fault)
    if accepted:
        raise RuntimeError(f"accepted corrupt reports: {accepted}")


def cases(installed: Path, root: Path) -> None:
    from driver_cases import SPECS, check, contains, expect, filtered_fixture

    cli = root / "spock"
    shutil.copyfile(installed / "spock", cli)
    cli.chmod(0o700)
    bundle = root / "proof-only"
    bundle.mkdir()
    for name in ("python", "surface_ast_dump", "runner"):
        (bundle / name).symlink_to(installed / "proof-only" / name)
    for template in (installed / "proof-only").glob("*.lean"):
        shutil.copy(template, bundle)
    shutil.copy(installed / "proof-only" / "driver.py", bundle / "worker.py")
    shutil.copy(__file__, bundle / "driver.py")
    source = root / "sample.spock"
    shutil.copy(SPECS / "lost_update.spock", source)
    mode = bundle / "case"

    mode.write_text("normal")
    result = check(cli, source, "one_proc", 0)
    expect(result["evidence"]["method"], "finite_closure")
    expect(result["verification"][0]["phase"], "FiniteVerify")
    filtered = filtered_fixture(root, "self.x == 0")
    constrained = check(cli, filtered, "one_proc", 0)
    expect(constrained["verification"][0]["phase"], "FilteredVerify")
    for change in ("filter-name", "filter-count", "filter-missing"):
        mode.write_text(change)
        check(cli, filtered, "one_proc", 150)
    mode.write_text("normal")
    fixed = check(cli, source, "one_proc", 0, strategy="inductive")
    expect(fixed["evidence"]["method"], "induction")
    mode.write_text("open")
    pending = check(cli, source, "one_proc", 15, strategy="inductive")
    expect(pending["evidence"]["conclusion"]["obligation"], "InductionSafety: x : Int h : x = 3")
    mode.write_text("short")
    witness = root / "large.json"
    witness.write_text(json.dumps("a" * (2 * 1024 * 1024)))
    short = check(cli, source, "one_proc", 150, "--witness", str(witness))
    corrupt_reports(result, pending, short)
    contains(short["error"].lower(), "pipe")
    for failure in ["timeout", "missing", "wrong", "exit", "source", "drift"]:
        mode.write_text(failure)
        rejected = check(cli, source, "one_proc", 150)
        if failure in ("source", "drift"):
            contains(rejected["error"], "changed during certification")


if __name__ == "__main__":
    if Path(__file__).name == "driver.py":
        supervisor()
    else:
        with TemporaryDirectory(dir="/private/tmp") as folder:
            cases(Path(sys.argv[1]).resolve(), Path(folder))
