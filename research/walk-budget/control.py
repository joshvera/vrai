"""Experimental capture control for second-pass input drift."""

import argparse
import hashlib
import shutil
import subprocess
import tempfile
from pathlib import Path

# Append only to a private copy of dispatch. Seed + 1 avoids the frozen
# first-walk check. The second matching report is in pass two of Paxos D60.
FAULT = """
import sys
original_record = record
seen = 0

def record(report, model, seed, expected):
    global seen
    row = original_record(report, model, seed, expected)
    if model == "three_ballots" and seed == 100000001:
        seen += 1
        if seen == 2:
            row["inputs"][0][1].append("control")
            print("changed Paxos D60 100000001 input 1", file=sys.stderr)
    return row
"""


def control(runner: Path, scratch: Path, repo: Path, work: Path) -> None:
    candidate = work / "walk-budget"
    candidate.mkdir()
    for name in ("justfile", "budget.py"):
        shutil.copyfile(runner / name, candidate / name)
    (work / "walk-s60").symlink_to(runner.parent / "walk-s60")
    dispatch = work / "walk-dispatch"
    dispatch.mkdir()
    source = runner.parent / "walk-dispatch/dispatch.py"
    (dispatch / "dispatch.py").write_text(source.read_text() + FAULT)

    result = subprocess.run(
        ["just", "capture", scratch, "--experimental", repo],
        cwd=candidate,
        capture_output=True,
    )
    errors = result.stderr.decode()
    changes = errors.splitlines().count("changed Paxos D60 100000001 input 1")
    reason = "ValueError: unstable inputs or walk metadata"
    print(
        f"changes={changes} capture={result.returncode} stdout={len(result.stdout)} bytes"
    )
    if result.stdout:
        print(
            f"rows={len(result.stdout.splitlines())} sha256={hashlib.sha256(result.stdout).hexdigest()}"
        )
    if (
        changes != 1
        or result.returncode != 1
        or result.stdout
        or reason not in errors.splitlines()
    ):
        raise SystemExit(f"expected rejection of a single second-pass change\n{errors}")
    print(reason)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument(
        "--experimental",
        required=True,
        action="store_true",
        help="enable experimental capture control",
    )
    parser.add_argument("scratch", type=Path)
    parser.add_argument("runner", type=Path)
    parser.add_argument("repo", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        control(
            args.runner.resolve(),
            args.scratch.resolve(),
            args.repo.resolve(),
            Path(directory),
        )
