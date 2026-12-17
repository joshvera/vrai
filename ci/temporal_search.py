"""Experimental F0023 searches on intact models excluded from the default differential."""
import argparse
from collections import defaultdict
import json
from pathlib import Path
import subprocess

from props import decode, expectations, require
from temporal_inventory import SNAPSHOT, check_snapshot, export, inventory

ROOT = Path("spock")
LIMIT = 3_000_000
SECONDS = 120
OPTIONS = ["--json", "--ignore-expect", "--no-cache", "--workers", "2",
           "--max-memory", "5G", "--max-distinct", str(LIMIT)]


def requests() -> dict:
    # Derive the cohort only after checking the inventory against today's Rust.
    root = ROOT.resolve()
    ledger = expectations("ci/props_expected.txt", None)
    current = inventory(export(root, root / "target/release/examples"), ledger)
    check_snapshot(SNAPSHOT.read_text(), current)
    groups = defaultdict(list)
    for line in current.splitlines():
        if line.startswith("#"):
            continue
        instance, claim, _, policy, _, rust = line.split(" | ")
        if policy in ("slow", "blocked"):
            require(claim.startswith("temporal ") and rust == "unchecked:" + policy,
                    f"{instance}: unexpected disposition for {claim}")
            groups[instance, policy].append(claim.removeprefix("temporal "))
    require(groups, "empty temporal search")
    return groups


def capture(instance: str, policy: str, names: list[str]) -> dict:
    spec, model = instance.split()[:2]
    cmd = ["target/release/spock", "check", spec, "--model", model, *OPTIONS]
    record = dict(instance=instance, policy=policy, names=names, command=cmd, timeout=SECONDS)
    try:
        run = subprocess.run(cmd, cwd=ROOT, capture_output=True, timeout=SECONDS)
    except subprocess.TimeoutExpired:
        return dict(record, timed_out=True)
    return dict(record, exit=run.returncode, report=decode(run.stdout))


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--experimental", action="store_true", required=True)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    groups = requests()
    args.output.mkdir(parents=True, exist_ok=False)
    failures = []
    for index, ((instance, policy), names) in enumerate(groups.items(), 1):
        print(f"{index}/{len(groups)} {instance} {names}", flush=True)
        try:
            record = capture(instance, policy, names)
            (args.output / f"{index:02}.json").write_text(json.dumps(record) + "\n")
            report = record.get("report", {})
            print(report.get("outcome", "timeout"), report.get("distinct"), report.get("unchecked"),
                  flush=True)
        except (OSError, ValueError) as error:
            failures.append(f"{instance}: {error}")
    require(not failures, "\n".join(failures))


if __name__ == "__main__":
    main()
