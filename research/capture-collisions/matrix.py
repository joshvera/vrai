"""Experimental F0024 M1 capture boundary against the unmodified #208 adapter."""

import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

CASES = ("refusal/L", "refusal/R", "rewind/L", "rewind/R",
         "tail/L", "tail/R", "control/L", "control/R")


def ordinary(fixtures: Path, binary: Path) -> list[dict]:
    # The original adapter asserts requests, outcomes, phases and pair relations.
    with TemporaryDirectory() as directory:
        shutil.copy(fixtures / "disabled.spock", directory)
        result = subprocess.run(
            [sys.executable, fixtures / "collisions.py", "--experimental", "--capture", binary],
            cwd=directory, text=True, stdout=subprocess.PIPE, check=True, timeout=240,
        )
        if set(os.listdir(directory)) != {"disabled.spock"}:
            raise AssertionError("ordinary drive left an artifact")
        return [json.loads(line) for line in result.stdout.splitlines()]


def normalized(output: str) -> list[dict]:
    messages = [json.loads(line) for line in output.splitlines()]
    done = messages[-1]["done"]
    done["message"] = re.sub(r"(?<=generated in )\d+\.\d{2} s(?=\))", "<time>", done["message"])
    return messages


def capture(fixtures: Path, case: str, record: dict, *, omit_empty: bool = False) -> None:
    answers = record["stdin"]
    if omit_empty:
        start, reply = map(json.loads, answers.splitlines())
        if reply.pop("saw") != [] or reply["applied"] != "took":
            raise AssertionError("expected the hook-free rewind reply")
        answers = json.dumps(start) + "\n" + json.dumps(reply) + "\n"

    with TemporaryDirectory() as directory:
        root = Path(directory)
        shutil.copy(fixtures / "disabled.spock", root)
        original = normalized(record["stdout"])
        if omit_empty:
            plain = subprocess.run(record["command"], cwd=root, input=answers,
                                   text=True, capture_output=True, timeout=30)
            if plain.returncode != 14 or normalized(plain.stdout) != original:
                raise AssertionError(f"{case}: omitting empty saw changed ordinary drive {plain}")
        run = subprocess.run(
            [*record["command"], "--capture", "sealed"], cwd=root, input=answers,
            text=True, capture_output=True, timeout=30,
        )
        messages = normalized(run.stdout)
        done = messages[-1]["done"]
        digest = re.findall(r"^capture (.+)$", run.stderr, re.MULTILINE)
        pending = root / ".sealed.pending"
        print(f"{case} ordinary={record['exit']} capture={run.returncode} "
              f"{done['failure']} pending={pending.exists()} sealed={(root / 'sealed').exists()} "
              f"{done['message'].splitlines()[0]}", flush=True)
        if (root / "sealed").exists():
            raise AssertionError(f"{case}: published before host receipt")
        if omit_empty:
            if (run.returncode != 14 or messages != original or not pending.is_file()
                    or len(digest) != 1 or not re.fullmatch("[0-9a-f]{64}", digest[0])):
                raise AssertionError(f"{case}: missing took-only capture {run}")
        else:
            # Both refusal orders stop on A. No later took may rescue them.
            if (run.returncode != 150 or done["failure"] != "runtime"
                    or messages[:-1] != original[:3] or pending.exists() or digest):
                raise AssertionError(f"{case}: unexpected capture result {run}")
            # Queued replies can also cause a trailing-output error on stderr.
            # Only done identifies the guard that rejected the first apply.
            expected = {
                "refusal/L": "capture requires sequential took replies",
                "refusal/R": "missing field `state`",
            }.get(case, "unknown field `saw`")
            reason = re.sub(r" at line \d+ column \d+$", "", done["message"])
            if reason.partition(", expected ")[0] != expected:
                raise AssertionError(f"{case}: expected {expected!r}, got {done['message']!r}")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--experimental", action="store_true", required=True)
    parser.add_argument("fixtures", type=Path)
    parser.add_argument("baseline", type=Path)
    parser.add_argument("m1", type=Path)
    args = parser.parse_args()
    for name in ("SPOCK_DRIVE_SEED", "SPOCK_DRIVE_DUMP"):
        os.environ.pop(name, None)
    fixtures = args.fixtures.resolve()
    baseline = ordinary(fixtures, args.baseline.resolve())
    current = ordinary(fixtures, args.m1.resolve())
    for case, before, after in zip(CASES, baseline, current, strict=True):
        if (before["command"][1:] != after["command"][1:]
                or before["stdin"] != after["stdin"] or before["exit"] != after["exit"]
                or normalized(before["stdout"]) != normalized(after["stdout"])):
            raise AssertionError(f"{case}: ordinary drive changed {before} -> {after}")
        capture(fixtures, case, after)
        if case == "rewind/L":
            capture(fixtures, "rewind/L (omit empty saw)", after, omit_empty=True)


if __name__ == "__main__":
    main()
