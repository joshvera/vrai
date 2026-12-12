"""Experimental strict replay of the six frozen S60 walks."""

import argparse
import hashlib
import json
import os
import subprocess
from dataclasses import dataclass
from pathlib import Path

BASE = "a63bc5fc523e67136132cf4186d6dea31bd1db3e"
SOURCE = "d9c13aa58cb27b7a1b2c890fc83a3a06b3eac7f1"
FROZEN = "e67efb626340c0941fb328ddbbec21de3f62fbcd0c780bcb46e59584885f96c7"


def encode(value: object) -> bytes:
    return json.dumps(value, sort_keys=True, separators=(",", ":")).encode()


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def check(ok: bool, message: str) -> None:
    if not ok:
        raise ValueError(message)


def rows(revision: str, directory: str, expected: str) -> list[dict]:
    raw = subprocess.check_output(
        [
            "git",
            "--no-replace-objects",
            "show",
            f"{revision}:research/{directory}/walks.jsonl",
        ],
        cwd=Path(__file__).parent,
    )
    check(digest(raw) == expected, f"wrong {directory} digest")
    return list(map(json.loads, raw.splitlines()))


@dataclass
class Evidence:
    walk: dict
    trace: list[dict]
    report: dict
    altered_code: int
    altered: dict


def validate(cases: list[Evidence]) -> None:
    expected = [
        (model, seed)
        for model in ("three_ballots", "three_rms", "small")
        for seed in (100000000, 200000000)
    ]
    check(
        [(c.walk["model"], c.walk["seed"]) for c in cases] == expected,
        "wrong inventory",
    )
    for case in cases:
        walk, trace, report = case.walk, case.trace, case.report
        label = f"{walk['model']} {walk['seed']}"
        check(report["model"] == walk["model"], f"{label}: wrong model")
        check(
            len(trace) == walk["taken"] + 1 and walk["taken"] > 0,
            f"{label}: trace length",
        )
        inputs = encode([[step["action"], step["args"]] for step in trace[1:]])
        check(
            inputs == encode(walk["inputs"])
            and digest(inputs) == walk["inputs_sha256"],
            f"{label}: different inputs",
        )
        behavior = report["behavior"]
        check(
            report["outcome"]["kind"] == "matches"
            and report["matched"] == len(trace)
            and len(behavior) == len(trace),
            f"{label}: incomplete replay",
        )
        check(
            trace[0]["action"] is None
            and trace[0]["args"] == []
            and encode(trace[0]["state"]) == encode(behavior[0]["state"]),
            f"{label}: failed reset",
        )
        for index, (actual, matched) in enumerate(zip(trace, behavior), 1):
            check(
                matched["line"] == index
                and encode(actual)
                == encode({key: matched[key] for key in ("action", "args", "state")}),
                f"{label}: observation mismatch at line {index}",
            )
        failure = case.altered["outcome"]
        check(
            case.altered_code == 14
            and failure["kind"] == "diverges"
            and failure["line"] == 2
            and case.altered["matched"] == 1
            and any(m["why"]["kind"] == "differs" for m in failure["misses"]),
            f"{label}: invalid observation control",
        )


def verify(driver: Path, driver_sha: str, spock: Path, tree: Path, pins: dict) -> None:
    dispatch = rows(BASE, "walk-dispatch", pins["dispatch_sha256"])
    for path, sha in [(driver, driver_sha), (spock, pins["binary_sha256"])]:
        check(digest(path.read_bytes()) == sha, f"wrong binary: {path}")
    for header in dispatch:
        for path, sha in header.get("files", {}).items():
            check(digest((tree / path).read_bytes()) == sha, f"wrong spec: {path}")


def collect(scratch: Path, spock: Path, driver_sha: str) -> list[Evidence]:
    pins, *streams = rows(SOURCE, "walk-s60", FROZEN)
    driver = scratch / "target/release/clean-replay"
    tree = scratch / "tree"
    env = {k: v for k, v in os.environ.items() if not k.startswith("SPOCK_")}
    env["SPOCK_BIN"] = str(spock)

    verify(driver, driver_sha, spock, tree, pins)
    cases = []
    for walk in streams:
        if "target" in walk:
            target = walk["target"]
            continue
        model = walk["model"]
        spec = f"specs/{target}/{target}.spock"
        raw = subprocess.check_output(
            [driver, "--experimental", target, model],
            cwd=tree,
            env=env,
            input=encode(walk["inputs"]),
            timeout=300,
        )
        trace = list(map(json.loads, raw.splitlines()))
        cmd = [
            spock,
            "trace",
            spec,
            "-",
            "--model",
            model,
            "--json",
            "--strict",
            "--require-all-fields",
        ]
        report = json.loads(
            subprocess.check_output(cmd, cwd=tree, env=env, input=raw, timeout=60)
        )
        changed = trace.copy()
        changed[1] = dict(trace[1], state=trace[0]["state"])
        control = subprocess.run(
            cmd,
            cwd=tree,
            env=env,
            input=b"".join(encode(line) + b"\n" for line in changed),
            stdout=subprocess.PIPE,
            timeout=60,
        )
        cases.append(
            Evidence(
                walk, trace, report, control.returncode, json.loads(control.stdout)
            )
        )
    verify(driver, driver_sha, spock, tree, pins)
    return cases


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument(
        "--experimental",
        required=True,
        action="store_true",
        help="enable experimental replay",
    )
    parser.add_argument("scratch", type=Path)
    parser.add_argument("spock", type=Path)
    parser.add_argument("driver_sha")
    args = parser.parse_args()
    cases = collect(args.scratch.resolve(), args.spock.resolve(), args.driver_sha)
    validate(cases)
    for c in cases:
        print(
            encode(
                dict(
                    model=c.walk["model"],
                    seed=c.walk["seed"],
                    reset="ok",
                    inputs_sha256=c.walk["inputs_sha256"],
                    taken=c.walk["taken"],
                    matched_including_reset=c.report["matched"],
                    trace_sha256=digest(encode(c.trace)),
                    altered_exit=c.altered_code,
                    diverged_line=c.altered["outcome"]["line"],
                )
            ).decode()
        )


if __name__ == "__main__":
    main()
