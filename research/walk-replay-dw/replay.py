"""Experimental strict driver replay of the frozen D60 and W60 walks."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
from collections.abc import Callable
from dataclasses import dataclass

DISPATCH = "caee4746325ec02c1baae1fee7a58490ba52fcee"
FROZEN_SHA256 = "8e044dfc23f7b4b022aa85d18f77d7d4ea3f14dd5e8a23e78e9493d815446487"
MODELS = (("paxos", "three_ballots", 24), ("two_phase", "three_rms", 17), ("kvs", "small", 39))
# Expanded from the pinned testbed's generated INPUTS. See the probe-pins recipe.
PROBE_DOMAIN_SHA256 = {
    "three_ballots": "fe01c31a3f6e28b52548e7e858e52e0ceeb49fb6f1b7b82fab81591f863a84ae",
    "three_rms": "8aebe9a2905e6c620af7e29fb403a614af0d548de2764587ab5dac2cd2bf1c34",
    "small": "7d9a0249882abe91c68b0d3fc55d3d065492ff8e17adf992ec7f4bb4daba8462",
}
SEEDS = (100000000, 200000000)
POLICIES = ("D60", "W60")
LINE_FIELDS = ("action", "args", "state")
Command = list[str | Path]
Run = Callable[[Command, bytes], subprocess.CompletedProcess[bytes]]


def encode(value: object) -> bytes:
    return json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False).encode()


def sha256(raw: bytes) -> str:
    return hashlib.sha256(raw).hexdigest()


def jsonl(rows: list[dict]) -> bytes:
    return b"".join(encode(row) + b"\n" for row in rows)


class Rejected(ValueError):
    def __init__(self, kind: str, **detail: object):
        self.report = {"error": kind, **detail}


def require(ok: bool, kind: str, **detail: object) -> None:
    if not ok:
        raise Rejected(kind, **detail)


def same(actual: object, expected: object) -> bool:
    # JSON booleans, integers and floating-point numbers must stay distinct.
    return encode(actual) == encode(expected)


def frozen() -> tuple[dict, list[tuple[dict, list[dict]]]]:
    raw = subprocess.check_output(
        ["git", "--no-replace-objects", "show", f"{DISPATCH}:research/walk-dispatch/walks.jsonl"],
        cwd=Path(__file__).resolve().parent,
    )
    require(sha256(raw) == FROZEN_SHA256, "frozen-digest")
    pins, *rows = map(json.loads, raw.splitlines())
    require(len(rows) == 15, "walk-inventory", rows=len(rows))
    groups = []
    for offset, (target, model, _) in enumerate(MODELS):
        header, *walks = rows[offset * 5 : offset * 5 + 5]
        require((header["target"], header["model"]) == (target, model), "model-inventory")
        expected = [[model, seed, policy] for seed in SEEDS for policy in POLICIES]
        require(same([[w["model"], w["seed"], w["policy"]] for w in walks], expected),
                "walk-inventory", model=model)
        for walk in walks:
            inputs = walk["inputs"]
            require(
                0 < len(inputs) <= pins["steps"]
                and same(walk["taken"], len(inputs))
                and walk["ambiguous"] == []
                and sha256(encode(inputs)) == walk["inputs_sha256"],
                "invalid-frozen-walk", model=model, seed=walk["seed"], policy=walk["policy"],
            )
        groups.append((header, walks))
    return pins, groups


def trace_lines(frames: list[dict], walk: dict) -> list[dict]:
    trace = [{key: frame[key] for key in LINE_FIELDS} for frame in frames]
    require(len(trace) == walk["taken"] + 1, "trace-length", frames=len(trace))
    require(trace[0]["action"] is None and trace[0]["args"] == [], "reset-input")
    inputs = [[line["action"], line["args"]] for line in trace[1:]]
    require(same(inputs, walk["inputs"]), "ordered-inputs")
    return trace


def verify_trace(report: dict, trace: list[dict], model: str) -> None:
    behavior = report["behavior"]
    require(
        report["model"] == model and report["outcome"]["kind"] == "matches"
        and same(report["matched"], len(trace)) and len(behavior) == len(trace),
        "trace-report", matched=report["matched"], verdict=report["outcome"]["kind"],
    )
    for number, (step, actual) in enumerate(zip(trace, behavior, strict=True), 1):
        require(
            same(actual, {"line": number, **step}),
            "reset-observation" if number == 1 else "transition-observation",
            line=number,
        )


@dataclass
class Question:
    request: dict
    outcome: dict
    failure: str
    branch: dict | None = None


def verify_probes(
    command: Command, run: Run, trace: list[dict], frames: list[dict], domain: list[dict],
    width: int, model: str,
) -> dict:
    questions = [
        Question({"protocol": True}, {"kind": "protocol", "version": 1}, "session-protocol"),
        Question({"roles": True}, {"kind": "roles"}, "session-roles"),
    ]
    counts = {"took": 0, "refused": 0}
    for number, (step, frame) in enumerate(zip(trace, frames, strict=True), 1):
        questions.append(Question({"push": step}, {"kind": "took", "line": number}, "session-push"))
        probes = frame["probes"]
        require(len(probes) == width, "probe-count", line=number, probes=len(probes))
        for args, probe in zip(domain, probes, strict=True):
            status = probe["result"]
            require(status in counts, "probe-result", line=number, status=status)
            counts[status] += 1
            if status == "refused":
                require(same(probe["state"], step["state"]), "refusal-observation", line=number)
                questions.append(Question(
                    {"enabled": args},
                    {"kind": "enabled", "line": number + 1, "holds": "none", "enabled": 0},
                    "refused-enabled",
                ))
                continue
            # A successful peek can match partial observations. Compare the complete state
            # returned for a temporary branch before rewinding to the original observation.
            branch = {**args, "state": probe["state"]}
            questions.extend((
                Question({"mark": True}, {"kind": "mark", "line": number}, "session-mark"),
                Question({"push": branch}, {"kind": "took", "line": number + 1}, "taken-probe"),
                Question({"finish": True}, {"kind": "matches"}, "probe-report",
                         {"line": number + 1, **branch}),
                Question({"rewind": True}, {"kind": "rewind", "line": number}, "session-rewind"),
            ))

    session = run(command + ["--session"], jsonl([q.request for q in questions]))
    require(session.returncode == 0, "session-exit", code=session.returncode)
    answers = session.stdout.splitlines()
    require(len(answers) == len(questions), "session-answers", answers=len(answers))
    for question, raw in zip(questions, answers, strict=True):
        answer = json.loads(raw)
        outcome = answer["outcome"]
        actual = {key: outcome.get(key) for key in question.outcome}
        require(same(actual, question.outcome), question.failure,
                expected=question.outcome, actual=actual)
        if question.failure == "session-roles":
            roles = outcome["roles"]
            require(bool(roles) and all(role["seen"] == "logged" for role in roles.values()),
                    "hidden-actions")
        if question.failure == "refused-enabled":
            require(type(outcome["candidates"]) is int and outcome["candidates"] > 0,
                    "empty-refusal")
        if question.branch is not None:
            line = question.branch["line"]
            require(answer["model"] == model and same(answer["matched"], line)
                    and len(answer["behavior"]) == line, "probe-report-count", line=line)
            require(same(answer["behavior"][-1], question.branch), "probe-observation", line=line)
    return counts


def check_walk(walk: dict, command: Command, run: Run, adapter: Path, target: str, width: int) -> dict:
    model = walk["model"]
    capture = run([adapter, "--experimental", target, model], encode(walk["inputs"]))
    require(capture.returncode == 0, "adapter-exit", code=capture.returncode)
    captured = json.loads(capture.stdout)
    domain = captured.get("domain")
    require(
        isinstance(domain, list) and len(domain) == width
        and sha256(encode(domain)) == PROBE_DOMAIN_SHA256[model],
        "probe-domain", probes=len(domain) if isinstance(domain, list) else None,
    )
    frames = captured["frames"]
    trace = trace_lines(frames, walk)
    strict = command + ["--json", "--strict", "-"]
    clean = run(strict, jsonl(trace))
    report = json.loads(clean.stdout)
    require(clean.returncode == 0, "trace-exit", code=clean.returncode, outcome=report["outcome"])
    verify_trace(report, trace, model)
    counts = verify_probes(command, run, trace, frames, domain, width, model)

    altered = trace.copy()
    altered[1] = {**trace[1], "state": trace[0]["state"]}
    require(not same(altered[1], trace[1]), "unchanged-corruption")
    corrupted = run(strict, jsonl(altered))
    failure = json.loads(corrupted.stdout)
    outcome = failure["outcome"]
    misses = [m["why"] for m in outcome.get("misses", [])]
    require(
        corrupted.returncode == 14 and failure["model"] == model
        and outcome["kind"] == "diverges" and same(outcome["line"], 2)
        and same(failure["matched"], 1)
        and any(why["kind"] == "differs" and why["differences"] for why in misses),
        "corruption-verdict", code=corrupted.returncode, verdict=outcome["kind"],
        matched=failure["matched"],
    )
    return {
        "target": target, "model": model, "seed": walk["seed"], "policy": walk["policy"],
        "taken": walk["taken"], "inputs_sha256": walk["inputs_sha256"],
        "matched_including_reset": report["matched"], "reset_sha256": sha256(encode(trace[0]["state"])),
        "trace_sha256": sha256(encode(trace)),
        "probes": {"domain": width, **counts, "sha256": sha256(encode([
            domain, [frame["probes"] for frame in frames],
        ]))},
        "corruption": {"exit": corrupted.returncode, "kind": outcome["kind"],
                       "line": outcome["line"], "matched": failure["matched"]},
    }


def replay(scratch: Path, spock: Path, adapter_sha: str) -> list[dict]:
    pins, groups = frozen()
    adapter = scratch / "target/release/walk-replay-dw"
    tree = scratch / "tree"
    env = {key: val for key, val in os.environ.items()
           if not key.startswith(("SPOCK_", "HARNESS_"))}
    env["SPOCK_BIN"] = str(spock)

    def run(command: Command, data: bytes) -> subprocess.CompletedProcess[bytes]:
        return subprocess.run(command, cwd=tree, env=env, input=data, stdout=subprocess.PIPE,
                              timeout=120)

    def verify_pins() -> None:
        for binary, expected in ((spock, pins["binary_sha256"]), (adapter, adapter_sha)):
            require(sha256(binary.read_bytes()) == expected, "binary-digest", path=str(binary))
        for header, _ in groups:
            for path, expected in header["files"].items():
                require(sha256((tree / path).read_bytes()) == expected, "spec-digest", path=path)

    verify_pins()
    result = []
    for (header, walks), (target, model, width) in zip(groups, MODELS, strict=True):
        command = [spock, "trace", f"specs/{target}/{target}.spock",
                   "--model", model, "--require-all-fields"]
        for walk in walks:
            try:
                result.append(check_walk(walk, command, run, adapter, target, width))
            except Rejected as err:
                err.report.update(model=model, seed=walk["seed"], policy=walk["policy"])
                raise
    require(len(result) == 12, "result-inventory", rows=len(result))
    verify_pins()
    return result


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--experimental", required=True, action="store_true",
                        help="enable experimental driver replay")
    parser.add_argument("scratch", type=Path)
    parser.add_argument("spock", type=Path)
    parser.add_argument("adapter_sha")
    args = parser.parse_args()
    try:
        rows = replay(args.scratch.resolve(), args.spock.resolve(), args.adapter_sha)
    except Rejected as err:
        print(encode(err.report).decode(), file=sys.stderr)
        return 1
    sys.stdout.buffer.write(jsonl(rows))
    return 0


if __name__ == "__main__":
    sys.exit(main())
