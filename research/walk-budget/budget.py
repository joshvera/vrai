"""Experimental #200 generation budget for the reviewed clean walks."""

import argparse
import json
import os
import subprocess
import sys
import tempfile
from collections.abc import Callable
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "walk-dispatch"))
sys.path.insert(0, str(ROOT / "walk-s60"))
import dispatch  # noqa: E402
import s60  # noqa: E402
from s60 import digest, encode  # noqa: E402

SWARM_SHA = "e67efb626340c0941fb328ddbbec21de3f62fbcd0c780bcb46e59584885f96c7"
POLICIES = ("D60", "W60", "S60")


def cell(start: int, generate: Callable[[int, int], dict]) -> list[dict]:
    walks = []
    remaining = 600
    empty = 0
    for seed in range(start, start + 999):
        row = generate(seed, remaining)
        taken = len(row["inputs"])
        if (
            row["seed"] != seed
            or row["taken"] != taken
            or not 0 < row["steps"] <= remaining
            or taken > row["steps"]
        ):
            raise ValueError(f"invalid accounting at {seed}")
        walks.append(row)
        empty += taken == 0
        remaining -= taken
        if not remaining:
            return walks
    raise ValueError(f"seed exhaustion: {empty} empty, {remaining} left")


def repeat(first: list[dict], second: list[dict]) -> None:
    if not first or not second:
        raise ValueError("empty comparison")
    if encode(first) != encode(second):
        raise ValueError("unstable inputs or walk metadata")


def evidence(path: Path, expected: str) -> list[dict]:
    raw = path.read_bytes()
    if digest(raw) != expected:
        raise ValueError(f"capture digest mismatch: {path}")
    return list(map(json.loads, raw.splitlines()))


def capture(scratch: Path, repo: Path, work: Path) -> list[dict]:
    pins, *dw = evidence(s60.DISPATCH, s60.DISPATCH_SHA)
    swarm, *sw = evidence(ROOT / "walk-s60/walks.jsonl", SWARM_SHA)
    binary = s60.verify_release(scratch, pins)
    env = os.environ.copy()
    for key in ("SPOCK_VM", "SPOCK_WALK_ARGS"):
        env.pop(key, None)

    def blob(path: str) -> bytes:
        return subprocess.check_output(
            [
                "git",
                "--no-replace-objects",
                "-C",
                repo,
                "show",
                f"{pins['testbed']}:{path}",
            ]
        )

    if digest(blob(s60.SAMPLER)) != swarm["sampler_sha256"]:
        raise ValueError("sampler digest mismatch")
    results = []
    for target, model in dispatch.MODELS.items():
        header = next(r for r in dw if r.get("target") == target)
        actions = next(r["actions"] for r in sw if r.get("target") == target)
        spec = f"specs/{target}/{target}.spock"
        for path, expected in header["files"].items():
            data = blob(path)
            if digest(data) != expected:
                raise ValueError(f"spec digest mismatch: {path}")
            (work / path).parent.mkdir(parents=True, exist_ok=True)
            (work / path).write_bytes(data)

        def run(*args: str) -> dict:
            cmd = [binary, "walk", spec, "--model", model, "--json", *args]
            return json.loads(
                subprocess.check_output(
                    cmd,
                    cwd=work,
                    env=env,
                    timeout=300 if "--show-weights" in args else 30,
                )
            )

        for start in s60.SEEDS:
            selected = run("--show-weights")
            dispatch.validate_selection(selected)
            if encode(selected) != encode(header["W60"]):
                raise ValueError("W60 calibration changed")
            for policy in POLICIES:

                def generate(seed: int, remaining: int) -> dict:
                    draw = 60
                    weights = selected["weights"] if policy == "W60" else {}
                    if policy == "S60":
                        _, values, draw = s60.reference(len(actions), seed)
                        weights = dict(zip(actions, values, strict=True))
                    flags = [
                        arg
                        for a, w in weights.items()
                        for arg in ("--weight", f"{a}={w}")
                    ]
                    steps = min(remaining, draw)
                    report = run(
                        "--seed",
                        str(seed),
                        "--steps",
                        str(steps),
                        *(flags or dispatch.flags("D60")),
                    )
                    if (
                        (
                            report["version"],
                            report["spec"],
                            report["model"],
                            report["seed"],
                        )
                        != (1, spec, model, seed)
                        or report["ambiguous"] != []
                        or "fallback" in report
                    ):
                        raise ValueError(f"invalid walk: {target} {policy} {seed}")
                    if weights:
                        record = s60.record(report, weights, steps)
                    elif steps == 60:
                        record = dispatch.record(report, model, seed, pins["D60"])
                    else:
                        if report["weights"] != pins["D60"]:
                            raise ValueError("unexpected uniform dispatch")
                        record = uniform_tail(report, steps)
                    if any(
                        a not in actions or not isinstance(args, list)
                        for a, args in record["inputs"]
                    ):
                        raise ValueError("invalid input")
                    if seed == start:
                        frozen = next(
                            r
                            for r in (sw if policy == "S60" else dw)
                            if r.get("seed") == start
                            and r["model"] == model
                            and r.get("policy", "S60") == policy
                        )
                        if encode(record["inputs"]) != encode(frozen["inputs"]):
                            raise ValueError("first walk differs from reviewed inputs")
                        if policy == "S60":
                            if weights != frozen["weights"] or draw != frozen["steps"]:
                                raise ValueError("S60 draw mismatch")
                            audit_zeros(report["trace"], frozen)
                    return dict(
                        seed=seed,
                        draw=draw,
                        steps=steps,
                        weights=weights,
                        taken=record["taken"],
                        stopped=record["stopped"],
                        inputs=record["inputs"],
                    )

                print(target, start, policy, file=sys.stderr, flush=True)
                rows = cell(start, generate)
                repeat(rows, cell(start, generate))
                results.append(
                    dict(
                        target=target,
                        model=model,
                        policy=policy,
                        start=start,
                        walks=rows,
                    )
                )
    if len(results) != 18:
        raise ValueError("incomplete panel")
    s60.verify_release(scratch, pins)
    return results


def uniform_tail(report: dict, steps: int) -> dict:
    initial, *trace = report["trace"]
    taken = len(trace)
    if (
        initial["action"] is not None
        or report["steps"] != steps
        or report["taken"] != taken
        or report["stopped"] != ("limit" if taken == steps else "no_moves")
    ):
        raise ValueError("invalid uniform tail")
    return dict(
        taken=taken,
        stopped=report["stopped"],
        inputs=[[s["action"], s["args"]] for s in trace],
    )


def audit_zeros(trace: list[dict], frozen: dict) -> None:
    """Positive-weight guards for just the six reviewed S60 vectors."""
    zero = []
    for i, (action, _) in enumerate(frozen["inputs"], 1):
        state = trace[i - 1]["state"]
        if frozen["weights"][action]:
            if not can_move(action, state):
                raise ValueError(f"positive pick failed guard: {action} at {i}")
            continue
        zero.append(i)
        for name, weight in frozen["weights"].items():
            if weight and can_move(name, state):
                raise ValueError(
                    f"zero picked with {name} available at {frozen['seed']}:{i}"
                )
    if zero != frozen["zero_steps"]:
        raise ValueError("zero pick positions changed")


def can_move(name: str, state: dict) -> bool:
    match name:
        case "State::phase1b":
            return any(
                b > high for b in state["phase1a"] for _, high in state["max_bal"]
            )
        case "State::phase2b":
            return any(
                m["bal"] >= high and dict(m, acc=a) not in state["phase2b"]
                for m in state["phase2a"]
                for a, high in state["max_bal"]
            )
        case "State::tm_commit":
            return state["tm_state"] == "Init" and len(state["tm_prepared"]) == 3
        case "State::rm_prepare":
            return any(s == "Working" for _, s in state["rm_state"])
        case "State::rm_rcv_abort":
            return "Abort" in state["msgs"] and any(
                s != "Aborted" for _, s in state["rm_state"]
            )
        case "State::add" | "State::remove":
            return any(
                (v == "None") == (name == "State::add")
                for t, store in state["snapshot_store"]
                if t in state["tx"]
                for _, v in store
            )
        case _:
            raise ValueError(f"unreviewed positive guard: {name}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument(
        "--experimental",
        required=True,
        action="store_true",
        help="enable experimental budget generation",
    )
    parser.add_argument("scratch", type=Path)
    parser.add_argument("repo", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        output = capture(args.scratch.resolve(), args.repo.resolve(), Path(directory))
    for result in output:
        print(encode(result))
