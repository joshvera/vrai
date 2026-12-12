"""Experimental clean-model walk capture for #200."""

import argparse
import hashlib
import json
import os
import subprocess
from pathlib import Path
from typing import Any

MODELS = {"paxos": "three_ballots", "two_phase": "three_rms", "kvs": "small"}
SEEDS = (100000000, 200000000)
SCHEMES = ("uniform", "inverse", "iterated", "goal_path")
Report = dict[str, Any]


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def encode(value: object) -> str:
    return json.dumps(value, sort_keys=True, separators=(",", ":"))


def validate_selection(selection: Report) -> None:
    if "fallback" in selection:
        raise ValueError(f"W60 derivation failed: {selection['fallback']}")
    scores = selection.get("scores", {})
    if set(scores) != set(SCHEMES) or selection.get("goals", 0) <= 0:
        raise ValueError(f"missing W60 calibration: {selection}")
    winner = max(SCHEMES, key=lambda s: (scores[s]["min"], scores[s]["sum"]))
    weights = selection["weights"]
    if (
        selection["scheme"] != winner
        or (winner == "uniform") != (weights == {})
        or not all(type(w) is int and 1 <= w <= 12 for w in weights.values())
    ):
        raise ValueError(f"inconsistent W60 selection: {selection}")


def flags(policy: str) -> list[str]:
    if policy == "D60":
        return ["--uniform"]
    if policy == "W60":
        return []
    raise ValueError(f"unsupported policy: {policy}")


def record(report: Report, model: str, seed: int, expected: Report) -> Report:
    weights = report["weights"]
    if "fallback" in weights or weights != expected:
        raise ValueError(f"unexpected dispatch: {weights}, expected {expected}")
    if (report["version"], report["model"], report["seed"], report["steps"]) != (
        1,
        model,
        seed,
        60,
    ):
        raise ValueError("walk identity mismatch")
    initial, *steps = report["trace"]
    taken, stopped = report["taken"], report["stopped"]
    if initial["action"] is not None or len(steps) != taken or taken > 60:
        raise ValueError("invalid walk length or initial state")
    if stopped != ("limit" if taken == 60 else "no_moves"):
        raise ValueError(f"unexpected termination: {taken} {stopped}")
    inputs = [[s["action"], s["args"]] for s in steps]
    return dict(
        model=model,
        seed=seed,
        taken=taken,
        stopped=stopped,
        ambiguous=report["ambiguous"],
        inputs=inputs,
        inputs_sha256=hashlib.sha256(encode(inputs).encode()).hexdigest(),
    )


def capture(binary: Path, clean: Path, target: str, model: str) -> list[Report]:
    spec = f"specs/{target}/{target}.spock"
    env = os.environ.copy()
    for name in ("SPOCK_WALK_ARGS", "SPOCK_VM"):
        env.pop(name, None)

    def walk(*args: str) -> Report:
        cmd = [binary, "walk", spec, "--model", model, "--json", *args]
        result = subprocess.run(
            cmd, cwd=clean, env=env, check=True, timeout=60, stdout=subprocess.PIPE
        )
        return json.loads(result.stdout)

    files = {
        str(p.relative_to(clean)): sha(p) for p in (clean / spec).parent.glob("*.spock")
    }
    selected = walk("--show-weights")
    validate_selection(selected)
    rows = [dict(target=target, model=model, files=files, W60=selected)]
    for seed in SEEDS:
        args = ["--seed", str(seed), "--steps", "60"]
        results = {}
        for policy in ("D60", "W60"):
            expected = {"scheme": "uniform"} if policy == "D60" else selected
            runs = [
                record(walk(*args, *flags(policy)), model, seed, expected)
                for _ in range(2)
            ]
            if encode(runs[0]) != encode(runs[1]):
                raise ValueError(f"unstable {target} {seed} {policy}")
            results[policy] = runs[0]
            rows.append(dict(policy=policy, **runs[0]))

        weights = selected["weights"]
        frozen = [arg for k, v in weights.items() for arg in ("--weight", f"{k}={v}")]
        if frozen:
            given = record(
                walk(*args, *frozen),
                model,
                seed,
                {"scheme": "given", "weights": weights},
            )
        else:
            given = results["D60"]
        if encode(given) != encode(results["W60"]):
            raise ValueError(f"frozen weights disagree for {target} {seed}")
    return rows


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument(
        "--experimental",
        action="store_true",
        required=True,
        help="enable experimental dispatch capture",
    )
    parser.add_argument("scratch", type=Path)
    parser.add_argument("vrai")
    parser.add_argument("testbed")
    args = parser.parse_args()
    clean = args.scratch.resolve() / "clean"
    binary = clean.parent / "target/release/spock"
    digest = sha(binary)
    try:
        receipt = json.loads((clean.parent / "release.json").read_bytes())
    except (OSError, ValueError) as error:
        raise SystemExit(f"cannot read release.json: {error}") from error
    if receipt != {"vrai": args.vrai, "binary_sha256": digest}:
        raise SystemExit("release receipt mismatch")
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=clean, text=True)
    if head.strip() != args.testbed or subprocess.check_output(
        ["git", "status", "--porcelain", "--ignored", "--", "specs"], cwd=clean
    ):
        raise ValueError("expected clean pinned specs")
    rows = [
        dict(
            vrai=args.vrai,
            testbed=args.testbed,
            binary_sha256=digest,
            steps=60,
            repeats=2,
            D60={"scheme": "uniform"},
        )
    ]
    for target, model in MODELS.items():
        rows.extend(capture(binary, clean, target, model))
    if sha(binary) != digest:
        raise ValueError("binary changed during capture")
    for row in rows:
        print(encode(row))


if __name__ == "__main__":
    main()
