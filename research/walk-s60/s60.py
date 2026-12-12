"""Experimental S60 generation for the three pinned clean models in #200."""

import argparse
import hashlib
import json
import math
import os
import re
import subprocess
import tempfile
from pathlib import Path

DISPATCH = Path(__file__).resolve().parent.parent / "walk-dispatch/walks.jsonl"
DISPATCH_SHA = "8e044dfc23f7b4b022aa85d18f77d7d4ea3f14dd5e8a23e78e9493d815446487"
SEEDS = (100000000, 200000000)
SAMPLER = "crates/harness/src/eval.rs"
SAMPLER_SHA = "01c3b5061e3d77c4758172f8137c574436825940a298508564b198eab6d8bbf2"


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def encode(value: object) -> str:
    return json.dumps(value, sort_keys=True, separators=(",", ":"))


def verify_release(scratch: Path, pins: dict) -> Path:
    binary = scratch / "target/release/spock"
    receipt = json.loads((scratch / "release.json").read_bytes())
    if receipt != {key: pins[key] for key in ("vrai", "binary_sha256")}:
        raise ValueError("release receipt mismatch")
    if digest(binary.read_bytes()) != pins["binary_sha256"]:
        raise ValueError("release digest mismatch")
    return binary


def compile_sampler(source: bytes, work: Path) -> Path:
    # Lines 540-584 at the testbed pin are self-contained SplitMix64 and swarm.
    rust = (
        b"".join(source.splitlines(keepends=True)[539:584])
        + b"""
fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut args = std::env::args().skip(1);
    let seed = args.next().ok_or("missing seed")?.parse()?;
    let actions: Vec<_> = args.collect();
    if actions.is_empty() { return Err("empty action list".into()); }
    let (weights, steps) = swarm(&actions, seed);
    println!("{steps}");
    for (name, weight) in weights { println!("{name} {weight}"); }
    Ok(())
}
"""
    )
    sampler = work / "swarm"
    subprocess.run(
        ["rustc", "+1.97", "--edition=2021", "-", "-o", sampler],
        input=rust,
        check=True,
        cwd=work,
    )
    return sampler


def reference(count: int, seed: int) -> tuple[list[bool], list[int], int]:
    """Independent draw check, including retries of the entire mask."""
    if count <= 0:
        raise ValueError("empty action list")
    bits = (1 << 64) - 1

    def draw() -> float:
        nonlocal seed
        seed = (seed + 0x9E3779B97F4A7C15) & bits
        z = seed
        z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & bits
        z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & bits
        return ((z ^ (z >> 31)) >> 11) / (1 << 53)

    while True:
        mask = [draw() < 0.5 for _ in range(count)]
        if any(mask):
            break
    weights = [math.floor(16 ** draw() + 0.5) if included else 0 for included in mask]
    return mask, weights, 30 + math.floor(271 * draw())


def sample(
    sampler: Path, actions: list[str], seed: int
) -> tuple[list[bool], dict, int]:
    mask, values, length = reference(len(actions), seed)
    output = subprocess.check_output([sampler, str(seed), *actions], text=True)
    first, *pairs = output.splitlines()
    ordered = [(name, int(weight)) for name, weight in (p.split() for p in pairs)]
    if ordered != list(zip(actions, values)) or int(first) != length:
        raise ValueError(f"unexpected sampler draw at {seed}: {output}")
    return mask, dict(ordered), int(first)


def declarations(source: str, coverage: dict) -> list[str]:
    # Only the three hash-checked root specs. Each has a single State impl.
    names = re.findall(r"^    action (\w+)\(self\b", source, re.MULTILINE)
    actions = [f"State::{name}" for name in names if name != "next"]
    if coverage["complete"] is not True or not coverage["guards"]:
        raise ValueError("incomplete guard search")
    witnesses = coverage["actions"]
    if any(w["trace"][-1]["action"] != w["action"] for w in witnesses):
        raise ValueError("invalid action witness")
    found = [w["action"] for w in witnesses]
    found.extend(coverage["unreachable"])
    found.extend(coverage["unreachable_within_constraints"])
    if (
        not actions
        or len(set(actions)) != len(actions)
        or sorted(actions) != sorted(found)
    ):
        raise ValueError(f"action inventory mismatch: {actions} vs {found}")
    return actions


def record(report: dict, weights: dict, steps: int) -> dict:
    expected = {"scheme": "given", "weights": weights}
    if encode(report["weights"]) != encode(expected) or "fallback" in report:
        reported = report["weights"].get("weights", {})
        missing = [f"{a}={w}" for a, w in weights.items() if a not in reported]
        detail = f": missing {', '.join(missing)}" if missing else ""
        raise ValueError(f"unexpected S60 policy or weights{detail}")
    initial, *trace = report["trace"]
    taken = len(trace)
    if (
        initial["action"] is not None
        or report["steps"] != steps
        or report["taken"] != taken
        or taken > steps
        or report["stopped"] != ("limit" if taken == steps else "no_moves")
    ):
        raise ValueError("invalid walk length or termination")
    inputs = [[s["action"], s["args"]] for s in trace]
    if any(a not in weights or not isinstance(args, list) for a, args in inputs):
        raise ValueError("unexpected walk input")
    zero = [i for i, (a, _) in enumerate(inputs, 1) if weights[a] == 0]
    return dict(
        taken=taken,
        stopped=report["stopped"],
        ambiguous=report["ambiguous"],
        zero_steps=zero,
        inputs=inputs,
        inputs_sha256=digest(encode(inputs).encode()),
    )


def capture(scratch: Path, repo: Path, work: Path) -> list[dict]:
    data = DISPATCH.read_bytes()
    if digest(data) != DISPATCH_SHA:
        raise ValueError("dispatch evidence mismatch")
    pins, *rows = map(json.loads, data.splitlines())
    binary = verify_release(scratch, pins)
    env = os.environ.copy()
    for key in ("SPOCK_WALK_ARGS", "SPOCK_VM"):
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

    source = blob(SAMPLER)
    if digest(source) != SAMPLER_SHA:
        raise ValueError("sampler digest mismatch")
    sampler = compile_sampler(source, work)
    results = [
        dict(
            policy="S60",
            dispatch_sha256=DISPATCH_SHA,
            sampler_sha256=SAMPLER_SHA,
            seeds=SEEDS,
            repeats=2,
            **{k: pins[k] for k in ("vrai", "testbed", "binary_sha256")},
        )
    ]
    for header in (row for row in rows if "files" in row):
        target, model = header["target"], header["model"]
        spec = f"specs/{target}/{target}.spock"
        for path, expected in header["files"].items():
            raw = blob(path)
            if digest(raw) != expected:
                raise ValueError(f"spec digest mismatch: {path}")
            (work / path).parent.mkdir(parents=True, exist_ok=True)
            (work / path).write_bytes(raw)

        def run(command: str, *args: str) -> dict:
            cmd = [binary, command, spec, "--model", model, "--json", *args]
            result = json.loads(
                subprocess.check_output(cmd, cwd=work, env=env, timeout=120)
            )
            if (result["version"], result["spec"], result["model"]) != (1, spec, model):
                raise ValueError("unexpected report identity")
            return result

        check = run("check", "--no-config", "--cover", "guards")
        if check["outcome"]["kind"] != "ok":
            raise ValueError(f"failed check: {target}")
        coverage = check["coverage"]
        actions = declarations((work / spec).read_text(), coverage)
        results.append(
            dict(
                target=target,
                model=model,
                actions=actions,
                witnesses=[w["action"] for w in coverage["actions"]],
                unreachable=coverage["unreachable"],
                unreachable_within_constraints=coverage[
                    "unreachable_within_constraints"
                ],
            )
        )
        for seed in SEEDS:
            mask, weights, steps = sample(sampler, actions, seed)
            flags = [
                arg for a, w in weights.items() for arg in ("--weight", f"{a}={w}")
            ]
            runs = []
            for _ in range(2):
                report = run("walk", "--seed", str(seed), "--steps", str(steps), *flags)
                if report["seed"] != seed:
                    raise ValueError("wrong walk seed")
                runs.append(record(report, weights, steps))
            if encode(runs[0]) != encode(runs[1]):
                raise ValueError(f"unstable S60 inputs: {target} {seed}")
            results.append(
                dict(
                    model=model,
                    seed=seed,
                    mask=mask,
                    weights=weights,
                    steps=steps,
                    **runs[0],
                )
            )
    verify_release(scratch, pins)
    return results


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument(
        "--experimental",
        action="store_true",
        required=True,
        help="enable experimental S60 capture",
    )
    parser.add_argument("scratch", type=Path)
    parser.add_argument("repo", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        output = capture(args.scratch.resolve(), args.repo.resolve(), Path(directory))
    for row in output:
        print(encode(row))
