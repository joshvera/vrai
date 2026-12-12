"""Exercise the experimental recipe at the adapter boundary and publication gate."""

import json
from pathlib import Path
import shlex
import subprocess
import sys
from tempfile import TemporaryDirectory

from replay import MODELS, POLICIES, SEEDS, encode, frozen, sha256

LATE = ("three_rms", 200000000, "W60")
FIRST = ("three_ballots", 100000000, "D60")
FAULTS = {
    "inputs": ("ordered-inputs", FIRST),
    "reset": ("reset-observation", LATE),
    "transition": ("transition-observation", LATE),
    "probe-count": ("probe-count", LATE),
    "refusal": ("refused-enabled", LATE),
    "refusal-observation": ("refusal-observation", LATE),
    "probe-observation": ("probe-observation", LATE),
}


def mutate(case: str, frames: list[dict]) -> dict:
    if case in ("reset", "transition"):
        index = 0 if case == "reset" else 1
        frame = frames[index]
        key = next(iter(frame["state"]))
        del frame["state"][key]
        for probe in frame["probes"]:
            if probe["result"] == "refused":
                del probe["state"][key]
        return {"line": index + 1, "removed": key}
    if case == "probe-count":
        frames[-1]["probes"].clear()
        return {"line": len(frames)}
    if case == "refusal-observation":
        probe = next(p for p in frames[-1]["probes"] if p["result"] == "refused")
        key = next(iter(probe["state"]))
        del probe["state"][key]
        return {"line": len(frames), "removed": key}
    if case in ("probe-observation", "refusal"):
        for index in reversed(range(len(frames))):
            frame = frames[index]
            for probe in frame["probes"]:
                if probe["result"] != "took":
                    continue
                if case == "refusal":
                    probe.update(result="refused", state=frame["state"])
                    return {"line": index + 1, "result": "refused"}
                key = next(iter(probe["state"]))
                del probe["state"][key]
                return {"line": index + 1, "removed": key}
    raise ValueError(f"no observation to change for {case}")


def forward(config_path: Path, args: list[str]) -> int:
    config = json.loads(config_path.read_bytes())
    data = sys.stdin.buffer.read()
    selected = args[2] == config["model"] and sha256(data) == config["input_sha256"]
    alternate = config["alternate_inputs"]
    child = subprocess.run([config["adapter"], *args], stdout=subprocess.PIPE,
                           input=encode(alternate) if selected and alternate else data, timeout=120)
    if child.returncode == 0 and selected:
        case = config["case"]
        capture = json.loads(child.stdout)
        change = {"inputs_sha256": sha256(encode(alternate))} if case == "inputs" else (
            mutate(case, capture["frames"])
        )
        with Path(config["marker"]).open("xb") as marker:
            marker.write(encode({"case": case, **change}) + b"\n")
        sys.stdout.buffer.write(encode(capture))
    else:
        sys.stdout.buffer.write(child.stdout)
    return child.returncode


def invoke(runner: Path, scratch: Path, spock: Path,
           digest: str) -> subprocess.CompletedProcess[bytes]:
    return subprocess.run(
        ["just", "replay", scratch, spock, digest, "--experimental"], cwd=runner,
        stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=360,
    )


def diagnostics(stderr: bytes) -> dict:
    for line in stderr.splitlines():
        try:
            diagnostic = json.loads(line)
        except json.JSONDecodeError:
            continue
        if isinstance(diagnostic, dict) and "error" in diagnostic:
            return diagnostic
    return {}


def clean(scratch: Path, spock: Path, adapter_sha: str, runner: Path) -> bool:
    result = invoke(runner, scratch, spock, adapter_sha)
    rows = [json.loads(line) for line in result.stdout.splitlines()]
    expected = [[model, seed, policy] for _, model, _ in MODELS
                for seed in SEEDS for policy in POLICIES]
    observed = [[row["model"], row["seed"], row["policy"]] for row in rows]
    verdict = {"exit": 14, "kind": "diverges", "line": 2, "matched": 1}
    corruptions = sum(encode(row["corruption"]) == encode(verdict) for row in rows)
    ok = result.returncode == 0 and encode(observed) == encode(expected) and corruptions == 12
    print(encode({
        "control": "clean", "passed": ok, "exit": result.returncode,
        "rows": len(rows), "corruptions_rejected": corruptions, "stdout_bytes": len(result.stdout),
        "diagnostic": diagnostics(result.stderr),
    }).decode(), flush=True)
    return ok


def fault(case: str, scratch: Path, spock: Path, adapter: Path, runner: Path, walks: dict) -> bool:
    error, cell = FAULTS[case]
    model, seed, policy = cell
    with TemporaryDirectory(prefix=f"control-{case}-", dir=scratch) as temp:
        root = Path(temp)
        marker = root / "fault.json"
        config = root / "wrapper.json"
        config.write_bytes(encode({
            "model": model, "input_sha256": walks[cell]["inputs_sha256"],
            "adapter": str(adapter), "marker": str(marker), "case": case,
            "alternate_inputs": walks[model, seed, "W60"]["inputs"] if case == "inputs" else None,
        }))
        (root / "tree").symlink_to(scratch / "tree", target_is_directory=True)
        wrapper = root / "target/release/walk-replay-dw"
        wrapper.parent.mkdir(parents=True)
        argv = [sys.executable, "-B", str(Path(__file__).resolve()), "--forward", str(config)]
        wrapper.write_text(f'#!/bin/sh\nexec {shlex.join(argv)} "$@"\n')
        wrapper.chmod(0o700)
        wrapper_sha = sha256(wrapper.read_bytes())

        result = invoke(runner, root, spock, wrapper_sha)
        diagnostic = diagnostics(result.stderr)
        injected = json.loads(marker.read_bytes()) if marker.is_file() else {}
        expected = {"error": error, "model": model, "seed": seed, "policy": policy}
        ok = (
            injected.get("case") == case and result.returncode == 1 and not result.stdout
            and encode({key: diagnostic.get(key) for key in expected}) == encode(expected)
        )
        if case == "refusal":
            actual = diagnostic.get("actual", {})
            ok = (ok and actual.get("kind") == "enabled" and actual.get("holds") == "all"
                  and type(actual.get("enabled")) is int and actual["enabled"] > 0)
        print(encode({
            "control": case, "passed": ok, "exit": result.returncode,
            "stdout_bytes": len(result.stdout), "diagnostic": diagnostic,
            "injected": injected, "wrapper_sha256": wrapper_sha,
        }).decode(), flush=True)
        return ok


def main(flag: str, scratch: str, spock: str, adapter_sha: str, case: str, runner: str) -> int:
    if flag != "--experimental" or sys.flags.optimize < 2:
        raise SystemExit("controls require --experimental and PYTHONOPTIMIZE=2")
    if case not in ("all", "clean", *FAULTS):
        raise SystemExit(f"unknown control: {case}")
    root, binary, recipe = (Path(path).resolve() for path in (scratch, spock, runner))
    adapter = root / "target/release/walk-replay-dw"
    if sha256(adapter.read_bytes()) != adapter_sha:
        raise SystemExit("wrong adapter SHA-256")
    _, groups = frozen()
    walks = {(walk["model"], walk["seed"], walk["policy"]): walk
             for _, cases in groups for walk in cases}
    cases = ("clean", *FAULTS) if case == "all" else (case,)
    results = []
    for name in cases:
        results.append(clean(root, binary, adapter_sha, recipe) if name == "clean"
                       else fault(name, root, binary, adapter, recipe, walks))
    count = sum(results)
    print(f"{count}/{len(results)} recipe controls passed, Python optimize={sys.flags.optimize}")
    return int(count == 0 or count != len(results))


if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "--forward":
        sys.exit(forward(Path(sys.argv[2]), sys.argv[3:]))
    sys.exit(main(*sys.argv[1:]))
