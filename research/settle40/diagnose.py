"""Experimental ordinary checks of the one pinned MultiPaxos input."""
import argparse
import hashlib
import itertools
import json
from pathlib import Path
import subprocess

from panel import Model, SPOCK

ORIGINAL = "217262e74510fe4184ef9fd31ded0f6030d012468121412e5ea6483a98eab188"
SCALED = "7adc08a5d7e0137f659a80353f19666b309c275bf5d72b712a124d35fb00ce3b"
ARMS = ("native", "plain", "guarded")
SETTINGS = {"SPOCK_VM": "0", "SPOCK_PACK": "1"}


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def scaled_input() -> Model:
    path = SPOCK / "specs/multi_paxos.spock"
    model = Model("multi_paxos", path, "small", path.read_bytes())
    scaled = model.scale("MAX_BALLOT", 2, 3)
    if model.identity()["source_sha256"] != ORIGINAL or scaled.identity()["source_sha256"] != SCALED:
        raise ValueError("unexpected original or scaled source")
    return scaled


def rename(value: object, replicas: tuple[int, ...]) -> object:
    """Rename only Replica (TypeId 0). Restore unordered collections after relabeling."""
    if isinstance(value, list):
        return [rename(item, replicas) for item in value]
    if isinstance(value, dict):
        match value:
            case {"Atom": [0, index]}:
                return {"Atom": [0, replicas[index]]}
            case {"Set": items} | {"Map": items}:
                return {next(iter(value)): sorted((rename(v, replicas) for v in items), key=json.dumps)}
        return {key: rename(item, replicas) for key, item in value.items()}
    return value


def compare(left: list, right: list) -> dict:
    """One permutation for the whole trace, including arguments and all nine fields."""
    reference = rename(left, (0, 1, 2))
    longest = 0
    for mapping in itertools.permutations(range(3)):
        other = rename(right, mapping)
        if reference == other:
            return dict(right_to_left=mapping)
        prefix = next((i for i, (a, b) in enumerate(zip(reference, other)) if a != b),
                      min(len(left), len(right)))
        longest = max(longest, prefix)
    # This locates a difference between observed paths, not a semantic divergence.
    return dict(first_unmatched_state=longest)


def run_arm(binary: Path, out: Path, arm: str, source: bytes) -> dict:
    raw = out / f"{arm}.json"
    with raw.open("wb") as stdout, (out / f"{arm}.stderr").open("wb") as stderr:
        try:
            result = subprocess.run([binary, "--experimental", arm, out], input=source,
                                    stdout=stdout, stderr=stderr, env=SETTINGS, timeout=1800)
        except subprocess.TimeoutExpired:
            return dict(timeout=True)
        except OSError as error:
            return dict(error=str(error))
    return dict(exit=result.returncode)


def summarize(out: Path, runs: dict) -> dict:
    traces = {}
    for arm, row in runs.items():
        try:
            report = json.loads((out / f"{arm}.json").read_bytes())
            outcome = report["outcome"]
            row.update({k: report[k] for k in ("distinct", "generated", "depth", "unchecked")})
            row["outcome"] = outcome if isinstance(outcome, str) else next(iter(outcome))
            if row["outcome"] != "InvariantViolated":
                continue
            violation = outcome["InvariantViolated"]
            row["invariant"] = violation["name"]
            trace = violation["trace"]
            if (row.get("exit") == 1 and row["unchecked"] == [] and row["distinct"] > 0
                    and row["invariant"] == "State::linearizable" and len(trace) == row["depth"] == 20
                    and all(set(state) == {"action", "args", "fields"} and len(state["fields"]) == 9
                            for state in trace)
                    and (out / f"{arm}.ir.json").stat().st_size > 0
                    and (out / f"{arm}.trace").stat().st_size > 2):
                traces[arm] = trace
        except (OSError, ValueError, KeyError, TypeError, StopIteration):
            row["incomplete_or_other_outcome"] = True
    pairs = {f"{a}/{b}": compare(traces[a], traces[b])
             for a, b in itertools.combinations(traces, 2)}
    same = len(traces) == 3 and all("right_to_left" in pair for pair in pairs.values())
    return dict(runs=runs, pairs=pairs, comparison="same observed counterexample" if same else "unresolved")


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--experimental", action="store_true", required=True)
    parser.add_argument("directory", type=Path)
    root = parser.parse_args().directory
    binary = root / "target/release/examples/diagnose"
    out = root / "evidence"
    out.mkdir()
    model = scaled_input()
    (out / "small.spock").write_bytes(model.source)
    config = dict(**model.identity(), original_sha256=ORIGINAL, env=SETTINGS, workers=1,
                  binary_sha256=digest(binary), lock_sha256=digest(Path("Cargo.lock")),
                  profile="release", head=command("git", "rev-parse", "HEAD"),
                  base=command("git", "rev-parse", "HEAD^"),
                  spock_tree=command("git", "rev-parse", "HEAD:spock"),
                  rustc=command("rustc", "+1.97.1", "-Vv"), cargo=command("cargo", "+1.97.1", "-V"))
    (out / "config.json").write_text(json.dumps(config, indent=2))
    collect(binary, out, model.source)


def collect(binary: Path, out: Path, source: bytes) -> None:
    runs = {}
    try:
        for arm in ARMS:
            runs[arm] = run_arm(binary, out, arm, source)
            (out / "status.json").write_text(json.dumps(runs, indent=2))
        summary = summarize(out, runs)
        text = json.dumps(summary, indent=2)
        (out / "summary.json").write_text(text)
        print(text)
    finally:
        hashes = "".join(f"{digest(path)}  {path.name}\n" for path in sorted(out.iterdir()))
        (out / "SHA256SUMS").write_text(hashes)
    if (any(row.get("exit") != 0 or row.get("outcome") != "Ok" or row["unchecked"] != []
            or row["distinct"] <= 0 for row in runs.values())
            or len({(r["distinct"], r["generated"], r["depth"]) for r in runs.values()}) != 1):
        raise SystemExit("Expected three matching complete successful searches. Calibration remains stopped.")


def command(*args: str) -> str:
    return subprocess.check_output(args, text=True).strip()


if __name__ == "__main__":
    main()
