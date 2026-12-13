"""Exercise the experimental replay recipe with damaged inputs and real driver output."""

import hashlib
import json
from pathlib import Path
import shlex
import subprocess
import sys
from tempfile import TemporaryDirectory


def encode(value: object) -> bytes:
    return json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False).encode()


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def forward(root: Path, args: list[str]) -> int:
    config = json.loads((root / "config").read_bytes())
    data = sys.stdin.buffer.read()
    child = subprocess.run([config["adapter"], *args], input=data, stdout=subprocess.PIPE)
    if child.returncode or digest(data) != config["inputs"]:
        sys.stdout.buffer.write(child.stdout)
        return child.returncode

    capture = json.loads(child.stdout)
    reset, first, second, *_ = capture["frames"]
    case = config["case"]
    if case in ("probe", "refusal"):
        status = "took" if case == "probe" else "refused"
        probe = next(p for p in reset["probes"] if p["result"] == status)
        del probe["state"]["phase1a"]
    elif case == "order":
        first["args"], second["args"] = second["args"], first["args"]
    elif case == "observation":
        first["state"] = reset["state"]
    elif case == "reset":
        del reset["state"]["phase1a"]
    else:
        raise ValueError(case)
    altered = encode(capture)
    if altered == encode(json.loads(child.stdout)):
        raise ValueError("unchanged fault")
    with (root / "injected").open("xb") as marker:
        marker.write(encode(case))
    sys.stdout.buffer.write(altered)
    return 0


def invoke(scratch: Path, spock: Path, sha: str, panel: Path) -> subprocess.CompletedProcess:
    return subprocess.run(["just", "replay", scratch, spock, sha, panel, "--experimental"],
                          capture_output=True, timeout=3600)


def check(case: str, expected: dict, result: subprocess.CompletedProcess, **details: object) -> bool:
    reports = [json.loads(line) for line in result.stderr.splitlines() if line.startswith(b"{")]
    report = reports[-1] if reports else {}
    actual = {key: report.get(key) for key in expected}
    ok = result.returncode == 1 and not result.stdout and encode(actual) == encode(expected)
    if case == "observation":
        outcome = report.get("outcome", {})
        ok = ok and encode([outcome.get("kind"), outcome.get("line")]) == encode(["diverges", 2])
    print(encode(dict(case=case, exit=result.returncode, stdout_bytes=len(result.stdout),
                      passed=ok, diagnostic=actual, **details)).decode(), flush=True)
    return ok


def main(flag: str, scratch: str, spock: str, sha: str, panel: str) -> int:
    if flag != "--experimental" or sys.flags.optimize != 2:
        raise SystemExit("experimental controls require --experimental and PYTHONOPTIMIZE=2")
    build, binary, source = (Path(p).resolve() for p in (scratch, spock, panel))
    adapter = build / "target/release/walk-replay-dw"
    if digest(adapter.read_bytes()) != sha:
        raise ValueError("wrong driver digest")
    cells = list(map(json.loads, source.read_bytes().splitlines()))
    results = []
    for case, error in [("order", "ordered-inputs"), ("observation", "trace-exit"),
                        ("reset", "reset-observation"), ("refusal", "refusal-observation"),
                        ("probe", "probe-observation")]:
        # The probe fault comes after a complete cell, catching premature publication.
        cell = cells[1 if case == "probe" else 0]
        walk = cell["walks"][0]
        with TemporaryDirectory(dir=build) as temp:
            root = Path(temp)
            (root / "tree").symlink_to(build / "tree")
            (root / "config").write_bytes(encode(dict(case=case, adapter=str(adapter),
                                                      inputs=digest(encode(walk["inputs"])))))
            wrapper = root / "target/release/walk-replay-dw"
            wrapper.parent.mkdir(parents=True)
            args = [sys.executable, "-B", str(Path(__file__).resolve()), "--forward", str(root)]
            wrapper.write_text(f'#!/bin/sh\nexec {shlex.join(args)} "$@"\n')
            wrapper.chmod(0o700)
            receipt = digest(wrapper.read_bytes())
            result = invoke(root, binary, receipt, source)
            if json.loads((root / "injected").read_bytes()) != case:
                raise ValueError("wrong fault")
            expected = dict(error=error, model="three_ballots", policy=cell["policy"], seed=100000000)
            if case == "observation":
                expected["code"] = 14
            results.append(check(case, expected, result, wrapper_sha256=receipt))

    with TemporaryDirectory(dir=build) as temp:
        path = Path(temp) / "panel"
        path.write_bytes(b"")
        results.append(check("empty", dict(error="inventory", cells=0), invoke(build, binary, sha, path)))
        walks = cells[-1]["walks"]
        walks[-1]["seed"] -= 1
        path.write_bytes(b"".join(encode(c) + b"\n" for c in cells))
        results.append(check("boundary", dict(error="walk-boundary", seed=200000004),
                             invoke(build, binary, sha, path)))
        walks[-1]["seed"] += 1
        walks[-1]["inputs"].reverse()
        path.write_bytes(b"".join(encode(c) + b"\n" for c in cells))
        results.append(check("digest", dict(error="panel-digest"), invoke(build, binary, sha, path)))
        walks.pop()
        path.write_bytes(b"".join(encode(c) + b"\n" for c in cells))
        results.append(check("truncated", dict(error="budget", model="small", start=200000000,
                                               policy="S60", taken=508), invoke(build, binary, sha, path)))
    print(f"{sum(results)}/{len(results)} controls passed, Python optimize={sys.flags.optimize}")
    if len(results) != 9 or not all(results):
        return 1

    # Check the bytes actually published by just, including all probe summaries.
    clean = invoke(build, binary, sha, source)
    recorded = Path("replay.jsonl").read_bytes()
    count = len(clean.stdout.splitlines())
    match = clean.returncode == 0 and count == 18 and clean.stdout == recorded
    print(encode(dict(case="clean", exit=clean.returncode, cells=count, passed=match,
                      sha256=digest(clean.stdout))).decode())
    if not match:
        sys.stderr.buffer.write(clean.stderr)
    return int(not match)


if __name__ == "__main__":
    if sys.argv[1] == "--forward":
        sys.exit(forward(Path(sys.argv[2]), sys.argv[3:]))
    sys.exit(main(*sys.argv[1:]))
