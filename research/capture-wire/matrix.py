"""Experimental F0024 wire probe using replay M1's cache adapter and host receipt."""

import argparse
import hashlib
import json
import os
from dataclasses import dataclass
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory


@dataclass(frozen=True)
class Checker:
    binary: Path
    revision: str
    rust: str


def verified_checker(target: Path, revision: str, directory: Path) -> Checker:
    record = target / "checker.txt"
    if not record.is_file():
        raise SystemExit("missing checker build record")
    pinned, rust, digest = record.read_text().splitlines()
    if pinned != revision or not rust:
        raise SystemExit("checker build record does not match pinned revision")
    # Execute only the private copy we hash, even if the target changes mid-run.
    binary = directory / "spock"
    shutil.copy(target / "debug/spock", binary)
    if hashlib.sha256(binary.read_bytes()).hexdigest() != digest:
        raise SystemExit("checker digest mismatch")
    return Checker(binary, pinned, rust)


def adapter(source: str, case: str) -> str:
    # Keep the fixture's own broken and saw modes. Only vary took replies.
    if case in ("omitted", "nonempty"):
        return source
    value = {"empty": "[]", "null": "None", "malformed": "{}"}[case]
    marker = "            wire = json.dumps(answer)"
    assert source.count(marker) == 1
    return source.replace(marker, f'            if "apply" in request:\n'
                                  f'                answer["saw"] = {value}\n{marker}')


def run(root: Path, build: Checker, case: str, capture: bool, cache: Path) -> dict:
    shutil.copy(cache, root / "cache.spock")
    command = [build.binary, "trace", "drive", "cache.spock", "--model", "hook",
               "--seeds", "3", "--steps", "12", "--max-states", "4567",
               "--require-fields", "durable,pending"]
    if capture:
        command.extend(["--capture", "sealed"])
    mode = "saw" if case == "nonempty" else "broken"
    with (root / "stderr").open("w") as errors, subprocess.Popen(
        command, cwd=root, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=errors
    ) as checker:
        with subprocess.Popen(
            [sys.executable, "-E", "replay.py", mode, "snapshot" if capture else "original"],
            cwd=root, stdin=checker.stdout, stdout=checker.stdin,
        ) as host:
            # Only the adapter may keep the reply pipe open during EOF verification.
            checker.stdin.close()
            checker.stdout.close()
            try:
                checker.wait(timeout=30)
                host.wait(timeout=30)
            except subprocess.TimeoutExpired:
                host.kill()
                checker.kill()
                raise

    # replay.py writes received.json only after verifying EOF following done.
    requests = [json.loads(line) for line in (root / "requests.jsonl").read_text().splitlines()]
    # M1 compares the exact inner JSON bytes, including UTF-8 diagnostics.
    received = (root / "received.json").read_text().removesuffix("\n")
    assert received.startswith('{"done":') and received.endswith("}")
    done = json.loads(received)["done"]
    assert requests[-1] == {"done": done}
    assert requests[1] == {"start": {"seed": 3}}
    digests = re.findall(r"^capture (.*)$", (root / "stderr").read_text(), re.M)
    pending, sealed = root / ".sealed.pending", root / "sealed"
    assert not sealed.exists()
    phase = "capture" if capture else "ordinary"
    print(case, phase, checker.returncode, done["failure"], f"adapter={host.returncode}",
          f"applies={len(requests)-3}", f"digest={len(digests)}", f"pending={pending.exists()}",
          done["message"].splitlines()[0], flush=True)
    accepted = capture and case == "omitted"
    assert pending.exists() == accepted and len(digests) == int(accepted)
    if not capture or accepted:
        assert (checker.returncode, host.returncode, done["failure"]) == (14, 14, "conformance")
        assert len(requests) == 15 and done["seed"] == 3 and done["step"] == 12
        assert done["inputs"][-1]["action"] == "State::flush"
        if case == "nonempty":
            assert done["message"].startswith("a state seen during State::flush")
        else:
            assert "no behavior of hook matches line 13" in done["message"]
    if not capture:
        return done

    files = ["replay.py"]
    receipt = {
        "done_count": sum("done" in r for r in requests), "eof": True,
        "checker_exit": checker.returncode, "adapter_exit": host.returncode,
        "capture": digests[0] if digests else "", "reset": "cache-empty/1", "reset_ok": True,
        "checker_revision": build.revision, "rust": build.rust,
        "driver": {"name": "cache", "source": files, "binary": "replay.py"},
        "target": {"repo": "vrai", "revision": build.revision, "tree": files, "backend": "python",
                   "editable": "replay.py", "binary": "replay.py"},
        "runtime": {"platform": sys.platform, "dependencies": ["Cargo.lock"], "bug_flag": True},
        "mapping": "cache/1", "mapping_sources": files, "fields": ["durable", "pending"],
    }
    result = subprocess.run(
        [build.binary, "trace", "experimental-finalize", "sealed"], cwd=root,
        input=received[:-1] + "," + json.dumps(receipt)[1:], text=True, capture_output=True, timeout=30,
    )
    print(case, "finalize", result.returncode, f"sealed={sealed.exists()}",
          result.stdout.strip(), result.stderr.strip(), flush=True)
    assert not pending.exists()
    if accepted:
        assert re.fullmatch("[0-9a-f]{64}", receipt["capture"])
        assert result.returncode == 0 and re.fullmatch("[0-9a-f]{64}", result.stdout.strip())
        manifest = json.loads((sealed / "manifest.json").read_text())
        assert manifest["profile"] == "drive-took/1" and manifest["receipt"]["batch_exit"] == 14
        assert json.loads((sealed / "done.json").read_text()) == done
        assert (sealed / "model/cache.spock").read_bytes() == cache.read_bytes()
        outcome = json.loads((sealed / "report.json").read_text())["outcome"]
        assert outcome["kind"] == "diverges" and outcome["line"] == 13
        assert outcome["misses"][0]["why"]["step"]["action"] == "State::flush"
    else:
        assert (checker.returncode, host.returncode, done["failure"]) == (150, 0, "runtime")
        assert len(requests) == 4 and "unknown field `saw`" in done["message"]
        assert result.returncode == 150 and "both exits 14" in result.stderr
        assert not result.stdout and not sealed.exists()
    return done


def main() -> None:
    if not __debug__ or os.environ.get("PYTHONOPTIMIZE"):
        raise SystemExit("Python assertions required for matrix and adapter")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--experimental", required=True, action="store_true")
    parser.add_argument("m1", type=Path)
    parser.add_argument("revision")
    parser.add_argument("target", type=Path)
    args = parser.parse_args()
    for key in ("SPOCK_DRIVE_SEED", "SPOCK_DRIVE_DUMP"):
        os.environ.pop(key, None)
    with TemporaryDirectory() as directory:
        build = verified_checker(args.target, args.revision, Path(directory))
        matrix(build, args.m1 / "spock")


def matrix(build: Checker, spock: Path) -> None:
    cache = spock / "crates/spock_trace/tests/drive/cache.spock"
    source = (spock / "crates/spock/tests/fixtures/replay.py").read_text()
    baseline = None
    for case in ("omitted", "empty", "nonempty", "null", "malformed"):
        for capture in (False, True):
            with TemporaryDirectory() as directory:
                root = Path(directory)
                shutil.copy(spock / "Cargo.lock", root)
                (root / "replay.py").write_text(adapter(source, case))
                done = run(root, build, case, capture, cache)
                if baseline is None:
                    baseline = done
                if case == "omitted" or (not capture and case != "nonempty"):
                    assert done["trace"] == baseline["trace"] and done["inputs"] == baseline["inputs"]


if __name__ == "__main__":
    main()
