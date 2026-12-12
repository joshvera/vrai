"""Capture the M1 imports case using the reviewed protocol adapter."""

import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from fixtures import pin, require


def capture(root: Path, binary: Path, checkout: Path, revision: str) -> None:
    crates = checkout / "spock/crates"
    adapter = root / "replay.py"
    shutil.copyfile(crates / "spock/tests/fixtures/replay.py", adapter)
    pin(adapter, "8d598612a9dbb8476ace44db3e3c1f755f9dc760d37323b383fc29b322e6ce29")
    cache = (crates / "spock_trace/tests/drive/cache.spock").read_bytes()
    (root / "cache.spock").write_bytes(b"use lib::holder;\n" + cache)
    (root / "lib").mkdir()
    (root / "lib/holder.spock").write_text("use shared::B;\nconst C: Int = B;\n")
    (root / "shared.spock").write_text("const B: Int = 1;\n")
    shutil.copyfile(checkout / "spock/Cargo.lock", root / "Cargo.lock")

    drive = [binary, "trace", "drive", "cache.spock", "--model", "hook",
             "--seeds", "0..10", "--steps", "12", "--max-states", "4567",
             "--require-fields", "durable,pending", "--capture", "sealed"]
    env = {k: v for k, v in os.environ.items() if not k.startswith("SPOCK_")}
    with (root / "stderr").open("w") as log, subprocess.Popen(
        drive, cwd=root, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=log, env=env
    ) as checker:
        try:
            with subprocess.Popen(
                [sys.executable, "-I", adapter, "imports", "snapshot"],
                cwd=root, stdin=checker.stdout, stdout=checker.stdin, env=env,
            ) as host:
                # M1 waits for reply EOF before closing the request pipe.
                checker.stdin.close()
                try:
                    host.wait(timeout=30)
                finally:
                    if host.poll() is None:
                        host.kill()
            checker.wait(timeout=10)
            require(checker.stdout.read() == b"", "missing checker EOF")
        finally:
            if checker.poll() is None:
                checker.kill()
    stderr = (root / "stderr").read_text()
    print(f"drive={checker.returncode} adapter={host.returncode}\n{stderr}")
    require(checker.returncode == host.returncode == 14, "expected two exits 14")
    requests = (root / "requests.jsonl").read_bytes().splitlines(keepends=True)
    received = (root / "received.json").read_bytes()
    terminals = [line for line in requests if "done" in json.loads(line)]
    require(terminals == [received] and requests[-1] == received, "wrong terminal")
    require(json.loads(received)["done"]["failure"] == "conformance", "wrong failure")
    capture_id, = [s.removeprefix("capture ") for s in stderr.splitlines()
                   if s.startswith("capture ")]
    receipt = {
        "done_count": 1, "eof": True, "checker_exit": checker.returncode,
        "adapter_exit": host.returncode, "capture": capture_id, "reset": "cache-empty/1",
        "reset_ok": True, "checker_revision": revision, "rust": "1.97",
        "driver": {"name": "cache", "source": ["replay.py"], "binary": "replay.py"},
        "target": {"repo": "vrai", "revision": revision, "tree": ["replay.py"],
                   "backend": "python", "editable": "replay.py", "binary": "replay.py"},
        "runtime": {"platform": sys.platform, "dependencies": ["Cargo.lock"], "bug_flag": True},
        "mapping": "cache/1", "mapping_sources": ["replay.py"], "fields": ["durable", "pending"],
    }
    # Keep the exact raw done object bound by M1.
    payload = received.rstrip()[:-1] + b"," + json.dumps(receipt).encode()[1:]
    subprocess.run([binary, "trace", "experimental-finalize", "sealed"],
                   cwd=root, input=payload, check=True, env=env)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--experimental", action="store_true", required=True)
    parser.add_argument("binary", type=Path)
    parser.add_argument("checkout", type=Path)
    parser.add_argument("revision")
    parser.add_argument("destination", type=Path)
    args = parser.parse_args()
    pin(args.binary)
    with tempfile.TemporaryDirectory() as temp:
        capture(Path(temp), args.binary, args.checkout, args.revision)
        shutil.copytree(Path(temp) / "sealed", args.destination)
