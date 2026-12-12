"""Experimental F0024 M1 cache publication probe."""

import argparse
import hashlib
import json
import os
import shutil
import sys
from pathlib import Path
from subprocess import PIPE, Popen, check_output
from tempfile import TemporaryDirectory


def require(ok: bool, detail: object) -> None:
    if not ok:
        raise RuntimeError(detail)


def pinned(path: Path, expected: str) -> Path:
    actual = hashlib.sha256(path.read_bytes()).hexdigest()
    require(actual == expected, f"{path} SHA-256 {actual}, expected {expected}")
    return path


def capture(root: Path, cli: Path, crates: Path, revision: str) -> dict:
    shutil.copyfile(crates / "spock_trace/tests/drive/cache.spock", root / "cache.spock")
    adapter = root / "replay.py"
    shutil.copyfile(crates / "spock/tests/fixtures/replay.py", adapter)
    pinned(adapter, "8d598612a9dbb8476ace44db3e3c1f755f9dc760d37323b383fc29b322e6ce29")
    command = [cli, "trace", "drive", "cache.spock", "--model", "hook",
               "--seeds", "0..10", "--steps", "12", "--max-states", "4567",
               "--require-fields", "durable,pending", "--capture", "sealed"]
    transcript = []
    with Popen(command, cwd=root, stdin=PIPE, stdout=PIPE, stderr=PIPE) as drive:
        with Popen([sys.executable, adapter, "broken", "snapshot"], cwd=root,
                   stdin=PIPE, stdout=drive.stdin) as host:
            drive.stdin.close()
            # Forward through done, then verify checker EOF independently of
            # replay.py's optional assertions (the adapter closes replies first).
            for line in drive.stdout:
                require(line.endswith(b"\n"), line)
                transcript.append(json.loads(line))
                host.stdin.write(line)
                host.stdin.flush()
            host.stdin.close()
            exits = drive.wait(), host.wait()
            diagnostic = drive.stderr.read()
    require(exits == (14, 14), (exits, diagnostic))
    require(transcript[0]["protocol"] == 1 and len(transcript[0]["inputs"]) == 7, transcript[0])
    received = json.loads((root / "received.json").read_bytes())
    require([msg for msg in transcript if "done" in msg] == [received] == transcript[-1:], received)
    done = received["done"]
    require(done["failure"] == "conformance", done)
    require(json.loads(done["trace"].splitlines()[-1])["action"] == "State::flush", done)
    [token] = [line[8:] for line in diagnostic.decode().splitlines() if line.startswith("capture ")]
    return {
        "done": done, "done_count": 1, "eof": True, "checker_exit": exits[0],
        "adapter_exit": exits[1], "capture": token, "reset": "cache-empty/1",
        "reset_ok": True, "checker_revision": revision, "rust": "1.97",
        "driver": {"name": "cache", "source": ["replay.py"], "binary": "replay.py"},
        "target": {"repo": "vrai", "revision": revision, "tree": ["replay.py"],
                   "backend": "python", "editable": "replay.py", "binary": "replay.py"},
        "runtime": {"platform": sys.platform, "dependencies": [], "bug_flag": True},
        "mapping": "cache/1", "mapping_sources": ["replay.py"], "fields": ["durable", "pending"],
    }


def finalize(root: Path, cli: Path, receipt: dict, closed: bool = False) -> tuple[int, bytes, bytes]:
    # M1 hashes compact UTF-8 done bytes. ASCII escapes change the digest.
    wire = json.dumps(receipt, ensure_ascii=False, sort_keys=True, separators=(",", ":")).encode()
    with Popen([cli, "trace", "experimental-finalize", "sealed"], cwd=root,
               stdin=PIPE, stdout=PIPE, stderr=PIPE) as child:
        child.stdin.write(wire)
        child.stdin.flush()
        if closed:
            child.stdout.close()  # sole reader gone before bounded(stdin) can see EOF
        child.stdin.close()
        output = b"" if closed else child.stdout.read()
        return child.wait(), output, child.stderr.read()


def inventory(root: Path) -> dict:
    return {str(p.relative_to(root)): (p.stat().st_ino, p.read_bytes() if p.is_file() else None)
            for p in root.rglob("*")}


def verify(package: Path, digest: Path, cli: Path, model: Path, receipt: dict) -> str:
    manifest = package / "manifest.json"
    data = json.loads(manifest.read_bytes())
    names = ["done.json", "model/cache.spock", "report.json"]
    require(set(inventory(package)) == {"manifest.json", "model", *names}, "unexpected tree")
    hashes = check_output([digest, manifest, cli, *(package / n for n in names)]).decode().splitlines()
    identity, checker, *payload = hashes
    require(data["files"] == dict(zip(names, payload, strict=True)), data["files"])
    require(data["checker"]["binary"] == checker, data["checker"])
    require((package / names[1]).read_bytes() == model.read_bytes(), "model mismatch")
    require(json.loads((package / names[0]).read_bytes()) == receipt["done"], "done mismatch")
    report = json.loads((package / names[2]).read_bytes())["outcome"]
    require(report["kind"] == "diverges" and report["line"] == data["line"]
            == len(receipt["done"]["trace"].splitlines()), report)
    return identity


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--experimental", action="store_true", required=True)
    parser.add_argument("target", type=Path)
    parser.add_argument("crates", type=Path)
    parser.add_argument("revision")
    parser.add_argument("checker_sha")
    parser.add_argument("digest_sha")
    args = parser.parse_args()
    cli = pinned(args.target / "debug/spock", args.checker_sha)
    digest = pinned(args.target / "digest", args.digest_sha)
    for name in ("SPOCK_DRIVE_SEED", "SPOCK_DRIVE_DUMP"):
        os.environ.pop(name, None)

    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        receipt = capture(root, cli, args.crates, args.revision)
        pending = root / ".sealed.pending"
        package = root / "sealed"
        require(not os.path.lexists(package), "early publication")
        require(check_output([digest, pending]).decode().strip() == receipt["capture"], receipt)
        print("drive=14 adapter=14 pending=yes sealed=no")
        before = inventory(root)
        code, out, err = finalize(root, cli, dict(receipt, capture="0" * 64))
        require(code == 150 and not out and b"wrong capture digest" in err, (code, out, err))
        require(inventory(root) == before, "rejected receipt changed the tree")
        print("bad-digest exit=150 stdout=0 pending=unchanged sealed=no")

        # Identical pending bytes and adapter, separate fresh destinations.
        lost = root / "lost"
        lost.mkdir()
        for item in (pending, root / "replay.py"):
            shutil.copyfile(item, lost / item.name)
        compared = []
        for case, directory in (("open", root), ("closed", lost)):
            code, out, err = finalize(directory, cli, receipt, case == "closed")
            print(f"{case} exit={code} received={len(out)} stderr={err.decode().strip()!r}")
            require(not os.path.lexists(directory / pending.name), "pending remains")
            sealed = directory / package.name
            identity = verify(sealed, digest, cli, args.crates / "spock_trace/tests/drive/cache.spock",
                              receipt)
            # Compare only after checking all raw file hashes, including report.
            manifest = json.loads((sealed / "manifest.json").read_bytes())
            report = json.loads((sealed / "report.json").read_bytes())
            seconds = report.pop("seconds")
            del manifest["files"]["report.json"]
            compared.append((manifest, report))
            if case == "open":
                require((code, out, err) == (0, (identity + "\n").encode(), b""), out)
            else:
                require(code == 101 and b"Broken pipe" in err, (code, err))
            print(f"pending=no sealed=yes verified=3 seconds={seconds} id={identity}")
            published = inventory(directory)
            code, out, err = finalize(directory, cli, receipt)
            require(code == 150 and not out and b"destination already exists" in err, (code, out, err))
            require(inventory(directory) == published, "retry changed evidence")
            print(f"{case} retry=150 stdout=0 unchanged=yes {err.decode().strip()}")
        require(len(compared) == 2 and compared[0] == compared[1],
                "package differences beyond report timing and its digest")


if __name__ == "__main__":
    main()
