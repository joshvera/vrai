"""Experimental F0024 M1 cache publication probe."""

import argparse
import hashlib
import json
import os
import shutil
import sys
from pathlib import Path
from subprocess import PIPE, Popen, check_output, run
from tempfile import TemporaryDirectory


def require(ok: bool, detail: object) -> None:
    if not ok:
        raise RuntimeError(detail)


SOURCE = Path(__file__).resolve().parents[4] / "review/replay-m1/spock"
REVISION = "25262363550c9493ae3e7e62c82b80d14e227983"
CHECKER_SHA = "5490b050792d6058194ac3f888a16de8796a287e1b6fdc6d3063f10ea9c82edb"
DIGEST_SHA = "223ceb8620b1b3f8e2f6cf5a50f73433aa50c7b23917912a2693b89aa6924a2b"


# Independent M1 build recorded by replay-corruption at 7f73a7b.
RECHECK_SHA = "52887403af395e4d58e6e1e09af141c55d0626567e39d1a129e6e5885a3a9e25"
RECHECK_DIGEST_SHA = "56e42c5763057b1703fb850c68df33d64bd1a09834f19752d430a41c25aa4a2c"


def snapshot() -> None:
    head = check_output(["git", "rev-parse", "HEAD"], cwd=SOURCE, text=True).strip()
    require(head == REVISION, f"unexpected M1 revision {head}")
    dirty = check_output(["git", "status", "--porcelain", "--", "."], cwd=SOURCE)
    require(not dirty, dirty)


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
    require(data["checker"]["binary"] == checker and data["checker"]["revision"] == REVISION,
            data["checker"])
    require((package / names[1]).read_bytes() == model.read_bytes(), "model mismatch")
    require(json.loads((package / names[0]).read_bytes()) == receipt["done"], "done mismatch")
    report = json.loads((package / names[2]).read_bytes())["outcome"]
    require(report["kind"] == "diverges" and report["line"] == data["line"]
            == len(receipt["done"]["trace"].splitlines()), report)
    return identity


def probe(target: Path, checker_sha: str, digest_sha: str) -> None:
    cli = pinned(target / "debug/spock", checker_sha)
    digest = pinned(target / "digest", digest_sha)
    version = check_output([cli, "--version"], text=True).strip()
    short = check_output(["git", "rev-parse", "--short", REVISION], cwd=SOURCE, text=True).strip()
    require(version == f"spock 0.15.0 ({short})", version)
    print(f"{version} checker_sha={checker_sha} digest_sha={digest_sha}", flush=True)
    for name in ("SPOCK_DRIVE_SEED", "SPOCK_DRIVE_DUMP"):
        os.environ.pop(name, None)

    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        receipt = capture(root, cli, SOURCE / "crates", REVISION)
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
            identity = verify(sealed, digest, cli, SOURCE / "crates/spock_trace/tests/drive/cache.spock",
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


def test_provenance() -> None:
    helper = Path(__file__).resolve().with_name("digest.rs")
    wrong = hashlib.sha256(helper.read_bytes()).hexdigest()
    with TemporaryDirectory() as tmp:
        mixed = Path(tmp)
        (mixed / "debug").mkdir()
        (mixed / "debug/spock").symlink_to(helper)
        (mixed / "digest").symlink_to(helper)
        command = [sys.executable, __file__, "--experimental", "--target", mixed]
        for args, env, expected in [
            (command, os.environ, f"SHA-256 {wrong}, expected {CHECKER_SHA}"),
            (["just", f"target={mixed}", f"checker_sha={wrong}", f"digest_sha={wrong}",
              "experimental"], os.environ, "checker_sha"),
            (command, dict(os.environ, GIT_INDEX_FILE=os.devnull), "status"),
        ]:
            result = run(args, env=env, capture_output=True, text=True, timeout=15)
            require(result.returncode != 0 and not result.stdout and expected in result.stderr,
                    (result.returncode, result.stdout, result.stderr))
            print(f"rejected before drive: {expected}")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--experimental", action="store_true", required=True)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--target", type=Path)
    mode.add_argument("--fresh", action="store_true")
    mode.add_argument("--snapshot-only", action="store_true")
    mode.add_argument("--test-provenance", action="store_true")
    mode.add_argument("--recheck", type=Path)
    args = parser.parse_args()
    snapshot()
    if args.test_provenance:
        test_provenance()
    elif args.recheck:
        probe(args.recheck.absolute(), RECHECK_SHA, RECHECK_DIGEST_SHA)
    elif args.fresh:
        with TemporaryDirectory(dir="/private/tmp", prefix="capture-id-loss-") as tmp:
            target = Path(tmp)
            run(["just", "_build", SOURCE, target], cwd=Path(__file__).parent, check=True)
            snapshot()
            checker_sha = hashlib.sha256((target / "debug/spock").read_bytes()).hexdigest()
            digest_sha = hashlib.sha256((target / "digest").read_bytes()).hexdigest()
            probe(target, checker_sha, digest_sha)
    elif not args.snapshot_only:
        probe(args.target.absolute(), CHECKER_SHA, DIGEST_SHA)


if __name__ == "__main__":
    main()
