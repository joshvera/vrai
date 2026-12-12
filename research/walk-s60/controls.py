"""Experimental S60 recipe controls, including comparisons with detached runners."""

import argparse
import json
import os
import shutil
import subprocess
import tempfile
from pathlib import Path

import s60

HERE = Path(__file__).resolve().parent
BASE = "caff28afb029ed9370a2e0c3029b7d782eb1180b"
REVIEWED = "3b1c2b553639601d6a0845545310564b5f83f9ba"
PAXOS = ["State::phase1a", "State::phase1b", "State::phase2a", "State::phase2b"]


def require(ok: bool, message: str) -> None:
    if not ok:
        raise SystemExit(message)


def git(repo: Path, *args: str) -> bytes:
    return subprocess.check_output(["git", "--no-replace-objects", "-C", repo, *args])


def checkout(repo: Path, dest: Path, revision: str) -> Path:
    git(repo, "clone", "-q", "--shared", "--no-checkout", ".", str(dest))
    git(dest, "checkout", "-q", "--detach", revision)
    return dest


def legacy(root: Path, repo: Path, binary: Path, pin: str) -> list[str]:
    # Exercise the pinned launcher's exact subprocess boundary without building xtask.
    launcher = git(repo, "show", f"{pin}:crates/xtask/src/eval.rs")
    require(
        b'.args(["check", "--json", "--model", &walk, "--cover", "actions"])'
        in launcher,
        "legacy launcher changed",
    )
    spec = "specs/paxos/paxos.spock"
    for name in ("paxos", "voting", "consensus"):
        path = f"specs/paxos/{name}.spock"
        (root / path).parent.mkdir(parents=True, exist_ok=True)
        (root / path).write_bytes(git(repo, "show", f"{pin}:{path}"))
    result = subprocess.run(
        [
            binary,
            "check",
            "--json",
            "--model",
            "three_ballots",
            "--cover",
            "actions",
            root / spec,
        ],
        cwd=root,
        capture_output=True,
    )
    print(
        f"legacy exit {result.returncode}, {len(result.stdout)} stdout bytes",
        flush=True,
    )
    if result.returncode:
        require(
            result.returncode == 2
            and b"invalid value 'actions' for '--cover" in result.stderr,
            result.stderr.decode(),
        )
        print(result.stderr.decode(), flush=True)
        return []
    return [a["action"] for a in json.loads(result.stdout)["coverage"]["actions"]]


def replacement(repo: Path, dest: Path, pin: str) -> Path:
    clone = checkout(repo, dest, pin)
    path = clone / s60.SAMPLER
    with path.open("ab") as stream:
        stream.write(b"\n// S60 replacement control\n")
    git(clone, "add", s60.SAMPLER)
    tree = git(clone, "write-tree").decode().strip()
    commit = git(
        clone,
        "-c",
        "user.name=Control",
        "-c",
        "user.email=test@example.invalid",
        "commit-tree",
        tree,
        "-m",
        "replace sampler",
    )
    git(clone, "replace", pin, commit.decode().strip())
    visible = subprocess.check_output(
        ["git", "-C", clone, "show", f"{pin}:{s60.SAMPLER}"]
    )
    require(visible == path.read_bytes(), "replacement not active")
    print("replacement SHA-256", s60.digest(visible), flush=True)
    return clone


def omit_zero(runner: Path, work: Path) -> Path:
    # Change only the argv sent to Spock in a disposable copy of the runner.
    copy = work / "omit/walk-s60"
    shutil.copytree(runner, copy)
    (copy.parent / "walk-dispatch").mkdir()
    shutil.copy2(
        runner.parent / "walk-dispatch/walks.jsonl", copy.parent / "walk-dispatch"
    )
    script = copy / "s60.py"
    source = script.read_text()
    boundary = (
        "            result = json.loads(\n                subprocess.check_output(cmd,"
    )
    require(source.count(boundary) == 1, "walk command boundary changed")
    injection = """            if command == "walk":
                i = cmd.index("State::phase1a=0")
                if cmd[i-1] != "--weight":
                    raise ValueError("expected weight flag")
                del cmd[i-1:i+1]
"""
    script.write_text(source.replace(boundary, injection + boundary))
    return copy


def control(args: argparse.Namespace, work: Path) -> None:
    repo = args.repo.resolve()
    scratch = args.scratch.resolve()
    runner = HERE
    if args.revision != ".":
        root = checkout(HERE.parents[1], work / "vrai", args.revision)
        runner = root / "research/walk-s60"
    evidence = (runner.parent / "walk-dispatch/walks.jsonl").read_bytes()
    require(s60.digest(evidence) == s60.DISPATCH_SHA, "wrong dispatch evidence")
    pins = json.loads(evidence.splitlines()[0])
    pin = pins["testbed"]
    binary = s60.verify_release(scratch, pins)
    env = os.environ.copy()
    expected_error = None
    if args.revision == BASE:
        require(args.case == "inventory", "base only supports inventory")
        names = legacy(root, repo, binary, pin)
    else:
        if args.case == "replacement":
            repo = replacement(repo, work / "testbed", pin)
        elif args.case == "omit-zero":
            runner = omit_zero(runner, work)
            expected_error = "missing State::phase1a=0"
        elif args.case == "digest":
            # Corrupt the returned bytes independently of Git replacement handling.
            real_git = shutil.which("git")
            require(real_git is not None, "missing git")
            (work / "git").write_text(f"""#!/bin/sh
"{real_git}" "$@" || exit 1
case "$*" in *:{s60.SAMPLER}) echo '// altered' ;; esac
""")
            (work / "rustc").write_text('#!/bin/sh\ntouch "$MARKER"\nexit 42\n')
            for tool in ("git", "rustc"):
                (work / tool).chmod(0o755)
            env.update(PATH=f"{work}:{env['PATH']}", MARKER=str(work / "compiled"))
            expected_error = "sampler digest mismatch"

        result = subprocess.run(
            ["just", "capture", scratch, "--experimental", repo],
            cwd=runner,
            env=env,
            capture_output=True,
        )
        print(
            f"capture exit {result.returncode}, {len(result.stdout)} stdout bytes",
            flush=True,
        )
        if expected_error:
            require(
                result.returncode == 1
                and not result.stdout
                and expected_error in result.stderr.decode()
                and not (work / "compiled").exists(),
                result.stderr.decode(),
            )
            print(expected_error)
            return
        require(result.returncode == 0, result.stderr.decode())
        header, paxos, *_ = map(json.loads, result.stdout.splitlines())
        if args.case == "replacement":
            require(
                result.stdout == (HERE / "walks.jsonl").read_bytes(),
                f"capture changed, sampler SHA-256 {header['sampler_sha256']}",
            )
        require(paxos["target"] == "paxos", "missing Paxos header")
        names = paxos["actions"]
    require(names == PAXOS, f"expected {PAXOS}, got {names}")
    print(names)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument(
        "--experimental",
        required=True,
        action="store_true",
        help="run one experimental recipe control",
    )
    parser.add_argument("scratch", type=Path)
    parser.add_argument(
        "case", choices=["inventory", "replacement", "digest", "omit-zero"]
    )
    parser.add_argument("revision", choices=[".", BASE, REVIEWED])
    parser.add_argument("repo", type=Path)
    with tempfile.TemporaryDirectory() as tmp:
        control(parser.parse_args(), Path(tmp))
