"""Experimental probe and publication controls."""

import json
import os
import runpy
import subprocess
import sys
from pathlib import Path
from unittest.mock import patch

from replay import FROZEN, SOURCE, check, rows, verify


def probe(binary: str, scratch: Path, spock: Path, sha: str) -> None:
    tree = scratch / "tree"
    driver = scratch / "target/release" / binary
    pins = rows(SOURCE, "walk-s60", FROZEN)[0]
    verify(driver, sha, spock, tree, pins)
    env = {k: v for k, v in os.environ.items() if not k.startswith("SPOCK_")}
    env["SPOCK_BIN"] = str(spock)
    result = subprocess.run(
        [driver, "--experimental", "probe-control"], cwd=tree, env=env, timeout=60
    )
    verify(driver, sha, spock, tree, pins)
    sys.exit(result.returncode)


def inject(runner: Path, args: list[str]) -> None:
    """Substitute the successful clean checker reply for the last altered reply."""
    run = subprocess.run
    clean = None

    def checker(
        command: list[str | Path], **kwargs: object
    ) -> subprocess.CompletedProcess[bytes]:
        nonlocal clean
        result = run(command, **kwargs)
        if command[1:2] == ["trace"]:
            report = json.loads(result.stdout)
            if report["model"] == "small" and report["states"] == 98:
                if result.returncode == 0 and report["outcome"]["kind"] == "matches":
                    clean = result
                elif (
                    result.returncode == 14 and report["outcome"]["kind"] == "diverges"
                ):
                    check(clean is not None, "missing clean KVS report")
                    print("injected successful KVS reply", file=sys.stderr)
                    return clean
        return result

    sys.argv = [str(runner), *args]
    with patch("subprocess.run", checker):
        runpy.run_path(str(runner), run_name="__main__")


def control(runner: Path, args: list[str]) -> None:
    python = [sys.executable, "-B"]
    clean = subprocess.run([*python, runner, *args], stdout=subprocess.PIPE, check=True)
    count = len(clean.stdout.splitlines())
    print(f"clean exit={clean.returncode} rows={count}")
    check(count == 6, "expected six clean rows")
    failed = subprocess.run(
        [*python, __file__, "inject", runner, *args], capture_output=True
    )
    lines = failed.stderr.decode().splitlines()
    check(
        lines.count("injected successful KVS reply") == 1, f"injection failed: {lines}"
    )
    print(f"injected exit={failed.returncode} rows={len(failed.stdout.splitlines())}")
    check(
        failed.returncode != 0 and not failed.stdout,
        "runner published invalid evidence",
    )
    check(
        lines[-1] == "ValueError: small 200000000: invalid observation control",
        f"unexpected runner failure: {lines}",
    )
    check(
        clean.stdout == Path(__file__).with_name("replay.jsonl").read_bytes(),
        "clean results changed",
    )


if __name__ == "__main__":
    _, mode, script, flag, scratch, spock, sha = sys.argv
    check(flag == "--experimental", "experimental control requires --experimental")
    args = [flag, scratch, spock, sha]
    if mode == "probe":
        probe(script, Path(scratch).resolve(), Path(spock).resolve(), sha)
    elif mode == "inject":
        inject(Path(script), args)
    else:
        check(mode == "control", "unknown mode")
        control(Path(script), args)
