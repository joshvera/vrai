"""Experimental #40 evidence checks for two pinned checkouts."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

HEAD_SCALED = "05321db451e185ed02df82d4101aa69b1c90c727da5b269020e965f097bb22ff"
# SHA-256 of the original 20 states in compact, sorted-key CLI JSON and engine Debug.
CLI_TRACE = "25bd82ad9746b248b772d627048769d667c78505236879ac50d27943125d15f7"
ENGINE_TRACE = "5b32ded0b500b2c08bb3e0bbf2e900ed1158de9e38023df4d592f9252caf3879"


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def run_parent(binary: Path, out: Path, source: bytes) -> int:
    # The regression wrapper exits 1 for both the intended violation and CLI errors.
    # Observe the same check directly and retain even signal exits and partial output.
    path = out / "scaled.spock"
    path.write_bytes(source)
    cmd = [binary, "check", path, "--model", "small", "--no-config", "--no-cache",
           "--workers", "1", "--ignore-expect", "--json"]
    with (out / "scaled.json").open("wb") as stdout, (out / "scaled.stderr").open("wb") as stderr:
        status = subprocess.run(cmd, stdout=stdout, stderr=stderr).returncode
    (out / "exit.json").write_text(json.dumps({"cli": status}))
    return status


def check_parent(out: Path, status: int, trace_sha: str = CLI_TRACE) -> None:
    require(status == 12, f"parent CLI exited {status}, expected invariant exit 12")
    red = json.loads((out / "scaled.json").read_bytes())
    require(red["model"] == "small", "wrong parent model")
    require(type(red["distinct"]) is int and red["distinct"] > 0, "invalid parent distinct count")
    require(red["unchecked"] == [], "unchecked parent properties")
    require(red["outcome"] == {"kind": "invariant", "name": "State::linearizable"},
            "wrong parent failure")
    trace = red["trace"]
    require(isinstance(trace, list) and len(trace) == red["depth"] == 20, "wrong parent depth")
    canonical = json.dumps(trace, sort_keys=True, separators=(",", ":")).encode()
    require(hashlib.sha256(canonical).hexdigest() == trace_sha, "different parent CLI witness")


def main(model: Path, diag: Path, out: Path) -> None:
    regression = model / "research/settle40-model"
    sys.path[:0] = [str(regression), str(diag)]
    from regression import inputs
    from diagnose import ARMS, SCALED, collect, digest

    binary = out / "cli/release/spock"
    proxy = out / "proxy/release/examples/diagnose"
    reports = out / "reports"
    parent = reports / "parent"
    head = reports / "head"
    parent.mkdir()
    source = inputs((reports / "parent.spock").read_text())["scaled"].encode()
    require(hashlib.sha256(source).hexdigest() == SCALED, "wrong parent input")
    red = run_parent(binary, parent, source)
    green = subprocess.run(["just", "regression", binary, head], cwd=regression).returncode
    (reports / "head-status.json").write_text(json.dumps({"regression": green}))

    # The diagnostic resolves the original spec path relative to its own checkout.
    # Collect all six reports before deciding whether either revision passed.
    os.chdir(diag)
    passed = {}
    for rev, sha in [("parent", SCALED), ("head", HEAD_SCALED)]:
        path = reports / rev / "scaled.spock"
        require(digest(path) == sha, f"wrong {rev} scaled input")
        arms = reports / f"{rev}-arms"
        arms.mkdir()
        try:
            collect(proxy, arms, path.read_bytes())
            passed[rev] = True
        except SystemExit as error:
            print(rev, error)
            passed[rev] = False

    check_parent(parent, red)
    for arm in ARMS:
        require(digest(reports / "parent-arms" / f"{arm}.trace") == ENGINE_TRACE,
                f"different {arm} parent witness")
    summary = json.loads((reports / "parent-arms/summary.json").read_bytes())
    require(summary["comparison"] == "same observed counterexample", "unresolved parent")
    require(green == 0 and passed == {"parent": False, "head": True}, "head or controls failed")
    cli = json.loads((head / "scaled.json").read_bytes())
    native = json.loads((reports / "head-arms/native.json").read_bytes())
    require(all(cli[k] == native[k] for k in ("distinct", "generated", "depth", "unchecked")),
            "head CLI disagreement")
    print("Parent witness reproduced. Head passed the three ordinary checks and controls.")


if __name__ == "__main__":
    main(*map(Path, sys.argv[1:]))
