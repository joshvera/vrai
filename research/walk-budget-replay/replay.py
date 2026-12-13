"""Experimental clean replay of the reviewed 600-transition cells for #200."""

import argparse
import json
import os
from pathlib import Path
import subprocess
import sys

import dw
from dw import Rejected, encode, jsonl, require, same, sha256

BUDGET = "004520c9690ed3dc6058f33028cdbeebfff25d11"
DW = "ad637c42b3a990aaa49e5b56bcd29e2418ebe2b5"
SWARM = "c51bdf4689ee02e15549f2e03908f0e540c6ce35"
PANEL = [(target, model, start, policy) for target, model, _ in dw.MODELS
         for start in dw.SEEDS for policy in ("D60", "W60", "S60")]


def blob(revision: str, path: str) -> bytes:
    return subprocess.check_output(["git", "--no-replace-objects", "show",
                                    f"{revision}:research/{path}"])


def panel(raw: bytes) -> list[dict]:
    cells = list(map(json.loads, raw.splitlines()))
    keys = [(c["target"], c["model"], c["start"], c["policy"]) for c in cells]
    require(len(cells) == 18 and same(keys, PANEL), "inventory", cells=len(cells))
    for cell in cells:
        remaining = 600
        for index, walk in enumerate(cell["walks"]):
            seed = cell["start"] + index
            steps = min(walk["draw"], remaining)
            taken = len(walk["inputs"])
            stop = "limit" if taken == steps else "no_moves"
            require(index < 999 and 0 < taken <= steps
                    and same([walk["seed"], walk["steps"], walk["taken"], walk["stopped"]],
                             [seed, steps, taken, stop]), "walk-boundary", seed=seed)
            remaining -= taken
        require(remaining == 0, "budget", model=cell["model"], start=cell["start"],
                policy=cell["policy"], taken=600 - remaining)
    require(sha256(raw) == blob(BUDGET, "walk-budget/capture.sha256").decode().strip(),
            "panel-digest")
    return cells


def anchors() -> dict:
    expected = {}
    for revision, directory in [(DW, "walk-replay-dw"), (SWARM, "walk-clean-replay")]:
        for row in map(json.loads, blob(revision, f"{directory}/replay.jsonl").splitlines()):
            key = row["model"], row["seed"], row.get("policy", "S60")
            require(key not in expected, "duplicate-anchor")
            expected[key] = row
    require(len(expected) == 18, "anchor-count")
    return expected


def check_first(result: dict, anchor: dict) -> None:
    if result["policy"] == "S60":
        # The S60 recording predates per-frame probe digests.
        result = {**{k: result[k] for k in ("model", "seed", "taken", "inputs_sha256",
                                             "matched_including_reset", "trace_sha256")},
                  "reset": "ok", "altered_exit": result["corruption"]["exit"],
                  "diverged_line": result["corruption"]["line"]}
    require(same(result, anchor), "first-walk")


def summarize(cell: dict, results: list[dict], width: int) -> dict:
    lengths = [r["taken"] for r in results]
    matched = sum(r["matched_including_reset"] for r in results)
    probes = {k: sum(r["probes"][k] for r in results) for k in ("took", "refused")}
    require(same(lengths, [len(w["inputs"]) for w in cell["walks"]])
            and sum(lengths) == 600 and matched == 600 + len(lengths)
            and sum(probes.values()) == width * matched, "replay-accounting")
    return {
        **{k: cell[k] for k in ("target", "model", "start", "policy")},
        "lengths": lengths, "taken": sum(lengths), "resets": len(lengths),
        "matched_including_resets": matched, "reset_sha256": results[0]["reset_sha256"],
        "probes": {"domain": width, **probes}, "cell_sha256": sha256(encode(cell)),
        "walk_reports_sha256": sha256(jsonl(results)),
    }


def replay(scratch: Path, spock: Path, adapter_sha: str, cells: list[dict]) -> list[dict]:
    adapter = scratch / "target/release/walk-replay-dw"
    tree = scratch / "tree"
    frozen = blob(dw.DISPATCH, "walk-dispatch/walks.jsonl")
    require(sha256(frozen) == dw.FROZEN_SHA256, "dispatch-digest")
    pins, *dispatch = map(json.loads, frozen.splitlines())
    files = {tree / path: digest for row in dispatch for path, digest in row.get("files", {}).items()}
    files.update({adapter: adapter_sha, spock: pins["binary_sha256"]})

    def verify() -> None:
        for path, digest in files.items():
            require(sha256(path.read_bytes()) == digest, "file-digest", path=str(path))

    env = {k: v for k, v in os.environ.items() if not k.startswith(("SPOCK_", "HARNESS_"))}
    env["SPOCK_BIN"] = str(spock)

    def run(command: dw.Command, data: bytes) -> subprocess.CompletedProcess[bytes]:
        return subprocess.run(command, input=data, cwd=tree, env=env,
                              stdout=subprocess.PIPE, timeout=300)

    verify()
    expected = anchors()
    widths = {model: width for _, model, width in dw.MODELS}
    resets = {}
    rows = []
    for cell in cells:
        target, model, policy = cell["target"], cell["model"], cell["policy"]
        command = [spock, "trace", f"specs/{target}/{target}.spock",
                   "--model", model, "--require-all-fields"]
        results = []
        for walk in cell["walks"]:
            plan = dict(walk, model=model, policy=policy, inputs_sha256=sha256(encode(walk["inputs"])))
            try:
                result = dw.check_walk(plan, command, run, adapter, target, widths[model])
                if not results:
                    check_first(result, expected.pop((model, cell["start"], policy)))
                reset = result["reset_sha256"]
                require(resets.setdefault(model, reset) == reset, "reset-drift")
                results.append(result)
            except Rejected as err:
                err.report.update(model=model, policy=policy, seed=walk["seed"])
                raise
        rows.append(summarize(cell, results, widths[model]))
        print(model, cell["start"], policy, len(results), rows[-1]["taken"], file=sys.stderr, flush=True)
    require(not expected and len(rows) == 18, "incomplete-replay")
    verify()
    return rows


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--experimental", required=True, action="store_true",
                        help="enable experimental budget replay")
    parser.add_argument("scratch", type=Path)
    parser.add_argument("spock", type=Path)
    parser.add_argument("adapter_sha")
    parser.add_argument("panel", type=Path)
    args = parser.parse_args()
    try:
        rows = replay(args.scratch.resolve(), args.spock.resolve(), args.adapter_sha,
                      panel(args.panel.read_bytes()))
    except Rejected as err:
        print(encode(err.report).decode(), file=sys.stderr)
        return 1
    sys.stdout.buffer.write(jsonl(rows))
    return 0


if __name__ == "__main__":
    sys.exit(main())
