"""Publish only fixed stage names, validated measurements and checked axiom sets."""
import json
import os
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from gate import ANCHOR, AUDIT, HEAD, LOCK, NEW, OLD, PARENT, PINS, SOURCE, ALLOWED, digest, require
from hosted import MODES, PARENT_STOPS, lake_commands
from runner import RELEASE
from limits import MAX_BYTES

STAGES = ("parent-lean", "parent", "parent-matrix", "parent-lake-lean", "prerequisites",
          "candidate-lean", "candidate", "candidate-matrix", "candidate-lake-lean", "exact")
ROOTS = {"parent": OLD, "candidate": OLD + NEW, "exact": NEW}


def record(path):
    require(path.resolve(strict=True) == path and path.is_file(), "expected regular evidence")
    with path.open("rb") as f:
        data = f.read(262145)
    require(len(data) <= 262144, "oversize record")
    obj = json.loads(data)
    require(type(obj) is dict, "expected an evidence object")
    return obj, digest(data)


def rows(data, names):
    require(type(data) is dict and set(data) == set(names), "wrong audit inventory")
    for deps in data.values():
        require(type(deps) is list and deps == sorted(set(deps)) and set(deps) <= ALLOWED,
                "unexpected dependencies")
    return {name: data[name] for name in names}


def summary(work, success, mode):
    lake = lake_commands(mode)
    result = {"status": "failed", "mode": mode, "preflight": {}, "commands": {}, "rows": {}}
    checks = work/"checks"
    result["started"] = [name for name in ("limits-ok", "prepare-parent", "prepare-candidate",
                                           "controls-ok", "release")
                         if (work/name).is_file()]
    for tag, tree in (("parent", PARENT), ("candidate", HEAD)):
        path = checks/(tag+"-preflight.json")
        if path.exists():
            data, fingerprint = record(path)
            require(data["mode"] == mode and data["subject"] == tree and data["stage"] == tag and data["manifest"] == LOCK
                    and data["source"] == SOURCE[tree] and data["git"] == PINS["git"]
                    and data["audit"] == AUDIT and re.fullmatch("[0-9a-f]{40}", data["compiler"]),
                    "misbound preflight")
            result["preflight"][tag] = {"tree": tree, "compiler": data["compiler"],
                                        "sha256": fingerprint, "lock": LOCK}
    for tag in STAGES:
        path = checks/(tag+".json")
        if path.exists():
            data, _ = record(path)
            if tag in lake:
                require(data["command"] == list(lake[tag]), "unexpected Lake command")
            code = data["exit"]
            require(type(code) is int and -255 <= code <= 255 and
                    re.fullmatch("[0-9a-f]{64}", data["sha256"]), "invalid command record")
            result["commands"][tag] = {"exit": code, "log_sha256": data["sha256"]}
    stop = checks/"parent-stop.json"
    if stop.exists():
        data, _ = record(stop)
        commands = result["commands"]
        code = data["check"]
        require(not success and set(result["preflight"]) == {"parent"}
                and set(commands) == set(STAGES[:3]) and all(c["exit"] == 0 for c in commands.values())
                and type(code) is str and code in PARENT_STOPS
                and data == {"check": code, "build": commands["parent"]["log_sha256"]},
                "invalid parent stop")
        result["parent_stop"] = code
    if success:
        require(len(result["started"]) == 5, "missing stage marker")
        final, _ = record(work/"complete.json")
        receipt, fingerprint = record(checks/"verified.json")
        require(final == {"receipt": fingerprint, "release": RELEASE, "mode": mode}
                and receipt["mode"] == mode
                and (receipt["parent"], receipt["candidate"], receipt["audit"]) == (PARENT, HEAD, AUDIT),
                "missing receipt binding")
        stages = receipt["stages"]
        for tag in ("parent", "candidate"):
            pre = result["preflight"][tag]
            require(pre["sha256"] == stages[tag+"-preflight"] and pre["compiler"] == stages["compiler"]
                    and stages[tag+"-pins"] == PINS["git"], "preflight drift")
        for tag in STAGES:
            if tag in lake:
                require(stages[tag]["command"] == list(lake[tag]), "unexpected receipt command")
            require(stages[tag]["exit"] == 0 and result["commands"][tag] ==
                    {"exit": 0, "log_sha256": stages[tag]["sha256"]}, "failed or missing stage")
        # Only publish rows from the same bytes checked against the receipt.
        proof = result["rows"]
        for tag, names in ROOTS.items():
            data, row_sha = record(checks/(tag+"-rows.json"))
            require(row_sha == stages[tag+"-rows"], "audit row drift")
            proof[tag] = rows(data, names)
        require(proof["parent"] == rows({n: proof["candidate"][n] for n in OLD}, OLD)
                and proof["exact"] == rows({n: proof["candidate"][n] for n in NEW}, NEW),
                "changed axiom sets")
        result.update(status="verified", anchor=ANCHOR, release=RELEASE, audit=AUDIT,
                      receipt=fingerprint, memory_max=MAX_BYTES, swap_max=0)
    return result


def main():
    dest = Path(os.environ["RUNNER_TEMP"]).resolve(strict=True)
    name = "veil-v2-" + os.environ["GITHUB_RUN_ID"] + "-" + os.environ["GITHUB_RUN_ATTEMPT"]
    require(re.fullmatch(r"veil-v2-[0-9]+-[0-9]+", name), "run identity")
    mode = os.environ.get("VEIL_MODE")
    try:
        result = summary(dest/name, os.environ["OUTCOME"] == "success", mode)
    except (OSError, ValueError, KeyError, TypeError, RuntimeError, RecursionError):
        result = {"status": "invalid evidence", "mode": mode if mode in MODES else "invalid"}
    with (dest/(name+".json")).open("x") as f:
        json.dump(result, f, sort_keys=True, indent=2)
        f.write("\n")
    if result["status"] != "verified":
        raise SystemExit(1)


if __name__ == "__main__":
    main()
