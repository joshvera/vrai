"""Cold pairs use completed workflow timestamps, including queue and scan."""
from __future__ import annotations

from datetime import datetime
import json
import os
from pathlib import Path
import re
import sys

from evaluation import CANDIDATE, REFERENCE
from schedules import Json, require
from v1 import save
from verify import equal

COLD = {"cargo_home_entries": 0, "candidate_target": False, "reference_target": False,
        "target_override": "", "rustc_wrapper": "", "workspace_wrapper": "",
        "cross_run_cache": False}


def record(arm: str, path: Path) -> None:
    run = os.environ["GITHUB_RUN_ID"]
    control = run if arm == "cold_control" else os.environ["SOURCE_RUN"]
    require(re.fullmatch("[1-9][0-9]*", control) is not None, "cold control run ID required")
    require((control == run) == (arm == "cold_control"), "distinct timing arms")
    equal(os.environ["GITHUB_SHA"], CANDIDATE, "pinned cold candidate")
    cache = {"cargo_home_entries": len(list(Path(os.environ["CARGO_HOME"]).iterdir())),
             "candidate_target": Path("../../spock/target").exists(),
             "reference_target": Path("../../reference/spock/target").exists(),
             "target_override": os.getenv("CARGO_TARGET_DIR", ""),
             "rustc_wrapper": os.getenv("RUSTC_WRAPPER", ""),
             "workspace_wrapper": os.getenv("RUSTC_WORKSPACE_WRAPPER", ""),
             "cross_run_cache": False}
    equal(cache, COLD, "cold start")
    save(path, {"pair_id": "cold-" + control, "run": int(run), "arm": arm, "cache": cache,
                "candidate": CANDIDATE, "controller": os.environ["CONTROLLER"],
                "runner": "ubuntu-24.04", "memory": "12g"})


def completed(folder: Path, arm: str) -> Json:
    # run.json is the completed gh run view metadata alongside the
    # downloaded evidence. The workflow cannot observe its own end time.
    meta = json.loads((folder / "run.json").read_text())
    evidence = json.loads((folder / "cold.json").read_text())
    equal((meta["attempt"], meta["status"], meta["conclusion"]), (1, "completed", "success"), arm)
    equal((evidence["arm"], evidence["run"], evidence["controller"], evidence["candidate"]),
          (arm, meta["databaseId"], meta["headSha"], CANDIDATE), "workflow binding")
    equal((evidence["runner"], evidence["memory"], evidence["cache"]),
          ("ubuntu-24.04", "12g", COLD), "matching environment")
    if arm == "cold_contract":
        actual = json.loads((folder / "v2.json").read_text())
        equal((actual["sha"], actual["normalized_sha256"], actual["baseline"]),
              (CANDIDATE, REFERENCE, CANDIDATE + ":" + REFERENCE), "cold contract")
    else:
        require(not (folder / "v2.json").exists(), "control contains contract")
    start, end = meta["createdAt"], meta["updatedAt"]
    elapsed = (datetime.fromisoformat(end) - datetime.fromisoformat(start)).total_seconds()
    require(elapsed > 0, "positive wall time")
    return dict(evidence, start=start, end=end, wall_seconds=elapsed, url=meta["url"])


def pair(control: Path, contract: Path) -> Json:
    left = completed(control, "cold_control")
    right = completed(contract, "cold_contract")
    expected = f"cold-{left['run']}"
    equal((left["pair_id"], right["pair_id"]), (expected, expected), "shared pair ID")
    equal(left["controller"], right["controller"], "identical controller revision")
    require(left["run"] != right["run"] and
            datetime.fromisoformat(left["end"]) <= datetime.fromisoformat(right["start"]),
            "control must complete before contract")
    delta = right["wall_seconds"] - left["wall_seconds"]
    return {"pair_id": expected, "control": left, "contract": right,
            "delta_seconds": delta, "threshold_seconds": 1200, "passed": delta <= 1200}


if __name__ == "__main__":
    if sys.argv[1] == "record":
        record(sys.argv[2], Path(sys.argv[3]))
    elif sys.argv[1] == "pair":
        result = pair(Path(sys.argv[2]), Path(sys.argv[3]))
        save(Path(sys.argv[4]), result)
        print(json.dumps(result, sort_keys=True))
    else:
        raise ValueError("unknown timing operation")
