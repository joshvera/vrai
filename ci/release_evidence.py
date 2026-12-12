"""Require successful standalone workflow runs and real jobs at the release commit."""

import json
import os
import subprocess
import sys


def api(path: str) -> dict:
    endpoint = f"repos/{os.environ['GITHUB_REPOSITORY']}/actions/{path}"
    return json.loads(subprocess.check_output(["gh", "api", endpoint]))


def passed(sha: str, workflow: str, required: set[str]) -> bool:
    runs = api(f"workflows/{workflow}.yml/runs?head_sha={sha}&per_page=1")["workflow_runs"]
    if not runs:
        print(f"{workflow}: no run at {sha}")
        return False

    # Use the latest run, including pending and cancelled attempts. The standalone
    # verdicts workflow always runs FULL. Gate's reusable quick job cannot qualify.
    run = runs[0]
    print(f"{workflow}: run {run['id']} at {run['head_sha']} ({run['conclusion']})")
    if (run["head_sha"] != sha or run["path"] != f".github/workflows/{workflow}.yml"
            or run["status"] != "completed" or run["conclusion"] != "success"):
        return False

    # A memo hit can leave a successful workflow with a skipped build.
    jobs = api(f"runs/{run['id']}/attempts/{run['run_attempt']}/jobs?per_page=100")["jobs"]
    successful = {job["name"] for job in jobs if job["conclusion"] == "success"}
    if required - successful:
        print(f"{workflow}: missing successful jobs {sorted(required - successful)}")
        return False
    return True


def main(sha: str) -> None:
    verdicts = passed(sha, "verdicts", {"verdicts"})
    oracles = passed(sha, "spock-oracles", {"build", "tlc-verdicts", "oracles"})
    lean = passed(sha, "lean-full", {"build"}) or passed(sha, "pipeline", {"build"})
    if not (verdicts and oracles and lean):
        sys.exit(f"Missing full release evidence at {sha}")


if __name__ == "__main__":
    main(sys.argv[1])
