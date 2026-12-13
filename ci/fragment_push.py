"""Wait for the lane push that built this PR head, including the actual recipe step."""

import os
import time
from urllib.parse import urlencode

from release_evidence import api

WORKFLOW = ".github/workflows/fragment.yml"
STEP = "Check complete experimental fragment"


def passed(repo: str, branch: str, sha: str) -> bool | None:
    # List by commit, not workflow filename: the workflow need not be on main yet.
    query = urlencode(dict(event="push", branch=branch, head_sha=sha, per_page=100))
    page = api(f"actions/runs?{query}")
    if page["total_count"] > len(page["workflow_runs"]):
        raise SystemExit("incomplete push run list")
    runs = [run for run in page["workflow_runs"] if run["path"] == WORKFLOW]
    if not runs:
        return None
    run = max(runs, key=lambda r: r["run_number"])
    if (run["event"] != "push" or run["head_repository"]["full_name"] != repo
            or run["head_branch"] != branch or run["head_sha"] != sha):
        raise SystemExit("wrong fragment push identity")
    if run["status"] != "completed":
        return False

    attempt = f'{run["id"]}/attempts/{run["run_attempt"]}'
    print(f'{WORKFLOW} at {sha}, run {attempt}: {run["conclusion"]}')
    if run["conclusion"] != "success":
        raise SystemExit("fragment push did not pass")
    jobs = api(f"actions/runs/{attempt}/jobs?per_page=100")["jobs"]
    builds = [job for job in jobs if job["name"] == "build"]
    if len(builds) != 1 or builds[0]["head_sha"] != sha or builds[0]["conclusion"] != "success":
        raise SystemExit("missing successful fragment build at this head")
    steps = [step["conclusion"] for step in builds[0]["steps"] if step["name"] == STEP]
    if steps != ["success"]:
        raise SystemExit("missing successful complete fragment step")
    return True


if __name__ == "__main__":
    repo = os.environ["GITHUB_REPOSITORY"]
    branch = os.environ["GITHUB_HEAD_REF"]
    sha = os.environ["SOURCE"]
    print(f"Waiting for {repo} {branch} at {sha}", flush=True)
    # Push and pull_request events can arrive in either order. The hosted
    # verifier has a hard timeout just beyond the build's 180 minute limit.
    startup = time.monotonic() + 180
    while (status := passed(repo, branch, sha)) is not True:
        if status is None and time.monotonic() >= startup:
            raise SystemExit("missing fragment push run for this head")
        time.sleep(30)
