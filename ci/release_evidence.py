"""Require successful standalone workflow runs and real jobs at the release commit."""

import argparse
import json
import os
import re
import subprocess
from urllib.parse import quote


def api(path: str) -> dict:
    endpoint = f"repos/{os.environ['GITHUB_REPOSITORY']}/{path}"
    return json.loads(subprocess.check_output(["gh", "api", endpoint]))


def passed(sha: str, workflow: str, required: set[str]) -> bool:
    runs = api(f"actions/workflows/{workflow}.yml/runs?head_sha={sha}&per_page=1")["workflow_runs"]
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
    jobs = api(f"actions/runs/{run['id']}/attempts/{run['run_attempt']}/jobs?per_page=100")["jobs"]
    successful = {job["name"] for job in jobs if job["conclusion"] == "success"}
    if required - successful:
        print(f"{workflow}: missing successful jobs {sorted(required - successful)}")
        return False
    return True


def tag_object(tag: str, sha: str) -> str:
    subprocess.run(["git", "check-ref-format", f"refs/tags/{tag}"], check=True)
    obj = api(f"git/ref/tags/{quote(tag)}")["object"]
    oid = obj["sha"]
    while obj["type"] == "tag":
        obj = api(f"git/tags/{obj['sha']}")["object"]
    if obj["type"] != "commit" or obj["sha"] != sha:
        raise SystemExit(f"tag {tag} does not point to {sha}")
    return oid


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("sha")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--tag")
    mode.add_argument("--publish", nargs=2, metavar=("TAG", "EXPECTED_OID"))
    args = parser.parse_args()
    sha = args.sha
    if not re.fullmatch("[0-9a-f]{40}", sha):
        parser.error("expected full commit SHA")
    if args.publish:
        tag, oid = args.publish
        if tag_object(tag, sha) != oid:
            raise SystemExit("tag changed since approval request")
    elif args.tag is not None:
        oid = tag_object(args.tag, sha)

    verdicts = passed(sha, "verdicts", {"full verdicts with corpus coverage"})
    oracles = passed(sha, "spock-oracles", {"build", "tlc-verdicts", "oracles"})
    lean = passed(sha, "lean-full", {"build"}) or passed(sha, "pipeline", {"build"})
    if not (verdicts and oracles and lean):
        raise SystemExit(f"Missing full release evidence at {sha}")

    if args.publish:
        if tag_object(tag, sha) != oid:
            raise SystemExit("tag changed during verification")
        subprocess.run(["gh", "api", f"repos/{os.environ['GITHUB_REPOSITORY']}/releases",
                        "--method", "POST", "-f", f"tag_name={tag}", "-f", f"target_commitish={sha}"],
                       check=True)
    elif args.tag is not None:
        with open(os.environ["GITHUB_OUTPUT"], "a") as output:
            print(f"tag_oid={oid}", file=output)


if __name__ == "__main__":
    main()
