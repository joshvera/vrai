"""Dry-run the release CLI against fixture responses at the gh boundary."""

import json
import os
from pathlib import Path
import subprocess
import sys

import pytest

SHA = "a" * 40
JOBS = {
    "verdicts": ["verdicts"],
    "spock-oracles": ["build", "tlc-verdicts", "oracles"],
    "lean-full": ["memo", "build"],
    "pipeline": ["memo", "build"],
}


def dry_run(tmp_path: Path, case: str) -> subprocess.CompletedProcess[str]:
    gh = tmp_path / "gh"
    gh.write_text(r"""#!/bin/bash
set -eu
[[ $1 == api && $2 == repos/example/vrai/actions/* ]] || exit 2
path=${2#repos/example/vrai/actions/}
cat "$FIXTURES/${path//\//_}"
""")
    gh.chmod(0o755)
    for number, (workflow, names) in enumerate(JOBS.items(), 1):
        run = dict(id=number, path=f".github/workflows/{workflow}.yml", head_sha=SHA,
                   status="completed", conclusion="success", run_attempt=2)
        jobs = [dict(name=name, conclusion="success") for name in names]
        runs = [run]
        if workflow == "verdicts":
            if case == "missing":
                runs = []
            elif case == "other_sha":
                run["head_sha"] = "b" * 40
            elif case == "quick":
                run["path"] = ".github/workflows/gate.yml"
            elif case in ("failure", "cancelled", "skipped"):
                run["conclusion"] = case
            elif case == "pending":
                run["status"] = "in_progress"
            elif case == "api_error":
                continue
        if workflow == "spock-oracles" and case == "no_oracles":
            jobs.pop()
        if workflow == "lean-full" and case in ("memo_only", "pipeline"):
            jobs[-1]["conclusion"] = "skipped"
        if workflow == "pipeline" and case != "pipeline":
            runs = []
        endpoint = tmp_path / f"workflows_{workflow}.yml_runs?head_sha={SHA}&per_page=1"
        endpoint.write_text(json.dumps({"workflow_runs": runs}))
        endpoint = tmp_path / f"runs_{number}_attempts_2_jobs?per_page=100"
        endpoint.write_text(json.dumps({"jobs": jobs}))

    env = dict(os.environ, GITHUB_REPOSITORY="example/vrai", FIXTURES=str(tmp_path),
               PATH=f"{tmp_path}:{os.environ['PATH']}")
    return subprocess.run([sys.executable, "ci/release_evidence.py", SHA],
                          capture_output=True, text=True, env=env)


@pytest.mark.parametrize("case", ["success", "pipeline"])
def test_release_with_full_evidence(tmp_path, case):
    result = dry_run(tmp_path, case)
    assert result.returncode == 0, result.stdout + result.stderr


@pytest.mark.parametrize("case", ["missing", "failure", "cancelled", "skipped", "pending",
                                  "other_sha", "quick", "memo_only", "no_oracles", "api_error"])
def test_release_fails_closed(tmp_path, case):
    result = dry_run(tmp_path, case)
    assert result.returncode != 0
    if case != "api_error":
        assert f"Missing full release evidence at {SHA}" in result.stderr
