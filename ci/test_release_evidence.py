"""Dry-run the release CLI against fixture responses at the gh boundary."""

import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

SHA = "a" * 40
JOBS = {
    "verdicts": ["full verdicts with corpus coverage"],
    "spock-oracles": ["build", "tlc-verdicts", "oracles"],
    "lean-full": ["memo", "build"],
    "pipeline": ["memo", "build"],
}


def dry_run(tmp_path: Path, case: str, *args: str) -> subprocess.CompletedProcess[str]:
    gh = tmp_path / "gh"
    gh.write_text(r"""#!/bin/bash
set -eu
[[ $1 == api ]] || exit 2
case "$2" in
  repos/example/vrai/git/ref/tags/v1)
    if [[ -e "$FIXTURES/read" ]]; then cat "$FIXTURES/second"; else
      touch "$FIXTURES/read"
      cat "$FIXTURES/first"
    fi
    exit ;;
  repos/example/vrai/git/tags/*) cat "$FIXTURES/tag"; exit ;;
  repos/example/vrai/releases) echo "$@" > "$FIXTURES/published"; exit ;;
  repos/example/vrai/actions/*) ;;
  *) exit 2 ;;
esac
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
            elif case == "old_full":
                jobs[0]["name"] = "verdicts"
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

    commit = dict(type="commit", sha=SHA)
    tag = dict(type="tag", sha="c" * 40)
    first = tag if case in ("annotated", "replaced") else commit
    second = first
    if case == "wrong":
        first = dict(type="commit", sha="b" * 40)
    if case == "moved":
        second = dict(type="commit", sha="b" * 40)
    if case == "replaced":
        second = commit
    for name, obj in [("first", first), ("second", second), ("tag", commit)]:
        (tmp_path / name).write_text(json.dumps({"object": obj}))
    env = dict(os.environ, GITHUB_REPOSITORY="example/vrai", FIXTURES=str(tmp_path),
               GITHUB_OUTPUT=str(tmp_path / "output"), PATH=f"{tmp_path}:{os.environ['PATH']}")
    return subprocess.run([sys.executable, "ci/release_evidence.py", SHA, *args],
                          capture_output=True, text=True, env=env)


class ReleaseEvidence(unittest.TestCase):
    def test_release_with_full_evidence(self):
        for case in ("success", "pipeline"):
            with self.subTest(case=case), tempfile.TemporaryDirectory() as tmp:
                result = dry_run(Path(tmp), case)
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_release_fails_closed(self):
        for case in ("missing", "failure", "cancelled", "skipped", "pending", "other_sha",
                     "quick", "old_full", "memo_only", "no_oracles", "api_error"):
            with self.subTest(case=case), tempfile.TemporaryDirectory() as tmp:
                result = dry_run(Path(tmp), case)
                self.assertNotEqual(result.returncode, 0)
                if case != "api_error":
                    self.assertIn(f"Missing full release evidence at {SHA}", result.stderr)

    def test_publication_requires_evidence_and_unchanged_tag(self):
        for case in ("wrong", "moved", "replaced", "missing", "memo_only", "failure"):
            with self.subTest(case=case), tempfile.TemporaryDirectory() as tmp:
                path = Path(tmp)
                oid = "c" * 40 if case == "replaced" else SHA
                result = dry_run(path, case, "--publish", "v1", oid)
                self.assertNotEqual(result.returncode, 0)
                self.assertFalse((path / "published").exists())
                self.assertIn("tag" if case in ("wrong", "moved", "replaced") else "Missing full", result.stderr)

    def test_preflight_pins_the_tag_object_without_publishing(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp)
            result = dry_run(path, "annotated", "--tag", "v1")
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertFalse((path / "published").exists())
            self.assertTrue((path / "output").exists())
            self.assertEqual((path / "output").read_text().strip(), "tag_oid=" + "c" * 40)

    def test_publish_lightweight_and_annotated_tags(self):
        for case, oid in [("success", SHA), ("annotated", "c" * 40)]:
            with self.subTest(case=case), tempfile.TemporaryDirectory() as tmp:
                path = Path(tmp)
                result = dry_run(path, case, "--publish", "v1", oid)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertTrue((path / "published").exists())
                request = (path / "published").read_text()
                self.assertIn("tag_name=v1", request)
                self.assertIn("target_commitish=" + SHA, request)
