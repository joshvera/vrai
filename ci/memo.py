#!/usr/bin/env python3
"""Skip a CI suite when the same inputs already passed it.

A suite's key is a SHA-256 over the suite's name, the runner's OS and architecture, and every
file of the checked-out commit (path, mode, blob hash from `git ls-tree`) except the excluded
paths. A passing run records the key as an Actions artifact named `memo-<suite>-<key>`; a later
run with the same key finds it through the REST API and skips the suite.

Sound up to its declared inputs: a check is skipped only when every file it can read from the
repository is byte-identical to a run that passed. Workflow files are inputs too, so pinned
external refs (elan toolchain, rustup version, checked-out repos) and the steps themselves are
covered. Excluding a path the suite does read is the one way to skip wrongly, so exclusions name
only what that suite cannot reach. Tree-sitter scans .spock files even under docs, paper
and research.

Only markers recorded by runs whose head is this repository count. A fork's pull request runs
its own copy of the workflows and could upload any artifact name; its markers are ignored.

  memo.py lookup --suite S [--suite T ...] [--exclude P ...]
      writes `<suite>-key` and `<suite>-hit` (true/false) to $GITHUB_OUTPUT for each suite
      (also `key` and `hit` when there is one suite), and prints where each hit was recorded.
  memo.py key --suite S [--exclude P ...]
      prints the key.

Needs GITHUB_REPOSITORY and a token with actions: read in GH_TOKEN for lookups.
No dependencies beyond Python 3 and git.
"""

import argparse
import hashlib
import json
import os
import subprocess
import sys
import urllib.parse
import urllib.request

# Root paths only. A path left out of this list only costs a rerun.
DEFAULT_EXCLUDED = ("docs", "paper", "research", "README.md", "REVIEW.md", "NOTICE.md", "LICENSE")


def excluded(path, prefixes):
    return any(path == p or path.startswith(p + "/") for p in prefixes)


def tree_entries(suite, prefixes):
    out = subprocess.run(
        ["git", "ls-tree", "-r", "--full-tree", "-z", "HEAD"],
        check=True, capture_output=True,
    ).stdout
    for entry in out.split(b"\0"):
        if not entry:
            continue
        _, path = entry.split(b"\t", 1)
        # acceptance.mjs --root . checks every .spock file in the checkout.
        grammar_input = suite == "tree-sitter" and path.endswith(b".spock")
        if grammar_input or not excluded(path.decode(), prefixes):
            yield entry


def suite_key(suite, extra_excludes):
    prefixes = tuple(p.rstrip("/") for p in DEFAULT_EXCLUDED + tuple(extra_excludes))
    h = hashlib.sha256()
    h.update(b"memo v1\0")
    h.update(suite.encode() + b"\0")
    h.update(os.environ.get("RUNNER_OS", "local").encode() + b"\0")
    h.update(os.environ.get("RUNNER_ARCH", "local").encode() + b"\0")
    for p in sorted(prefixes):
        h.update(b"exclude " + p.encode() + b"\0")
    for entry in tree_entries(suite, prefixes):
        h.update(entry + b"\0")
    return h.hexdigest()


def artifact_name(suite, key):
    return f"memo-{suite}-{key}"


def recorded_by(name):
    """The run that recorded a trusted, unexpired marker with this name, or None."""
    repo = os.environ["GITHUB_REPOSITORY"]
    api = os.environ.get("GITHUB_API_URL", "https://api.github.com")
    url = f"{api}/repos/{repo}/actions/artifacts?per_page=100&name={urllib.parse.quote(name)}"
    req = urllib.request.Request(url, headers={
        "Accept": "application/vnd.github+json",
        "Authorization": f"Bearer {os.environ['GH_TOKEN']}",
        "X-GitHub-Api-Version": "2022-11-28",
    })
    with urllib.request.urlopen(req, timeout=30) as resp:
        artifacts = json.load(resp).get("artifacts", [])
    for a in artifacts:
        run = a.get("workflow_run") or {}
        if a.get("expired") or a.get("name") != name:
            continue
        if run.get("head_repository_id") != run.get("repository_id"):
            continue  # a fork's run: untrusted
        return run
    return None


def lookup(suites, extra_excludes):
    outputs = []
    for suite in suites:
        key = suite_key(suite, extra_excludes)
        try:
            run = recorded_by(artifact_name(suite, key))
        except Exception as e:  # an API failure only costs a run
            print(f"{suite}: lookup failed ({e}); running it")
            run = None
        hit = run is not None
        if hit:
            print(f"{suite}: skipped, these inputs passed in run {run.get('id')} "
                  f"({run.get('head_branch')} {run.get('head_sha', '')[:12]})")
        else:
            print(f"{suite}: no passing run with key {key[:16]}; running it")
        outputs.append((f"{suite}-key", key))
        outputs.append((f"{suite}-hit", "true" if hit else "false"))
        if len(suites) == 1:
            outputs.append(("key", key))
            outputs.append(("hit", "true" if hit else "false"))
            outputs.append(("artifact", artifact_name(suite, key)))
    target = os.environ.get("GITHUB_OUTPUT")
    if target:
        with open(target, "a") as f:
            for k, v in outputs:
                f.write(f"{k}={v}\n")
    else:
        for k, v in outputs:
            print(f"{k}={v}")


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("command", choices=["lookup", "key"])
    ap.add_argument("--suite", action="append", required=True)
    ap.add_argument("--exclude", action="append", default=[])
    args = ap.parse_args()
    if args.command == "key":
        for s in args.suite:
            print(suite_key(s, args.exclude))
    else:
        lookup(args.suite, args.exclude)


if __name__ == "__main__":
    sys.exit(main())
