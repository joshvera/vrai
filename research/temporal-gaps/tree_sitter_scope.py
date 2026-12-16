"""Compare the research branch's Tree-sitter inputs with pinned Git trees."""

import argparse
import json
import os
import runpy
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

from report_schema import CheckError, require

MERGE_BASE = "4fa98e78bc2a4c14d9b78d8ad7ccc82bb107d9fa"
BEFORE_RENAME = "1efd27fecfa19eaf751472dfaaf3c482c2f868ab"
TEMPLATES = "research/temporal-gaps/templates/"
SUITE = "tree-sitter"


def git(*args: str) -> str:
    return subprocess.check_output(["git", *args], text=True).strip()


def compare(candidate: str, work: Path) -> None:
    # Execute the same filter helper and memo key code for every compared tree.
    gate = subprocess.check_output(["git", "show", f"{MERGE_BASE}:.github/workflows/gate.yml"], text=True)
    for script in ("ci/filters_check.py", "ci/memo.py"):
        data = subprocess.check_output(["git", "show", f"{MERGE_BASE}:{script}"])
        (work / Path(script).name).write_bytes(data)
    filter_check = runpy.run_path(str(work / "filters_check.py"))
    filters = filter_check["parse_filters"](gate)
    memo = runpy.run_path(str(work / "memo.py"))
    scanner = git("show", f"{MERGE_BASE}:spock/editors/tree-sitter-spock/scripts/acceptance.mjs")
    require("**/*.spock" in filters[SUITE] and "entry.name.endsWith('.spock')" in scanner,
            SUITE, "the pinned filter and scanner must select .spock paths")

    objects = git("rev-parse", "--path-format=absolute", "--git-path", "objects")
    repo = work / "audit.git"
    git("init", "--bare", "--quiet", "--initial-branch=audit", str(repo))
    (repo / "objects/info/alternates").write_text(objects + "\n")
    os.environ["GIT_DIR"] = str(repo)

    def observe(revision: str) -> dict:
        git("update-ref", "refs/heads/audit", revision)
        paths = git("ls-tree", "-r", "--name-only", "HEAD", TEMPLATES).splitlines()
        changed = git("diff", "--no-renames", "--name-only", f"{MERGE_BASE}...HEAD").splitlines()
        scan = sorted(path for path in paths if path.endswith(".spock"))
        inputs = sorted(path for row in memo["tree_entries"](SUITE, memo["DEFAULT_EXCLUDED"])
                        if (path := row.partition(b"\t")[2].decode()).startswith(TEMPLATES))
        hits = sorted(path for path in changed if filter_check["covered"](path, filters[SUITE]))
        return {"revision": revision, "templates": paths, "scan": scan, "memo_inputs": inputs,
                "filter_hits": hits, "memo_sha256": memo["suite_key"](SUITE, [])}

    baseline, before, after = (observe(revision) for revision in (MERGE_BASE, BEFORE_RENAME, candidate))
    print(json.dumps({"before": before, "after": after, "merge_base_memo_sha256": baseline["memo_sha256"]}))
    require(len(before["templates"]) == 8 and before["templates"] == before["scan"] ==
            before["memo_inputs"] == before["filter_hits"], SUITE, "expected eight historical template inputs")
    expected = [path + ".in" for path in before["templates"]]
    require(after["templates"] == expected, SUITE, f"expected raw .spock.in paths, got {after['templates']!r}")
    require(not (after["scan"] or after["memo_inputs"] or after["filter_hits"]), SUITE,
            "raw templates remain in Tree-sitter input scope")
    require(after["memo_sha256"] == baseline["memo_sha256"], SUITE, "memo differs from the pre-research tree")
    print("Tree-sitter scope: 8 raw templates, 0 scan candidates, 0 memo inputs, 0 branch filter hits")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("candidate", help="Git revision to resolve and compare")
    candidate = parser.parse_args().candidate
    require(os.environ.get("GIT_NO_REPLACE_OBJECTS") == "1" and sys.flags.optimize == 2,
            SUITE, "use the experimental-tree-sitter-scope recipe")
    revision = git("rev-parse", "--verify", "--end-of-options", f"{candidate}^{{commit}}")
    require(git("merge-base", revision, MERGE_BASE) == MERGE_BASE, SUITE,
            f"expected the pre-research tree {MERGE_BASE} as an ancestor")
    with TemporaryDirectory(prefix="temporal-tree-sitter-", dir="/private/tmp") as directory:
        compare(revision, Path(directory))


if __name__ == "__main__":
    try:
        main()
    except CheckError as error:
        sys.exit(str(error))
