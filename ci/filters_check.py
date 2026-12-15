#!/usr/bin/env python3
"""Check gate.yml's path filters against what each suite's workflow builds.

The gate runs a suite only when a change touches one of the paths its filter lists, so a path
the suite reads but its filter leaves out lets a breaking change skip the suite. This checks the
inputs that can be found mechanically:

  1. the suite's workflow and `.github/workflows/gate.yml` are listed, except for the
     base-sourced spec freeze, whose entire input filter must be `formal/**`;
  2. every local composite action the workflow uses (`uses: ./.github/actions/X`) is listed;
  3. every Lake package under formal/ that the workflow names, and every local package it
     requires (transitively, from its lake-manifest.json), is listed as `formal/<Pkg>/**`
     (or a wider pattern such as `formal/**`).

It cannot see what a script reads at run time; ci/memo.py's skip is keyed on every file, so it
does not depend on these lists.

  filters_check.py [gate.yml]     exit 1 and print each missing path
"""

import fnmatch
import json
import os
import re
import sys

WORKFLOWS = ".github/workflows"


def parse_filters(gate_text):
    """{suite: [pattern]} from the `filters: |` block of dorny/paths-filter."""
    lines = gate_text.splitlines()
    start = next(i for i, line in enumerate(lines) if re.match(r"\s*filters:\s*\|\s*$", line))
    base = None
    filters, current = {}, None
    for line in lines[start + 1:]:
        if not line.strip():
            continue
        indent = len(line) - len(line.lstrip())
        if base is None:
            base = indent
        if indent < base:
            break
        m = re.match(r"\s*([\w-]+):\s*$", line)
        if indent == base and m:
            current = m.group(1)
            filters[current] = []
            continue
        m = re.match(r'\s*-\s*["\']?([^"\']+)["\']?\s*$', line)
        if m and current:
            filters[current].append(m.group(1))
    return filters


def suite_workflows(gate_text):
    """{job: workflow path} for jobs that call a local reusable workflow."""
    out, job = {}, None
    for line in gate_text.splitlines():
        m = re.match(r"  ([\w-]+):\s*$", line)
        if m:
            job = m.group(1)
        m = re.match(r"\s+uses:\s*\./(\.github/workflows/[\w.-]+\.ya?ml)", line)
        if m and job:
            out[job] = m.group(1)
    return out


def covered(path, patterns):
    """Whether a change to `path` (a file, or anything under a directory ending in /) matches."""
    probe = path + "x" if path.endswith("/") else path
    return any(fnmatch.fnmatchcase(probe, p) or p == path for p in patterns)


def lake_deps(pkg, seen=None):
    """pkg and the local packages it requires, transitively (names of formal/ directories)."""
    seen = seen if seen is not None else set()
    if pkg in seen:
        return seen
    seen.add(pkg)
    manifest = os.path.join("formal", pkg, "lake-manifest.json")
    if os.path.exists(manifest):
        for p in json.load(open(manifest)).get("packages", []):
            if p.get("type") == "path":
                target = os.path.normpath(os.path.join("formal", pkg, p["dir"]))
                if target.startswith("formal" + os.sep):
                    lake_deps(target.split(os.sep)[1], seen)
    return seen


def packages_named(text):
    pkgs = set(d for d in os.listdir("formal") if os.path.isdir(os.path.join("formal", d)))
    return {m for m in re.findall(r"formal/([A-Za-z]\w*)", text) if m in pkgs}


def main():
    gate = sys.argv[1] if len(sys.argv) > 1 else os.path.join(WORKFLOWS, "gate.yml")
    text = open(gate).read()
    filters = parse_filters(text)
    if filters.get("spec-freeze") != ["formal/**"]:
        print("spec-freeze: expected exactly formal/** (includes the freeze manifest)")
        return 1
    calls = suite_workflows(text)
    missing = []
    for suite, patterns in sorted(filters.items()):
        wf = calls.get(suite)
        if wf is None:
            missing.append((suite, "(no job calls a local workflow for this filter)"))
            continue
        wf_text = "\n".join(re.sub(r"(^|\s)#.*$", "", line) for line in open(wf).read().splitlines())
        need = set() if suite == "spec-freeze" else {wf, gate}
        need |= {a.rstrip("/") + "/" for a in re.findall(r"uses:\s*\./(\.github/actions/[\w.-]+)", wf_text)}
        for pkg in sorted(packages_named(wf_text)):
            need |= {f"formal/{d}/" for d in lake_deps(pkg)}
        for path in sorted(need):
            if not covered(path, patterns):
                missing.append((suite, path))
    for suite, path in missing:
        print(f"{suite}: filter misses {path}")
    if missing:
        print(f"{len(missing)} missing; add them to the suite's filter in {gate}")
        return 1
    print(f"{len(filters)} filters cover their workflows, actions and Lake packages")
    return 0


if __name__ == "__main__":
    sys.exit(main())
