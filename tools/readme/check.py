#!/usr/bin/env python3
"""Fail when a README code block drifts from its source file or recorded output.

A fenced block preceded by `<!-- readme: source=PATH -->` must appear verbatim, as
contiguous lines, in PATH. A fence indented inside a list item has that indent
removed from its lines first. A block preceded by `<!-- readme: output=ARGS -->` must
appear as contiguous lines in the combined output of `SPOCK ARGS`, run from the
repository root. Trailing whitespace is ignored; nothing else is.
"""

import argparse
import re
import shlex
import subprocess
import sys
from pathlib import Path

MARKER = re.compile(r"^<!-- readme: (source|output)=(.+?) -->$")


def blocks(text: str) -> list[tuple[str, str, list[str], int]]:
    lines = text.splitlines()
    found = []
    i = 0
    while i < len(lines):
        m = MARKER.match(lines[i].strip())
        if not m:
            i += 1
            continue
        start = i + 1
        while start < len(lines) and not lines[start].lstrip().startswith("```"):
            start += 1
        end = start + 1
        while end < len(lines) and not lines[end].lstrip().startswith("```"):
            end += 1
        if end >= len(lines):
            raise SystemExit(f"README:{i + 1}: marker without a closed code block")
        indent = len(lines[start]) - len(lines[start].lstrip())
        body = [l[indent:] if l[:indent].strip() == "" else l for l in lines[start + 1 : end]]
        found.append((m.group(1), m.group(2), body, i + 1))
        i = end + 1
    return found


def contains(haystack: list[str], needle: list[str]) -> bool:
    hay = [l.rstrip() for l in haystack]
    nee = [l.rstrip() for l in needle]
    return any(hay[k : k + len(nee)] == nee for k in range(len(hay) - len(nee) + 1))


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--readme", default="README.md")
    ap.add_argument("--spock", required=True, help="path to the spock binary")
    args = ap.parse_args()
    found = blocks(Path(args.readme).read_text())
    if not found:
        print("readme-check: no marked blocks", file=sys.stderr)
        return 1
    failures = 0
    for kind, target, body, line in found:
        if kind == "source":
            ok = contains(Path(target).read_text().splitlines(), body)
        else:
            run = subprocess.run(
                [args.spock, *shlex.split(target)], capture_output=True, text=True
            )
            ok = contains((run.stdout + run.stderr).splitlines(), body)
        print(f"{'ok  ' if ok else 'DRIFT'} README:{line} {kind}={target}")
        failures += not ok
    print(f"readme-check: {len(found)} blocks, {failures} drifted")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
