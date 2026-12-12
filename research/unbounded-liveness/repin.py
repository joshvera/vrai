#!/usr/bin/env python3
"""Re-pin the plan's line citations into spock's source from the commit it read to another commit.

usage: repin.py OLD NEW DOC.md.. > repin.tsv

The L1 plan (`l1-build.md`, `plan.md`, `liveness-and-lean.md`) cites spock's Rust source as
`file.rs:N` or `file.rs:N-M`, and continues a citation with bare `:N`. A bare `:N` takes the file
last cited in its unit (a table row, else a paragraph; `from` = `carried`); before any citation in
its unit it is `prove.rs` (`from` = `default`), which is what the plan's tables of query sites
mean. For each citation the script finds the file under `spock/crates` (a path suffix; where
several files match, the first crate of PREFER that has one), maps every cited line from OLD to
NEW through the diff of the two blobs, and prints one row:

  doc  file  from  old  new  status  text

`status` is `same` (no line of the range moved), `moved` (the lines are unchanged and at other
numbers), `edited` (a line of the range was changed or removed at NEW), or `unresolved` (no file,
or more than one, ends with the cited path). `text` is the first cited line at OLD, trimmed.
Run from the repository root.
"""
import difflib
import re
import subprocess
import sys

CITE = re.compile(r"`((?:[\w]+/)*[\w]+\.rs):(\d+)(?:-(\d+))?")
BARE = re.compile(r"`:(\d+)(?:-(\d+))?`")


def git(*args):
    return subprocess.run(["git", *args], capture_output=True, text=True, check=True).stdout


def files_at(commit):
    return [p for p in git("ls-tree", "-r", "--name-only", commit, "spock/crates").splitlines() if p.endswith(".rs")]


PREFER = ("spock_smt", "spock_engine", "spock_types", "spock")
DEFAULT_FILE = "prove.rs"


def resolve(suffix, paths):
    hits = [p for p in paths if p.endswith("/" + suffix) and "/src/" in p]
    top = [p for p in hits if p.endswith("/src/" + suffix)]
    hits = top or hits
    if len(hits) > 1:
        for crate in PREFER:
            mine = [p for p in hits if p.startswith(f"spock/crates/{crate}/src/")]
            if mine:
                return mine[0] if len(mine) == 1 else None
    return hits[0] if len(hits) == 1 else None


def line_map(old_text, new_text):
    """old line number (1-based) -> new line number, or None where the line was changed or removed"""
    old, new = old_text.splitlines(), new_text.splitlines()
    out = {}
    for tag, i1, i2, j1, _ in difflib.SequenceMatcher(None, old, new, autojunk=False).get_opcodes():
        for k in range(i1, i2):
            out[k + 1] = j1 + (k - i1) + 1 if tag == "equal" else None
    return out


def units(text):
    """table rows one by one, every other paragraph whole"""
    for para in text.split("\n\n"):
        if para.lstrip().startswith("|"):
            yield from para.splitlines()
        else:
            yield para


def citations(doc):
    """(file suffix, how the file was found, first, last) per citation"""
    for unit in units(open(doc, encoding="utf-8").read()):
        last = None
        tokens = sorted([(m.start(), "named", m) for m in CITE.finditer(unit)] +
                        [(m.start(), "bare", m) for m in BARE.finditer(unit)], key=lambda t: t[0])
        for _, kind, m in tokens:
            if kind == "named":
                last = m.group(1)
                yield last, "named", int(m.group(2)), int(m.group(3) or m.group(2))
            else:
                yield last or DEFAULT_FILE, "carried" if last else "default", int(m.group(1)), int(m.group(2) or m.group(1))


def main():
    old, new, docs = sys.argv[1], sys.argv[2], sys.argv[3:]
    old_paths, new_paths = files_at(old), files_at(new)
    maps, seen = {}, set()
    print("doc\tfile\tfrom\told\tnew\tstatus\ttext")
    for doc in docs:
        for suffix, found, a, b in citations(doc):
            key = (doc.rsplit("/", 1)[-1], suffix, a, b)
            if key in seen:
                continue
            seen.add(key)
            path = resolve(suffix, old_paths)
            if path is None or path not in new_paths:
                print(f"{key[0]}\t{suffix}\t{found}\t{a}-{b}\t\tunresolved\t")
                continue
            if path not in maps:
                ot, nt = git("show", f"{old}:{path}"), git("show", f"{new}:{path}")
                maps[path] = (line_map(ot, nt), ot.splitlines())
            m, lines = maps[path]
            targets = [m.get(k) for k in range(a, b + 1)]
            text = lines[a - 1].strip()[:80] if a <= len(lines) else ""
            if b > len(lines):
                status, span = "out of range", ""
            elif any(t is None for t in targets):
                status, span = "edited", "-".join(str(t) for t in (targets[0], targets[-1]) if t) or ""
            else:
                status = "same" if targets[0] == a else "moved"
                span = str(targets[0]) if a == b else f"{targets[0]}-{targets[-1]}"
            old_span = str(a) if a == b else f"{a}-{b}"
            print(f"{key[0]}\t{path.removeprefix('spock/crates/')}\t{found}\t{old_span}\t{span}\t{status}\t{text}")


if __name__ == "__main__":
    main()
