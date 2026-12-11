#!/usr/bin/env python3
"""Keep the human review of vrai's headline claims honest.

`docs/review/items.toml` names the declarations each headline claim rests on (Lean
definitions and theorem statements, `.spock` specs). `REVIEW.md` records who read them, at
which commit, and the verdict. This tool:

  render  fills each `<!-- item: ID -->` block of the packet with the declaration's exact text
  check   fails if a packet block no longer matches the code, or if a declaration under a
          signed-off claim changed since the commit it was signed at (the sign-off is stale)

A theorem is compared up to its `:=`: the kernel checks the proof, the reviewer reads the
statement. Definitions, structures and specs are compared whole.
"""
from __future__ import annotations

import argparse
import re
import subprocess
import sys
import tomllib
from dataclasses import dataclass
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
ITEMS = ROOT / "docs/review/items.toml"
PACKET = ROOT / "docs/review/headline-claims.md"
REVIEW = ROOT / "REVIEW.md"
REPOS = {"vrai": "joshvera/vrai", "testbed": "joshvera/conformance-testbed"}

LEAN_KW = r"(?:theorem|lemma|def|abbrev|structure|inductive|class|instance)"
LEAN_MODS = r"(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|partial)\s+)*"


@dataclass(frozen=True)
class Item:
    id: str
    repo: str
    file: str
    decl: str | None = None
    rev: str | None = None


@dataclass(frozen=True)
class Excerpt:
    text: str
    first: int  # 1-based line numbers
    last: int


class Missing(Exception):
    pass


def git(repo: Path, *args: str) -> str:
    return subprocess.run(["git", "-C", str(repo), *args], check=True, capture_output=True,
                          text=True).stdout


def source(item: Item, roots: dict[str, Path | None], rev: str | None) -> str:
    root = roots.get(item.repo)
    if root is None:
        raise Missing(f"{item.repo} checkout not given")
    rev = item.rev or rev
    if rev is None:
        return (root / item.file).read_text()
    try:
        return git(root, "show", f"{rev}:{item.file}")
    except subprocess.CalledProcessError as e:
        raise Missing(f"{item.file} at {rev}: {e.stderr.strip()}") from e


def leading_comment(lines: list[str], start: int, lean: bool) -> int:
    """The first line of the doc comment just above `start`, or `start`."""
    i = start
    if lean:
        if i > 0 and lines[i - 1].rstrip().endswith("-/"):
            i -= 1
            while i >= 0 and not lines[i].lstrip().startswith("/-"):
                i -= 1
            return max(i, 0)
        return start
    while i > 0 and lines[i - 1].lstrip().startswith("//"):
        i -= 1
    return i


def lean_extract(lines: list[str], decl: str) -> tuple[int, int, bool]:
    pat = re.compile(rf"^\s*{LEAN_MODS}({LEAN_KW})\s+{re.escape(decl)}(?=[\s:({{\[]|$)")
    hits = [(i, m.group(1)) for i, ln in enumerate(lines) if (m := pat.match(ln))]
    if len(hits) != 1:
        raise Missing(f"{decl}: {len(hits)} declarations")
    start, kw = hits[0]
    end = start
    if kw in ("theorem", "lemma"):
        while ":=" not in lines[end]:
            end += 1
            if end == len(lines):
                raise Missing(f"{decl}: no :=")
    else:
        while end + 1 < len(lines):
            nxt = lines[end + 1]
            if not nxt.strip() or re.match(rf"^({LEAN_MODS}{LEAN_KW}\s|/-|end\b|namespace\b|section\b)", nxt):
                break
            end += 1
    return leading_comment(lines, start, True), end, kw in ("theorem", "lemma")


def spock_extract(lines: list[str], decl: str) -> tuple[int, int]:
    kind, name = decl.split()
    pat = re.compile(rf"^\s*{re.escape(kind)}\s+{re.escape(name)}\b")
    hits = [i for i, ln in enumerate(lines) if pat.match(ln)]
    if len(hits) != 1:
        raise Missing(f"{decl}: {len(hits)} declarations")
    start = end = hits[0]
    depth = 0
    seen = False
    for end in range(start, len(lines)):
        depth += lines[end].count("{") - lines[end].count("}")
        seen = seen or "{" in lines[end]
        if seen and depth == 0:
            break
    return leading_comment(lines, start, False), end


def extract(item: Item, roots: dict[str, Path | None], rev: str | None = None) -> Excerpt:
    lines = source(item, roots, rev).splitlines()
    statement = False
    if item.decl is None:
        first, last = 0, len(lines) - 1
    elif item.file.endswith(".lean"):
        first, last, statement = lean_extract(lines, item.decl)
    else:
        first, last = spock_extract(lines, item.decl)
    body = lines[first:last + 1]
    if statement:  # the statement, not the proof
        body[-1] = body[-1][: body[-1].index(":=") + 2]
    return Excerpt("\n".join(body), first + 1, last + 1)


def load() -> tuple[dict[str, Item], dict[str, dict]]:
    data = tomllib.loads(ITEMS.read_text())
    items = {d["id"]: Item(**d) for d in data["item"]}
    claims = {c["id"]: c for c in data["claim"]}
    for c in claims.values():
        for i in c["items"]:
            if i not in items:
                sys.exit(f"claim {c['id']}: unknown item {i}")
    return items, claims


BLOCK = re.compile(r"(<!-- item: (\S+) -->\n)(.*?)(<!-- /item -->)", re.S)


def render_block(item: Item, ex: Excerpt, rev: str) -> str:
    lang = "lean" if item.file.endswith(".lean") else "rust"
    at = item.rev or rev
    url = f"https://github.com/{REPOS[item.repo]}/blob/{at}/{item.file}#L{ex.first}-L{ex.last}"
    where = f"[`{item.file}:{ex.first}-{ex.last}`]({url})"
    if item.repo != "vrai":
        where += f" ({item.repo})"
    return f"{where}\n\n```{lang}\n{ex.text}\n```\n"


def head_rev(roots: dict[str, Path | None]) -> str:
    return git(roots["vrai"], "rev-parse", "--short=7", "HEAD").strip()


def cmd_render(roots: dict[str, Path | None], rev: str) -> int:
    items, _ = load()
    text = PACKET.read_text()

    def sub(m: re.Match) -> str:
        item = items[m.group(2)]
        try:
            return m.group(1) + render_block(item, extract(item, roots), rev) + m.group(4)
        except Missing as e:
            print(f"keep {item.id}: {e}", file=sys.stderr)
            return m.group(0)

    PACKET.write_text(BLOCK.sub(sub, text))
    return 0


def signoffs() -> list[tuple[str, str]]:
    """(claim, commit) for every signed row of REVIEW.md's table."""
    rows = []
    for ln in REVIEW.read_text().splitlines():
        cells = [c.strip() for c in ln.strip().strip("|").split("|")]
        claim = re.match(r"(C\d+)\b", cells[0])
        if claim and len(cells) >= 2 and re.fullmatch(r"[0-9a-f]{7,40}", cells[1]):
            rows.append((claim.group(1), cells[1]))
    return rows


def cmd_check(roots: dict[str, Path | None]) -> int:
    items, claims = load()
    bad = 0
    for m in BLOCK.finditer(PACKET.read_text()):
        item = items.get(m.group(2))
        if item is None:
            print(f"packet: unknown item {m.group(2)}"); bad += 1; continue
        try:
            ex = extract(item, roots)
        except Missing as e:
            print(f"packet {item.id}: not checked ({e})"); continue
        if f"```{'lean' if item.file.endswith('.lean') else 'rust'}\n{ex.text}\n```" not in m.group(3):
            print(f"packet {item.id}: the excerpt differs from {item.file}; run `review.py render`")
            bad += 1
    for claim, commit in signoffs():
        for iid in claims[claim]["items"]:
            item = items[iid]
            if item.rev:
                continue  # pinned: the review is of the pinned text
            try:
                then = extract(item, roots, commit).text
                now = extract(item, roots).text
            except Missing as e:
                print(f"{claim} {iid}: STALE ({e})"); bad += 1; continue
            if then != now:
                print(f"{claim} {iid}: STALE, {item.decl or item.file} changed since {commit}")
                bad += 1
    print("review: ok" if not bad else f"review: {bad} problem(s)")
    return 1 if bad else 0


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("command", choices=["render", "check"])
    ap.add_argument("--testbed", type=Path, help="a joshvera/conformance-testbed checkout")
    ap.add_argument("--rev", help="the vrai commit the packet's links name (default HEAD)")
    a = ap.parse_args()
    roots: dict[str, Path | None] = {"vrai": ROOT, "testbed": a.testbed}
    if a.command == "render":
        return cmd_render(roots, a.rev or head_rev(roots))
    return cmd_check(roots)


if __name__ == "__main__":
    sys.exit(main())
