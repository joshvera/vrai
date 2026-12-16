#!/usr/bin/env python3
"""Keep the human review of vrai's headline claims honest.

`docs/review/items.toml` names the declarations each headline claim rests on (Lean
definitions and theorem statements, `.spock` specs). `REVIEW.md` records who read them, at
which commit, and the verdict. This tool:

  render  fills each `<!-- item: ID -->` block of the packet with the declaration's exact text
  check   verifies packet coverage, sources and the validity and freshness of each sign-off
  hash CLAIM  prints the hash to paste into REVIEW.md for a claim at this checkout

A theorem is compared up to its `:=`: the kernel checks the proof, the reviewer reads the
statement. Definitions, structures and specs are compared whole.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import subprocess
import sys
import tomllib
from dataclasses import asdict, dataclass
from datetime import date
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
ITEMS = ROOT / "docs/review/items.toml"
PACKET = ROOT / "docs/review/headline-claims.md"
REVIEW = ROOT / "REVIEW.md"
REPOS = {"vrai": "vrai-lang/vrai", "testbed": "joshvera/conformance-testbed"}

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


def commit_id(root: Path, rev: str) -> str:
    if not re.fullmatch(r"[0-9a-fA-F]{7,40}", rev):
        raise Missing(f"expected a commit ID of 7 to 40 hex digits, got {rev!r}")
    sha = git(root, "rev-parse", "--verify", f"{rev}^{{commit}}").strip()
    if not sha.startswith(rev.lower()):
        raise Missing(f"{rev} is not a commit ID")
    return sha


def source(item: Item, roots: dict[str, Path | None], rev: str | None) -> str:
    root = roots.get(item.repo)
    if item.repo == "testbed" and (root is None or not (root / ".git").exists()):
        raise Missing("provide --testbed PATH to a joshvera/conformance-testbed checkout with history")
    if root is None:
        raise Missing(f"{item.repo} checkout not given")
    if item.repo != "vrai" and not item.rev:
        raise Missing(f"{item.repo} requires a pinned rev")
    try:
        if item.rev is not None:
            rev = commit_id(root, item.rev)
        if rev is None:
            return (root / item.file).read_text()
        return git(root, "cat-file", "blob", f"{rev}:{item.file}")
    except (OSError, UnicodeError) as e:
        raise Missing(f"{item.file}: {e}") from e
    except subprocess.CalledProcessError as e:
        raise Missing(f"cannot read blob {item.repo}/{item.file} at {item.rev or rev}: "
                      f"{e.stderr.strip()}") from e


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


def read_at(path: Path, rev: str | None) -> str:
    if rev is None:
        return path.read_text()
    return git(ROOT, "cat-file", "blob", f"{rev}:{path.relative_to(ROOT)}")


def load(rev: str | None = None) -> tuple[dict[str, Item], dict[str, dict]]:
    data = tomllib.loads(read_at(ITEMS, rev))
    items = {d["id"]: Item(**d) for d in data["item"]}
    claims = {c["id"]: c for c in data["claim"]}
    if len(items) != len(data["item"]) or len(claims) != len(data["claim"]):
        raise Missing("duplicate item or claim ID in items.toml")
    assigned = set()
    for c in claims.values():
        for i in c["items"]:
            if i not in items:
                raise Missing(f"claim {c['id']}: unknown item {i}")
            if i in assigned:
                raise Missing(f"duplicate item {i} in claim lists")
            assigned.add(i)
    if unused := items.keys() - assigned:
        raise Missing(f"items without a claim: {', '.join(sorted(unused))}")
    return items, claims


BLOCK = re.compile(r"(<!-- item: (\S+) -->\n)(.*?)(<!-- /item -->)", re.S)
# Links can name earlier commits and line ranges even when the excerpt is unchanged.
SOURCE_LINK = re.compile(r"\A\[`[^`\n]+:\d+-\d+`\]\(https://github\.com/[^)\s]+\)(?: \(testbed\))?\n\n")


def fenced_excerpt(item: Item, ex: Excerpt) -> str:
    lang = "lean" if item.file.endswith(".lean") else "rust"
    return f"```{lang}\n{ex.text}\n```\n"


def render_block(item: Item, ex: Excerpt, rev: str) -> str:
    at = item.rev or rev
    url = f"https://github.com/{REPOS[item.repo]}/blob/{at}/{item.file}#L{ex.first}-L{ex.last}"
    where = f"[`{item.file}:{ex.first}-{ex.last}`]({url})"
    if item.repo != "vrai":
        where += f" ({item.repo})"
    return f"{where}\n\n{fenced_excerpt(item, ex)}"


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


def sections(rev: str | None = None) -> dict[str, str]:
    """Keep the preamble too, so moving a block outside the claims cannot hide it."""
    result = {}
    for part in re.split(r"(?=^## C\d+\. )", read_at(PACKET, rev), flags=re.M):
        heading = re.match(r"## (C\d+)\. ", part)
        claim = heading[1] if heading else ""
        if claim in result:
            raise Missing(f"packet: duplicate section {claim}")
        result[claim] = part
    return result


@dataclass(frozen=True)
class Review:
    claim: dict
    wording: str
    sources: list[Item]

    def digest(self) -> str:
        data = asdict(self)
        data["sources"] = [{k: v for k, v in item.items() if v is not None}
                           for item in data["sources"]]
        return hashlib.sha256(json.dumps(data, sort_keys=True).encode()).hexdigest()

    def changes(self, old: Review) -> list[str]:
        changed = [k for k in self.claim.keys() | old.claim.keys()
                   if self.claim.get(k) != old.claim.get(k)]
        if self.wording != old.wording:
            changed.append("packet wording")
        before = {item.id: item for item in old.sources}
        for item in self.sources:
            if item.id in before:
                for field, value in asdict(item).items():
                    if value != getattr(before[item.id], field):
                        changed.append(f"{item.id} {field}")
        return sorted(changed)


def snapshot(rev: str | None = None) -> tuple[dict[str, Review], dict[str, str]]:
    items, claims = load(rev)
    packet = sections(rev)
    reviews = {}
    for cid, claim in claims.items():
        wording = packet.get(cid, "").partition("<!-- item:")[0].strip()
        reviews[cid] = Review(claim, wording, [items[i] for i in claim["items"]])
    return reviews, packet


def check_packet(packet: dict[str, str], current: dict[str, Review],
                 roots: dict[str, Path | None], rev: str | None = None) -> tuple[list[str], dict[str, str]]:
    """Check each supplied section and retain its source text for freshness comparisons."""
    errors = []
    texts = {}
    for cid in sorted(packet.keys() | current.keys()):
        section = packet.get(cid, "")
        review = current.get(cid)
        if cid and not review:
            errors.append(f"packet: unknown claim {cid}")
        if review and not re.search(r"^\*\*Claim\.\*\*\s+\S", review.wording, re.M):
            errors.append(f"packet {cid}: missing claim wording")
        expected = {item.id: item for item in review.sources} if review else {}
        blocks = {}
        matches = list(BLOCK.finditer(section))
        for match in matches:
            iid = match[2]
            if iid in blocks:
                errors.append(f"packet {cid}: duplicate item {iid}")
            if iid not in expected:
                errors.append(f"packet {cid}: extra item {iid}")
            blocks[iid] = match[3]
        if any(section.count(marker) != len(matches) for marker in ("<!-- item:", "<!-- /item")):
            errors.append(f"packet {cid}: malformed item block")
        for iid, item in expected.items():
            if iid not in blocks:
                errors.append(f"packet {cid}: missing item {iid}")
            try:
                ex = extract(item, roots, rev)
            except Missing as e:
                errors.append(f"packet {cid} {iid}: {e}")
                continue
            texts[iid] = ex.text
            if iid in blocks and SOURCE_LINK.sub("", blocks[iid]) != fenced_excerpt(item, ex):
                hint = "; run `review.py render`" if rev is None else ""
                errors.append(f"packet {iid}: expected one exact excerpt from {item.file}{hint}")
    return errors, texts


def check_row(cid: str, fields: list[str], review: Review, texts: dict[str, str],
              roots: dict[str, Path | None]) -> list[str]:
    if not any(fields):
        return []
    if len(fields) != 6:
        return [f"{cid}: expected commit, reviewer, date, verdict, notes and hash"]
    commit, reviewer, day, verdict, notes, digest = fields
    errors = []
    if not reviewer:
        errors.append(f"{cid}: missing reviewer")
    try:
        if date.fromisoformat(day).isoformat() != day:
            raise ValueError
    except ValueError:
        errors.append(f"{cid}: invalid date (expected YYYY-MM-DD)")
    if verdict not in ("holds", "holds, narrower", "does not hold"):
        errors.append(f"{cid}: invalid verdict")
    elif verdict != "holds" and not notes:
        errors.append(f"{cid}: {verdict} requires notes")
    if digest != review.digest():
        errors.append(f"{cid}: missing or STALE hash (review.py hash {cid})")
    try:
        sha = commit_id(ROOT, commit)
        previous, packet = snapshot(sha)
        old = previous.get(cid)
        if old is None:
            raise Missing(f"missing claim {cid}")
    except (Missing, subprocess.CalledProcessError, ValueError, KeyError) as e:
        errors.append(f"{cid}: cannot verify vrai commit {commit!r}: {e}")
        return errors
    if changed := review.changes(old):
        errors.append(f"{cid}: STALE, changed since {commit}: {', '.join(changed)}")
    # A later packet repair cannot establish what the reviewer saw at this commit.
    problems, then = check_packet({cid: packet.get(cid, "")}, {cid: old}, roots, sha)
    errors.extend(f"{cid}: STALE at {commit}: {problem}" for problem in problems)
    for item in review.sources:
        if item.id in then and item.id in texts and then[item.id] != texts[item.id]:
            errors.append(f"{cid} {item.id}: STALE, {item.decl or item.file} changed since {commit}")
    return errors


def cmd_check(roots: dict[str, Path | None]) -> int:
    current, packet = snapshot()
    errors, texts = check_packet(packet, current, roots)
    seen = set()
    for line in REVIEW.read_text().partition("## Sign-offs")[2].splitlines():
        if "|" not in line:
            continue
        row = line.strip().removeprefix("|").removesuffix("|")
        cells = [c.strip() for c in re.split(r"(?<!\\)\|", row)]
        if cells[0] in ("Claim", "---"):
            continue
        cid = cells[0].partition(" ")[0]
        if cid not in current or cid in seen:
            errors.append(f"REVIEW.md: unknown or duplicate claim {cid!r}")
            continue
        seen.add(cid)
        errors.extend(check_row(cid, cells[1:], current[cid], texts, roots))
    for cid in sorted(current.keys() - seen):
        errors.append(f"REVIEW.md: missing row for {cid}")
    for error in errors:
        print(error)
    print(f"review: {len(errors)} problem(s)" if errors else "review: ok")
    return int(bool(errors))


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("command", choices=["render", "check", "hash"])
    ap.add_argument("claim", nargs="?")
    ap.add_argument("--testbed", type=Path, help="a joshvera/conformance-testbed checkout")
    ap.add_argument("--rev", help="the vrai commit the packet's links name (default HEAD)")
    a = ap.parse_args()
    roots: dict[str, Path | None] = {"vrai": ROOT, "testbed": a.testbed}
    try:
        if a.command == "hash":
            current, _ = snapshot()
            if a.claim not in current:
                ap.error(f"expected a claim ID from items.toml: {', '.join(current)}")
            print(current[a.claim].digest())
            return 0
        if a.claim:
            ap.error("only hash accepts a claim ID")
        if a.command == "render":
            return cmd_render(roots, a.rev or head_rev(roots))
        return cmd_check(roots)
    except (Missing, OSError, ValueError, KeyError) as e:
        sys.exit(f"review: {e}")


if __name__ == "__main__":
    sys.exit(main())
