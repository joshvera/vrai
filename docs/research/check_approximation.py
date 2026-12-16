"""Check construct coverage and evidence in the approximation ledger."""

import re
from collections import Counter
from functools import cache
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
HERE = ROOT / "docs/research"
STAGES = ("source", "typed", "ir")
CLASSES = ("exact", "over-approximate", "under-approximate", "divergent", "unknown")
HEADER = "construct\tstage\tclassification\tjustification\tnote\tcitation"


def scope_rows(scope: str) -> dict[str, bool]:
    """Map each literal Markdown row key to whether any claim is proved."""
    lines = scope.splitlines()
    headers = [i for i, line in enumerate(lines)
               if line.strip().startswith("| Surface construct or property |")]
    if len(headers) != 1:
        raise ValueError("expected one scope table")
    rows = {}
    start = headers[0] + 1
    for number, line in enumerate(lines[start:], start + 1):
        if not line.strip():
            break
        parts = [cell.strip() for cell in line.strip().strip("|").split("|")]
        if len(parts) != 5 or not all(parts):
            raise ValueError(f"scope line {number}: expected five columns")
        key, *cells, _ = parts
        if all(re.fullmatch(r":?-+:?", part) for part in parts):
            continue
        if key in rows:
            raise ValueError(f"scope line {number}: duplicate {key}")
        rows[key] = any(re.search(r"\bproved\b", cell, re.I) for cell in cells)
    if not rows:
        raise ValueError("empty scope table")
    return rows


@cache
def line_count(path: Path) -> int:
    if not path.is_relative_to(ROOT) or not path.is_file():
        return 0
    return len(path.read_text(encoding="utf-8").splitlines())


def check(scope: str, ledger: str) -> Counter[tuple[str, str]]:
    rows = scope_rows(scope)
    pending = {(key, stage) for key in rows for stage in STAGES}
    counts = Counter()
    lines = ledger.splitlines()
    if not lines or lines[0] != HEADER:
        raise ValueError(f"expected header {HEADER!r}")
    for number, line in enumerate(lines[1:], 2):
        fields = [s.strip() for s in line.split("\t")]
        if len(fields) != 6:
            raise ValueError(f"ledger line {number}: expected six columns")
        key, stage, kind, reason, note, citations = fields
        where = f"ledger line {number} ({key}, {stage})"
        if (key, stage) not in pending:
            raise ValueError(f"{where}: unknown or duplicate construct/stage")
        pending.remove((key, stage))
        if kind not in CLASSES or not reason or not citations:
            raise ValueError(f"{where}: expected classification, justification and citation")
        if kind == "divergent" and rows[key] and note in ("", "-"):
            raise ValueError(f"{where}: proved claim needs a divergence note")
        for ref in citations.split():
            match = re.fullmatch(r"((?:formal|spock)/[^:]+):([1-9][0-9]*)", ref)
            if not match or int(match[2]) > line_count((ROOT / match[1]).resolve()):
                raise ValueError(f"{where}: invalid code citation {ref!r}")
        counts[stage, kind] += 1
    if pending:
        raise ValueError(f"missing construct/stage: {sorted(pending)}")
    return counts


def check_repo() -> Counter[tuple[str, str]]:
    return check((HERE / "scope-ledger.md").read_text(encoding="utf-8"),
                 (HERE / "approximation-ledger.tsv").read_text(encoding="utf-8"))


if __name__ == "__main__":
    try:
        totals = check_repo()
    except ValueError as error:
        raise SystemExit(str(error))
    for stage in STAGES:
        print(stage, *(f"{kind}={totals[stage, kind]}" for kind in CLASSES))
