"""Validate Lean build reports, including wrapped #print axioms lists."""

from collections import Counter
from pathlib import Path
import re
import sys

STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def check_axioms(value: str) -> None:
    if not re.fullmatch(r"\[(?:[\w.]+(?:, [\w.]+)*)?\]", value):
        raise ValueError(f"malformed axiom report: {value}")
    if value != "[]" and not set(value[1:-1].split(", ")) <= STANDARD:
        raise ValueError(f"unexpected axioms: {value}")


def check_build(lines: list[str]) -> Counter[str]:
    reports = Counter()
    build = iter(lines)
    for line in build:
        if "sorryAx" in line or ("declaration uses" in line and "sorry" in line):
            raise ValueError(f"sorry in Lean build: {line}")
        if "depends on axioms:" in line:
            # Lean 4.37 wraps long #print axioms lists after a comma. Only
            # consume indented continuations within the build output.
            value = line.partition("depends on axioms: ")[2]
            while value.endswith(","):
                continuation = next(build, "")
                if not continuation.startswith(" "):
                    raise ValueError(f"malformed axiom report: {value}")
                value += continuation
            check_axioms(value)
            reports[value] += 1
    return reports


if __name__ == "__main__":
    reports = check_build(Path(sys.argv[1]).read_text().splitlines())
    if not reports or "[]" in reports:
        raise SystemExit("expected nonempty Lean axiom reports")
    for value, count in sorted(reports.items()):
        print(f"{count} depends on axioms: {value}")
