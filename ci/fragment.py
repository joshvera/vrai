"""Check the complete experimental recipe against its declaration and control inventories."""

from collections import Counter
from hashlib import sha256
from pathlib import Path
import re
import sys

from lean_axioms import check_axioms, check_build

HARNESS = Path("formal/Pipeline/scripts/FragmentTest.lean")
CONTROLS = Path(__file__).with_name("fragment_expected.txt")
COMMAND = "lake env lean -j1 --run scripts/FragmentTest.lean --experimental-fragment "


def declarations(source: str) -> list[str]:
    inventory = source.split("for n in [", 1)[1].split("] do", 1)[0]
    names = re.findall(r"``([\w.]+)", inventory)
    if not names or len(set(names)) != len(names):
        raise ValueError("missing or duplicate audit declarations")
    return [("Surface." if n.startswith("Check.") else "Pipeline.Surface.Tr.Fragment.") + n
            for n in names]


def check(log: str, exporter: str, names: list[str]) -> list[str]:
    lines = log.splitlines()
    if any("sorryAx" in line or ("declaration uses" in line and "sorry" in line) for line in lines):
        raise ValueError("sorry in fragment build")
    markers = [i for i, line in enumerate(lines) if line.startswith(COMMAND)]
    if len(markers) != 1 or lines[markers[0]] != f"{COMMAND}'{exporter}' 'complete'":
        raise ValueError("expected exactly one complete invocation with the built exporter")
    start = markers[0]
    check_build(lines[:start])
    for line in lines[:start]:
        if (re.search(r"\b\w+(?:\.\w+)+: \[.*\]$", line) or line.startswith(("rejected ", "effect "))
                or any(key in line for key in (" valid {", " accept ok,", " Front.run ", " failed:",
                                               " E[0] ", "ordered-types E,", "source unexpectedly accepted"))):
            raise ValueError(f"result before harness: {line}")

    results = [line for line in lines[start + 1:] if line.strip()]
    audits = results[:len(names)]
    for name, line in zip(names, audits, strict=True):
        actual, _, axioms = line.partition(": ")
        if actual != name:
            raise ValueError(f"expected audit of {name}, got {line}")
        check_axioms(axioms)

    expected = Counter(CONTROLS.read_text().splitlines())
    observations = Counter(results[len(names):])
    if len(expected) != 102 or expected != observations:
        raise ValueError(f"missing={expected - observations}, unexpected={observations - expected}")
    return audits


if __name__ == "__main__":
    audits = check(Path(sys.argv[1]).read_text(), sys.argv[2], declarations(HARNESS.read_text()))
    # Preserve the exact names and trust sets through Witness.Entry.complete
    # (65209dc2). Lean 4.37 adds Classical.choice to 39 of these reports.
    # Later declarations can append under the same axiom policy.
    baseline = ("\n".join(audits[:1231]) + "\n").encode()
    if sha256(baseline).hexdigest() != "a46d9737d940e32e2c0cae855a6401bb7aff976bfd86f71c05f80eeac911b234":
        raise SystemExit("changed baseline declaration inventory or trust sets")
    print(f"Verified {len(audits)} audits and 102 complete fragment controls")
