"""Validate the L1 plan's prover references and regenerate its structural inventory."""
import csv
from pathlib import Path
import re
import subprocess

from measure import OUT, require

HERE = Path(__file__).parent
ENGINE = Path("spock/crates/spock_engine/src")
SMT = Path("spock/crates/spock_smt/src")
ROOTS = {"levels", "initial", "crew", "worker", "perform", "run_task", "find_initial",
         "keep", "problem"}


def references(plan, pins):
    # Bare numbers also occur in citations of Python, Lean, YAML and other Rust files.
    # These are the prover paragraphs and query-table rows at the immutable plan pin.
    sites = {26, 49, 181, 211, 259, 275, *range(285, 295), 304}
    expected = []
    for number, text in enumerate(plan.splitlines(), 1):
        if re.search(r"`(?:prove|encode)\.rs:", text):
            require(number in sites, f"unlisted citation on line {number}")
        if number in sites:
            for file, span in re.findall(r"`(prove\.rs|encode\.rs)?:(\d+(?:-\d+)?)`", text):
                if (number, span) == (294, "828"):  # decode.rs
                    continue
                if not file:
                    file = "encode.rs" if number == 181 else "prove.rs"
                expected.append((str(number), f"{file}:{span}"))
    require(len(expected) == 46 and [(r["plan_line"], r["old"]) for r in pins] == expected,
            "citation list differs from the archived plan")
    for row in pins:
        name, span = row["current"].split(":")
        require(name in {"prove.rs", "encode.rs", "prove/nonvacuity.rs"}, row)
        lines = (SMT / name).read_text().splitlines()
        a, _, b = span.partition("-")
        start, end = int(a), int(b or a)
        require(1 <= start <= end <= len(lines) and row["anchor"].strip()
                and any(row["anchor"] in line for line in lines[start-1:end]), f"stale pin: {row}")


def inventory(text):
    seen = set()
    covered = set()
    files = {p: (ENGINE / p).read_text().splitlines() for p in
             ("search.rs", "seen.rs", "store.rs", "vm.rs", "vm/native.rs", "compile.rs")}
    for line in text.splitlines():
        span, name = line.split()
        file, numbers = span.split(":")
        first, last = map(int, numbers.split("-"))
        lines = files[file]
        require(line not in seen and 1 <= first <= last <= len(lines)
                and re.search(rf"\bfn {name}\b", "\n".join(lines[first-1:last]).lstrip().split("\n")[0])
                and lines[last-1].rstrip().endswith("}"), f"bad function span: {line}")
        seen.add(line)
        covered.update((file, i) for i in range(first, last + 1))
    for file in files:
        require(any(line.startswith(file + ":") for line in seen), f"empty file: {file}")
    roots = [line.split()[1] for line in seen if line.startswith("search.rs:")]
    require(all(roots.count(name) == 1 for name in ROOTS), "missing or duplicate search root")
    # Check the positions of four proposed single-line edits. The first two are edits in
    # search.rs which an allowlist of whole files alone would admit.
    for file, needle, hot in [
        ("search.rs", "const INLINE_FRONTIER_MAX:", True),
        ("search.rs", "let found = me.perform(shared, &task);", True),
        ("vm.rs", "let inst = code.insts[pc];", True),
        ("search.rs", "assert_eq!(first_seen_log2(None), FIRST_LOG2);", False),
    ]:
        index, = [i for i, line in enumerate(files[file], 1) if needle in line]
        require(((file, index) in covered) == hot, f"unexpected coverage at {file}:{index}")
        print(f"{file}:{index} {'inside' if hot else 'outside'} the inventory")
    return len(seen)


def main():
    plan = (OUT / "l1-build.md").read_text()
    table = HERE / "repin.tsv"
    with table.open() as f:
        pins = list(csv.DictReader(f, delimiter="\t"))
    references(plan, pins)
    (OUT / table.name).write_bytes(table.read_bytes())
    print(f"{len(pins)} prover citations")
    script = OUT / "archive/engine_hot.py"
    text = subprocess.check_output(["python3", script, ENGINE], text=True, timeout=60)
    (OUT / "engine_hot.txt").write_text(text)
    original = (script.parent / "engine_hot.txt").read_text()
    print(f"engine_hot.txt: {len(original.splitlines())} archived, {inventory(text)} regenerated")


if __name__ == "__main__":
    main()
