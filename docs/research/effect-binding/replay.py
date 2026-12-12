"""Replay the twelve entries against existing binaries on PATH."""
import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path

NEGATIVES = {"local/free.spock", "local/captured.spock"}
OUTSIDE = {"generic", "imported"}
ENTRIES = NEGATIVES | {
    "local/base.spock", "local/as_Net.spock", "local/as_Bag.spock", "local/as_State.spock",
    "keyed/base.spock", "keyed/as_Net.spock",
    "generic/base.spock", "generic/as_Bag.spock",
    "imported/base.spock", "imported/as_Net.spock",
}


def check_surface(entry: str, output: str) -> None:
    lines = output.splitlines()
    prefix = f"{entry} m: "
    if len(lines) != 1 or not lines[0].startswith(prefix):
        sys.exit(f"{entry}: expected exactly one matching Surface verdict for m, got {lines!r}")
    verdict = lines[0][len(prefix):]
    if entry in NEGATIVES or Path(entry).parent.name in OUTSIDE:
        if not re.fullmatch(r".+:\d+-\d+: .+", verdict):
            sys.exit(f"{entry}: expected Surface rejection, got {verdict!r}")
    elif verdict != "ok":
        sys.exit(f"{entry}: unexpected Surface verdict {verdict!r}")


def check_discipline(ir: Path, outside: bool) -> None:
    result = subprocess.run(["discipline", "--strict", str(ir)], text=True, stdout=subprocess.PIPE)
    print(result.stdout, end="")
    check_result(ir, outside, result.returncode, result.stdout)


def check_result(ir: Path, outside: bool, status: int, output: str) -> None:
    row = json.loads(output)
    if row["file"] != str(ir) or row["model"] != "m":
        sys.exit(f"{ir}: wrong discipline identity")
    if outside:
        if status != 1 or row.get("layout") != "no interface operations" or "verdicts" in row:
            sys.exit(f"{ir}: expected only the strict no-interface layout refusal")
    elif (status != 0 or "layout" in row or row["accepted"] != row["actions"]
          or len(row["verdicts"]) != row["actions"] or row["actions"] < 2
          or any(v["ok"] is not True for v in row["verdicts"].values())):
        sys.exit(f"{ir}: expected discipline acceptance for all actions")


def replay(folder: Path, entry: str) -> None:
    graph = subprocess.check_output(["ast_dump", entry], cwd=folder, text=True)
    row = json.loads(graph)
    if row["entry"] != entry or "error" in row or set(row["lowered"]) != {"m"}:
        sys.exit(f"{entry}: missing or invalid Rust graph")
    rust = row["lowered"]["m"]
    print(f"{entry} lowered.m = {rust!r}")
    if entry in NEGATIVES:
        if not isinstance(rust, str) or not rust:
            sys.exit(f"{entry}: expected Rust rejection")
    elif rust is not None:
        sys.exit(f"{entry}: unexpected Rust rejection")

    dump = folder / "graph.jsonl"
    dump.write_text(graph)
    verdict = subprocess.check_output(["surface", "why", str(dump)], text=True)
    print(verdict, end="")
    check_surface(entry, verdict)
    if entry in NEGATIVES:
        return

    out = folder / "ir" / entry
    out.mkdir(parents=True)
    subprocess.run(["ir_dump", str(out), entry], cwd=folder, check=True)
    exports = list(out.glob("*.json"))
    if len(exports) != 1:
        sys.exit(f"{entry}: expected one IR export, got {len(exports)}")
    check_discipline(exports[0], Path(entry).parent.name in OUTSIDE)


def main() -> None:
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp).resolve() / "cases"
        subprocess.run([sys.executable, "-B", "cases.py", str(folder)], check=True)
        files = {str(p.relative_to(folder)) for p in folder.glob("*/*.spock")}
        if files != ENTRIES | {"imported/wire.spock"}:
            sys.exit(f"unexpected fixture inventory: {files}")
        for entry in sorted(ENTRIES):
            replay(folder, entry)
        print("12 matching Surface verdicts, 10 IR exports checked")


if __name__ == "__main__":
    main()
