"""Experimental #273. Capture two fixed requests and produce a private Lean input."""

import argparse
from dataclasses import dataclass, replace
from hashlib import sha256
import json
from pathlib import Path
import subprocess
from typing import Callable

HERE = Path(__file__).resolve().parent
ENV = {"SPOCK_VM": "1", "SPOCK_PACK": "0", "SPOCK_SROA": "0", "SPOCK_FLAT": "0"}
ARGS = ("check capture.spock --root . --model demo --workers 1 --local --no-config "
        "--no-cache --no-gpu --ignore-expect --json").split()
# Spock 0.18 ast_dump --inventory bytes for the two FragmentScalarPins inputs.
GRAPHS = {
    1: "eafb6980120931dd4c189ccdaf1258d87e54f60c51b8a75f18da06adc95c23ad",
    2: "ea5f765577fa46202d262d4259e1dfb69f0b65172b05652d497b8ecd54aaed39",
}
SOURCE = "73c3325daf281b7653f92a719c6be0e9df9f347de53ade4ce1fb692943df60e5"
OBSERVER = "66f86c9744e7752d0bfd3c104f6fc0702d0f0669ab6af613ae3dd5488cd5bd4d"
NS = "Pipeline.Surface.Tr.Fragment.Preservation.Cases.ScalarDemo"


def require(condition: bool, why: str) -> None:
    if not condition:
        raise ValueError(why)


def encode(value: object) -> bytes:
    return json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False).encode()


def digest(raw: bytes) -> str:
    return sha256(raw).hexdigest()


def source(q: int) -> bytes:
    base = (HERE / "capture.spock").read_bytes()
    require(digest(base) == SOURCE and base[153:154] == b"1", "source pin")
    return base[:153] + str(q).encode() + base[154:]


@dataclass(frozen=True)
class Capture:
    source: bytes
    graph: bytes
    stderr: bytes
    stdout: bytes
    exit: int

    def receipt(self, binary: str, ast_dump: str) -> bytes:
        return encode(dict(binary=binary, ast_dump=ast_dump, observer=OBSERVER,
                           env=ENV, argv=ARGS,
                           source=digest(self.source), graph=digest(self.graph),
                           stderr=digest(self.stderr), stdout=digest(self.stdout), exit=self.exit))


def capture(q: int, root: Path, spock: Path, ast: Path) -> Capture:
    root.mkdir()
    entry = root / "capture.spock"
    entry.write_bytes(source(q))
    dump = subprocess.run([ast, "--inventory", entry.name], cwd=root, env=ENV,
                          capture_output=True, check=True, timeout=30)
    require(dump.stderr == b'#273 graph {"edges":[],"imports":[]}\n', "unexpected parser output")
    run = subprocess.run([spock, *ARGS], cwd=root, env=ENV, capture_output=True, timeout=30)
    (root / "graph.json").write_bytes(dump.stdout)
    (root / "stderr").write_bytes(run.stderr)
    (root / "stdout.json").write_bytes(run.stdout)
    (root / "exit").write_text(f"{run.returncode}\n")
    return Capture(entry.read_bytes(), dump.stdout, run.stderr, run.stdout, run.returncode)


def bind(q: int, run: Capture) -> bytes:
    """Verify the raw observation and CLI together. Never infer states from counts."""
    require(run.source == source(q) and digest(run.graph) == GRAPHS[q], "source graph")
    records = [line.split(b" ", 2) for line in run.stderr.splitlines()]
    require([r[:2] for r in records] ==
            [[b"#273", tag] for tag in (b"graph", b"input", b"ir", b"result")], "observer")
    graph, settings, ir, result = (json.loads(r[2]) for r in records)
    require(graph == {"edges": [], "imports": []}, "unexpected imports")
    require(result["checked"] is True and settings["cache"] is False, "stale cache")
    expected = dict(entry="capture.spock", root=".", source=source(q).decode(), model="demo",
                    workers=1, backend="Vm", gpu=False, progress=False, cache=False,
                    coi=False, por=False, max_distinct=None, expected_distinct=None,
                    max_memory_bytes=None, total_actions=[0, 1])
    require(encode(settings) == encode(expected), "execution settings")
    require(ir["files"] == ["capture.spock"] and ir["model"]["invariants"] == [1]
            and ir["fns"][1]["name"] == "S::safe", "selected invariant")

    report, cli = result["report"], json.loads(run.stdout)
    require(cli["spec"] == "capture.spock" and cli["model"] == "demo"
            and cli["unchecked"] == report["unchecked"] == []
            and cli["seen_set"] == report["search"]["seen"] == "plain"
            and all(cli[k] == report[k] for k in ("distinct", "generated", "depth"))
            and cli["distinct_by_depth"] == report["search"]["distinct_by_depth"],
            "inconsistent reports")
    if q == 1:
        require(run.exit == 0 and report["outcome"] == "Ok"
                and cli["outcome"] == {"kind": "ok"} and cli["trace"] == [], "swapped violation at q=1")
    else:
        violation = {"InvariantViolated": {"name": "S::safe", "trace": [
            {"action": None, "args": [], "fields": [{"Int": 0}]},
            {"action": 1, "args": [], "fields": [{"Int": 2}]},
        ]}}
        trace = [{"action": None, "args": [], "state": {"n": 0}},
                 {"action": "S::step", "args": [], "state": {"n": 2}}]
        require(run.exit == 12 and encode(report["outcome"]) == encode(violation)
                and cli["outcome"] == {"kind": "invariant", "name": "S::safe"}
                and encode(cli["trace"]) == encode(trace), "swapped success at q=2")
    return records[2][2]


def seal(receipt: bytes, raw: bytes) -> str:
    return digest(b"scalar/1\0" + sha256(receipt).digest() + sha256(raw).digest())


def proposal(root: Path, receipt: bytes, fields: list[int]) -> str:
    """Anyone can reseal. The kernel checks the supplied field values."""
    raw = encode(fields)
    root.mkdir()
    (root / "states.json").write_bytes(raw)
    (root / "seal").write_text(seal(receipt, raw))
    supplied = (root / "states.json").read_bytes()
    require((root / "seal").read_text() == seal(receipt, supplied), "seal")
    values = json.loads(supplied)
    require(isinstance(values, list) and all(type(n) is int for n in values), "integer cover")
    return str(values)


def rejected(test: Callable[[], object], reason: str) -> None:
    try:
        test()
    except ValueError as exc:
        require(str(exc) == reason, f"unexpected rejection: {exc}")
        print(f"rejected {reason}")
        return
    raise ValueError(f"accepted {reason}")


def swap(target: Capture, other: Capture) -> Capture:
    # Keep the target source, settings and IR. Replace both reports and the exit.
    prefix = target.stderr.split(b"#273 result ")[0]
    result, = [line for line in other.stderr.splitlines(True) if line.startswith(b"#273 result ")]
    return replace(target, stdout=other.stdout, exit=other.exit, stderr=prefix + result)


def cache_hit(spock: Path, root: Path, one: Capture) -> Capture:
    """Warm a private cache on q=1 and demand an actual hit on the second check."""
    args = [arg for arg in ARGS if arg != "--no-cache"] + ["--cache-dir", "cache"]
    root.mkdir()
    (root / "capture.spock").write_bytes(one.source)
    for expected in (True, False):
        run = subprocess.run([spock, *args], cwd=root, env=ENV, capture_output=True,
                             check=True, timeout=30)
        result, = [json.loads(line.removeprefix(b"#273 result "))
                   for line in run.stderr.splitlines() if line.startswith(b"#273 result ")]
        require(result["checked"] is expected and result["report"]["outcome"] == "Ok",
                "expected a fresh check followed by a cache hit")
    (root / "stderr").write_bytes(run.stderr)
    (root / "stdout.json").write_bytes(run.stdout)
    return replace(one, stdout=run.stdout, stderr=run.stderr, exit=run.returncode)


def stage(spock: Path, ast: Path, out: Path) -> None:
    patch = HERE / "observe.patch"
    require(digest(patch.read_bytes()) == OBSERVER, "observer pin")
    binary = digest(spock.read_bytes())
    parser = digest(ast.read_bytes())
    out.mkdir(mode=0o700)
    one = capture(1, out / "one", spock, ast)
    two = capture(2, out / "two", spock, ast)
    ir1, ir2 = bind(1, one), bind(2, two)

    rejected(lambda: bind(1, replace(one, graph=two.graph)), "source graph")
    # Keep the false-positive attack separate from the ordinary report swap.
    rejected(lambda: bind(1, swap(one, two)), "swapped violation at q=1")
    rejected(lambda: bind(2, swap(two, one)), "swapped success at q=2")
    cached = cache_hit(spock, out / "cached", one)
    rejected(lambda: bind(2, swap(two, cached)), "stale cache")

    require(digest(spock.read_bytes()) == binary, "spock changed")
    require(digest(ast.read_bytes()) == parser, "ast_dump changed")
    receipt = one.receipt(binary, parser)
    other = two.receipt(binary, parser)
    (out / "one/receipt.json").write_bytes(receipt)
    (out / "two/receipt.json").write_bytes(other)

    # Independent candidates from the requested start and shadow literal.
    safe = proposal(out / "one/cover", receipt, [0, 1])
    bad = proposal(out / "two/cover", other, [0, 2])
    missing = proposal(out / "without-step", receipt, [0])
    no_start = proposal(out / "without-start", receipt, [1])
    duplicate = proposal(out / "same-count", receipt, [0, 0])
    # JSON strings quote the captured ASCII IR. The remaining substitutions
    # are lists of checked integers, never Lean source from an evidence file.
    leaf = f"""import experimental.scalar.Proof
namespace {NS}.Certificate

#guard Export.check {json.dumps(ir1.decode('ascii'))} == some 1
#guard Export.check {json.dumps(ir2.decode('ascii'))} == some 2
theorem accepted : check 1 {safe} = true := by decide +kernel
theorem S_safe : Named 1 := named_source accepted
theorem violation : check 2 {bad} = false := by decide +kernel
theorem missing_step : check 1 {missing} = false := by decide +kernel
theorem missing_start : check 1 {no_start} = false := by decide +kernel
theorem same_count : check 1 {duplicate} = false := by decide +kernel

-- This proof keeps both references in an argument that And.left discards.
theorem direct : Named 1 := by
  refine ⟨(valid_iff 1).mpr (by decide), fun src valid => ?_⟩
  obtain ⟨t, h⟩ := family valid
  exact ⟨h.link.scalar.invariant, h.named.1.mpr (by decide)⟩

theorem discarded : Named 1 := And.left (And.intro direct (named_source accepted))

run_cmd Lean.Elab.Command.liftTermElabM do
  let expected ← Lean.Meta.mkAppM ``named_source #[Lean.mkConst ``accepted]
  for (name, wanted) in [(``S_safe, true), (``discarded, false)] do
    let some body := (← Lean.getConstInfo name).value? (allowOpaque := true)
      | throwError "missing proof {{name}}"
    unless (body == expected) == wanted do
      throwError "unexpected certificate dependency for {{name}}"

#print axioms accepted
#print axioms S_safe
#print axioms violation
#print axioms missing_step
#print axioms missing_start
#print axioms same_count
#print axioms direct
#print axioms discarded
end {NS}.Certificate
"""
    (out / "Trial.lean").write_text(leaf)
    print(f"Captured spock SHA-256 {binary}")
    print(f"Captured ast_dump SHA-256 {parser}")
    print("q=2 counterexample", json.loads(two.stdout)["trace"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--experimental", action="store_true", required=True)
    parser.add_argument("spock", type=Path)
    parser.add_argument("ast", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    stage(args.spock.resolve(), args.ast.resolve(), args.out.resolve())
