"""Experimental translation-rule mutation. Only --shard builds anything.

Enumerate a bounded grammar of translation sites, not arbitrary operator tokens
in proofs, comments, types or diagnostic strings. A selector must identify one
production. Changing the layout or adding an ambiguous production fails closed.
"""
import argparse
from dataclasses import asdict, dataclass
import json
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import tempfile
from typing import Callable

import backenddiff
import elabdiff
import walkdiff


ROOT = Path(__file__).resolve().parents[1]
EXPR = "formal/Pipeline/Pipeline/Surface/Tr/Expr.lean"
SHARDS = ("operators", "values", "ir", "walk", "packed")
TARGETS = {
    "ir": ("spock_types/src/lower.rs", "BinaryOp", "O", ("Add", "Lt")),
    "walk": ("spock_engine/src/compile.rs", "BinOp", "Op2", ("Add",)),
    "packed": ("spock_gpu/src/lower.rs", "BinOp", "PBinOp", ("Lt",)),
}
SWAPS = {"Add": "Sub", "Lt": "Le"}


@dataclass(frozen=True)
class Mutant:
    id: str
    shard: str
    path: str
    line: int
    before: str
    after: str

    @property
    def op(self) -> str:
        return self.id.split(".")[1]

    def apply(self, source: str) -> str:
        lines = source.splitlines(keepends=True)
        hits = [i for i, line in enumerate(lines) if line.strip() == self.before]
        if len(hits) != 1:
            raise ValueError(f"{self.id}: expected one rule, found {len(hits)}")
        i = hits[0]
        lines[i] = lines[i].replace(self.before, self.after)
        return "".join(lines)


def sites():
    """A selector matches a complete production. Only rewrite its output side."""
    for op, other in SWAPS.items():
        name = f"{op}-{other}".lower()
        ty = "int" if op == "Add" else "bool"
        lhs = rf"(\| \.{op.lower()} => let \(\w+, \w+\) ← ints; return ⟨\.{ty}, Tm\.)"
        yield "operators", f"expr.{name}", EXPR, lhs + op.lower() + r"( \w+ \w+⟩)", rf"\1{other.lower()}\2"
        for shard, (file, source, target, ops) in TARGETS.items():
            if op in ops:
                pattern = rf"({source}::{op} => {target}::){op},"
                yield shard, f"{shard}.{name}", "spock/crates/"+file, pattern, rf"\1{other},"

    yield ("operators", "expr.negate", EXPR,
           r"(return ⟨\.bool, if op == \.eq then (\w+) else )Tm\.not \2⟩", r"\1\2⟩")
    yield ("operators", "expr.drop-conjunct", EXPR,
           r"(\| \.and => let \(\w+, \w+\) ← bools; return ⟨\.bool, )Tm\.and (\w+) \w+⟩", r"\1\2⟩")
    yield ("values", "expr.swap-branches", EXPR,
           r"(return ⟨τ, Tm\.ite \w+) (\w+) (\w+)⟩", r"\1 \3 \2⟩")
    for op, sign in [("plus-one", "+"), ("minus-one", "-")]:
        yield ("values", f"expr.{op}", EXPR,
               r"(return ⟨\.int, Tm\.intLit )(\w+)⟩", rf"\1(\2 {sign} 1)⟩")


def inventory(root: Path) -> list[Mutant]:
    rows = []
    for shard, name, path, pattern, replacement in sites():
        rule = re.compile(pattern)
        lines = (root / path).read_text().splitlines()
        hits = [(n, m) for n, line in enumerate(lines, 1) if (m := rule.fullmatch(line.strip()))]
        if len(hits) != 1:
            raise ValueError(f"{name}: expected one site in {path}, got {len(hits)}")
        line, match = hits[0]
        before, after = match.group(), match.expand(replacement)
        if before == after:
            raise ValueError(f"{name}: no change")
        rows.append(Mutant(name, shard, path, line, before, after))
    if len({m.id for m in rows}) != len(rows) or {m.shard for m in rows} != set(SHARDS):
        raise ValueError("duplicate rule ID or empty shard")
    return sorted(rows, key=lambda m: m.id)


def ledger(text: str, ids: set[str]) -> dict[str, str]:
    reasons = {}
    for line in text.splitlines():
        entry = line.partition("#")[0].strip()
        if entry:
            name, _, reason = entry.partition(" ")
            if name not in ids or name in reasons or not reason.strip():
                raise ValueError(f"unknown, duplicate or unexplained survivor: {entry}")
            reasons[name] = reason.strip()
    return reasons


def passes(name: str, status: str, expected: dict[str, str]) -> bool:
    return status == ("survived" if name in expected else "killed")


def command(cwd: Path, argv: list, timeout=900, *, env=None, check=True):
    print("+", cwd.name, *argv[:10], "..." if len(argv) > 10 else "", flush=True)
    with subprocess.Popen(argv, cwd=cwd, text=True, env=env, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, start_new_session=True) as proc:
        try:
            out, _ = proc.communicate(timeout=timeout)
        except subprocess.TimeoutExpired:
            os.killpg(proc.pid, signal.SIGKILL)
            proc.communicate()
            raise
        if check and proc.returncode:
            print(out[-3000:], flush=True)
            raise subprocess.CalledProcessError(proc.returncode, argv)
        return proc.returncode, out


def trial(root: Path, mutant: Mutant, compare: Callable[[], str | None]) -> tuple[str, str]:
    path = root / mutant.path
    original = path.read_text()
    path.write_text(mutant.apply(original))
    try:
        witness = compare()
        return ("killed", witness) if witness else ("survived", "")
    except subprocess.TimeoutExpired as exc:
        return "timeout", str(exc)
    except (subprocess.CalledProcessError, ValueError, OSError, KeyError) as exc:
        return "error", str(exc)
    finally:
        path.write_text(original)


def pointwise(report: dict, code: int) -> str | None:
    counts = ("states", "sampled", "agree", "mismatched", "inconclusive")
    if (not isinstance(report, dict) or
            any(type(report.get(k)) is not int or report[k] < 0 for k in counts)):
        raise ValueError(f"invalid or rejected diff ({code}): {report}")
    n = report["mismatched"]
    examples = report.get("mismatches")
    if (code == 1 and n and isinstance(examples, list) and len(examples) == min(n, 8)
            and all(isinstance(e, str) and e.strip() for e in examples)):
        return report["mismatches"][0]
    if (code != 0 or n != 0 or report.get("mismatches") != [] or
            report.get("agree", 0) < 1 or report.get("inconclusive") != 0):
        raise ValueError(f"incomplete pipeline diff ({code}): {report}")
    return None


PACKED_TEST = "parity_inline_violations_and_features"


def parity(output: str, code: int) -> str | None:
    if output.count("test result:") != 1 or output.count(f"test {PACKED_TEST} ...") != 1:
        raise ValueError(f"incomplete or duplicate test output: {output[-1200:]}")
    if (code == 0 and f"test {PACKED_TEST} ... ok" in output and
            "test result: ok. 1 passed; 0 failed; 0 ignored;" in output):
        return None
    if (code == 101 and f"test {PACKED_TEST} ... FAILED" in output and
            "test result: FAILED. 0 passed; 1 failed; 0 ignored;" in output):
        for line in output.splitlines():
            if re.search(r"(counts|outcome) mismatch \(CPU vs PackedCpu\)", line):
                return line
    raise ValueError(f"no decisive packed comparison: {output[-1200:]}")


CARGO = ["cargo", "+1.97", "build", "--profile", "gate", "--locked"]
DUMP = Path("target/gate/examples")
PIPELINE = Path("formal/Pipeline")
FAST = ["specs_hour_clock__hc2", "specs_history_idioms__clean",
        "specs_increment_seq__seq_threads", "specs_lost_update__two_procs"]


def build_ir(spock: Path, dest: Path, specs: list[str]):
    command(spock, CARGO + ["-p", "spock_types", "--example", "ir_dump"])
    dest.mkdir()
    command(spock, [DUMP / "ir_dump", dest, *specs])


def executable_only(package: Path) -> None:
    # Lake precompiles the whole library (including native_decide proofs)
    # for imports from Main. Build the same executable and its transitive
    # dependencies alone, for BOTH baseline and mutant, in scratch only.
    config = package / "lakefile.toml"
    text = config.read_text()
    setting = "precompileModules = true"
    if text.splitlines().count(setting) != 1:
        raise ValueError("unexpected Pipeline precompilation setting")
    config.write_text(text.replace(setting, "precompileModules = false"))


def translation(root: Path, work: Path, shard: str):
    """Freeze the graph and model inventory before mutating either translator."""
    spock = root / "spock"
    pipeline = root / PIPELINE / ".lake/build/bin/pipeline"
    specs = sorted(str(f.relative_to(spock)) for d in ["specs", "examples"]
                   for f in (spock / d).rglob("*.spock"))
    graphs, ir, baseline = work / "graphs", work / "ir", work / "baseline"
    executable_only(root / PIPELINE)
    command(root / PIPELINE, ["lake", "build", "pipeline"], 1800)
    command(spock, CARGO + ["-p", "spock_types", "--example", "ast_dump"])
    _, exported = command(spock, [DUMP / "ast_dump", *specs])
    elabdiff.split_graphs(exported.splitlines(), graphs)
    build_ir(spock, ir, specs)
    # Use the ordinary nightly pointwise check, including its refusal ledger.
    command(root, ["python3", "ci/elabdiff.py", "diff", pipeline, graphs, ir, baseline,
                   "--max-states", "300", "--samples", "200", "--timeout", "900",
                   "--refused", "ci/elab_refused.txt", "--jobs", "4", "--slow", "ci/elab_slow.txt"], 1800)
    models = {elabdiff.model_key(m): m for m in json.loads((baseline / "census.json").read_text())["models"]
              if m["ok"]}
    controls = json.loads((baseline / "diff.json").read_text())["models"]
    by_name = {row["model"]: row for row in controls}
    if (len(by_name) != len(controls) or len(models) < 264 or models.keys() != by_name.keys()
            or not set(FAST) <= models.keys()):
        raise ValueError("incomplete control census")
    for row in controls:
        pointwise(row, 0)
    print(f"clean corpus: {len(models)} models, {sum(r['agree'] for r in controls)} comparisons", flush=True)
    slow = elabdiff.load_slow(root / "ci/elab_slow.txt")
    order = FAST + sorted(models.keys() - set(FAST), key=lambda k: (k in slow, k))

    def compare(out: Path):
        current = ir
        if shard == "ir":
            current = out / "ir"
            build_ir(spock, current, specs)
        else:
            command(root / PIPELINE, ["lake", "build", "pipeline"], 900)
        # Same pipeline diff and bounds. Stop only at a concrete witness.
        # A mutant cannot shrink the census by refusing a model.
        for name in order:
            model, control = models[name], by_name[name]
            samples = "0" if control.get("reachable_only") else "200"
            code, raw = command(root, [pipeline, "diff", model["spec"], model["model"],
                                       current / (name+".json"), "300", samples, "1"], 900, check=False)
            report = json.loads(raw.strip().split("\n")[-1])
            witness = pointwise(report, code)
            if witness:
                return f"{name}: {witness}"
            if any(report.get(k) != control[k] for k in ("states", "sampled", "truncated", "skipped", "agree")):
                raise ValueError(f"{name}: changed comparison coverage")
        return None
    return compare


def walks(root: Path, work: Path):
    """Shared bytecode can fool both backends. Also check against Lean on clean IR."""
    spock = root / "spock"
    spec = "specs/hour_clock.spock"
    ir = work / "ir"
    build_ir(spock, ir, [spec])
    command(root / "formal/Cert", ["lake", "build", "spockwalk"], 1800)
    exe = root / "formal/Cert/.lake/build/bin/spockwalk"
    names = {f"specs_hour_clock__{model}" for model in ("hc", "hc2", "live")}

    def compare(out: Path):
        command(spock, CARGO + ["-p", "spock_engine", "--example", "walk_dump"])
        machine, vm = out / "machine", out / "vm"
        for directory in (machine, vm):
            directory.mkdir()
            env = os.environ.copy()
            env.pop("SPOCK_VM", None)
            if directory == vm:
                env["SPOCK_VM"] = "1"
            command(spock, [DUMP / "walk_dump", directory, "20", "40", spec], 120, env=env)
            if backenddiff.models(directory) != names:
                raise ValueError("missing walk dump")
        for name in sorted(names):
            file = name+".json"
            docs = [backenddiff.load(d / file) for d in (machine, vm)]
            if any(len(doc["walks"]) != 20 or backenddiff.refused(doc) for doc in docs):
                raise ValueError(f"{name}: incomplete walks")
            cell = backenddiff.compare(*docs)
            if cell["class"] == "differ":
                return f"{name}: backend difference at {cell['at']}"
            result = walkdiff.diff_model(exe, ir / file, machine / file, out, 120)
            if result["class"] == "disagree":
                return f"{name}: {result['examples'][:1]}"
            if result["class"] == "timeout":
                raise subprocess.TimeoutExpired(str(exe), 120)
            if result["class"] != "agree":
                raise ValueError(str(result))
        return None
    return compare


def packed(root: Path):
    # Hosted Linux has no CUDA device. Stage the CPU half of the existing parity
    # test in the disposable checkout, identically for control and mutant.
    spock = root / "spock"
    tests = spock / "crates/spock_gpu/tests"
    src = (tests / "parity.rs").read_text()
    native = '#[cfg(any(target_os = "macos", target_os = "linux"))]'
    if src.count(native) != 1:
        raise ValueError("packed parity test layout changed")
    (tests / "rule_cpu.rs").write_text(src.replace(native, "#[cfg(any())]"))

    def compare(out: Path):
        code, raw = command(spock, ["cargo", "+1.97", "test", "--profile", "gate", "--locked",
                                    "-p", "spock_gpu", "--test", "rule_cpu", "--", "--exact",
                                    PACKED_TEST], 1200, check=False)
        return parity(raw, code)
    return compare


def prepare(root: Path, work: Path, shard: str):
    if shard != "packed":
        examples = root / "spock/crates/spock_types/examples"
        shutil.copyfile(root / "tools/spock/ir_dump.rs", examples / "ir_dump.rs")
    if shard in ("walk", "packed"):
        compare = walks(root, work) if shard == "walk" else packed(root)
        (work / "baseline").mkdir()
        witness = compare(work / "baseline")
        if witness:
            raise ValueError(f"clean {shard} mismatch: {witness}")
        return compare
    return translation(root, work, shard)


def checkout(work: Path, head: str) -> Path:
    root = work / "checkout"
    command(work, ["git", "clone", "--quiet", "--local", "--no-checkout", ROOT, root])
    command(root, ["git", "checkout", "--quiet", "--detach", head])
    # No hardlinks into the caller's builds. Lake rechecks dependencies.
    for src in (ROOT / "formal").glob("*/.lake"):
        shutil.copytree(src, root / src.relative_to(ROOT), symlinks=True)
    return root


def run(shard: str, report: Path, rows: list[Mutant], expected: dict[str, str]) -> bool:
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    chosen = [m for m in rows if m.shard == shard]
    with report.open("x") as log, tempfile.TemporaryDirectory() as scratch:
        def emit(**data):
            line = json.dumps(dict(head=head, shard=shard, **data), ensure_ascii=False)
            print(line, flush=True)
            print(line, file=log, flush=True)

        work = Path(scratch)
        emit(plan=[m.id for m in chosen])
        try:
            root = checkout(work, head)
            if inventory(root) != rows:
                raise ValueError("working rules differ from HEAD")
            compare = prepare(root, work, shard)
        except (ValueError, OSError, subprocess.SubprocessError, KeyError) as exc:
            emit(baseline="error", detail=str(exc))
            return False
        emit(baseline="ok")
        ok = True
        for m in chosen:
            out = work / m.id
            out.mkdir()
            status, detail = trial(root, m, lambda: compare(out))
            accepted = passes(m.id, status, expected)
            emit(mutant=asdict(m), status=status, detail=detail,
                 expected_survivor=expected.get(m.id), accepted=accepted)
            ok &= accepted
        return ok


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--experimental", required=True, action="store_true")
    parser.add_argument("--shard", choices=SHARDS)
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    rows = inventory(ROOT)
    expected = ledger((ROOT / "ci/rule_survivors.txt").read_text(), {m.id for m in rows})
    if not args.shard and not args.report:
        for row in rows:
            print(json.dumps(asdict(row), ensure_ascii=False))
    elif args.shard and args.report:
        if not run(args.shard, args.report, rows, expected):
            raise SystemExit(1)
    else:
        parser.error("supply both --shard and a fresh --report")


if __name__ == "__main__":
    main()
