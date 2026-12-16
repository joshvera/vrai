"""Experimental translation-rule mutation. Only --shard builds anything."""
import argparse
from dataclasses import asdict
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
from rule_sites import Mutant, PIPELINE, inventory


ROOT = Path(__file__).resolve().parents[1]
SUITES = ("operators", "values", "ir", "walk", "packed")


def plan(rows: list[Mutant]) -> dict[str, list[Mutant]]:
    """Reuse a clean control for at most five mutations per 100-minute job."""
    jobs = {}
    if {m.suite for m in rows} != set(SUITES):
        raise ValueError("unexpected or empty suite")
    for suite in SUITES:
        group = sorted((m for m in rows if m.suite == suite), key=lambda m: m.id)
        for i in range(0, len(group), 5):
            name = suite if not i else f"{suite}-{i//5+1}"
            jobs[name] = group[i:i+5]
    return jobs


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
    except BuildError as exc:
        return "build-error", str(exc)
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
            # Return the fixture-led diagnostic, without libtest's assertion prefix.
            witness = line.removeprefix("assertion `left == right` failed: ")
            if re.fullmatch(r"inline/\w+: (counts|outcome) mismatch \(CPU vs PackedCpu\)", witness):
                return witness
    raise ValueError(f"no decisive packed comparison: {output[-1200:]}")


CARGO = ["cargo", "+1.97", "build", "--profile", "gate", "--locked"]
DUMP = Path("target/gate/examples")
FAST = ["specs_hour_clock__hc2", "specs_history_idioms__clean",
        "specs_increment_seq__seq_threads", "specs_lost_update__two_procs",
        ".._ci_rules_arithmetic_boundaries__boundaries", ".._ci_rules_declared_bounds__upper_bound"]


class BuildError(RuntimeError):
    """Compiler exited unsuccessfully. No comparison took place."""


def build(cwd: Path, argv: list[str], timeout=900) -> str:
    # Keep toolchain discovery, discard caller-supplied wrappers, flags, paths
    # and build settings. Cargo's target and intermediate dirs are independent.
    env = {k: os.environ[k] for k in ("HOME", "PATH", "USER", "LANG", "RUSTUP_HOME", "ELAN_HOME")
           if k in os.environ}
    cwd = cwd.resolve()
    env["TMPDIR"] = str(cwd)
    if argv[0] == "cargo":
        for directory in (cwd / "target", cwd / ".cargo-home"):
            if directory.is_symlink():
                raise ValueError(f"unsafe cargo output link: {directory}")
        target = str(cwd / "target")
        env.update(CARGO_HOME=str(cwd / ".cargo-home"), CARGO_TARGET_DIR=target,
                   CARGO_BUILD_TARGET_DIR=target, CARGO_BUILD_BUILD_DIR=target)
        argv = [*argv, "--target-dir", target]
    try:
        return command(cwd, argv, timeout, env=env)[1]
    except subprocess.CalledProcessError as exc:
        raise BuildError(str(exc)) from exc


def build_ir(spock: Path, dest: Path, specs: list[str]):
    build(spock, CARGO + ["-p", "spock_types", "--example", "ir_dump"])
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


# Only this rule admits an invalid Nat at the -1 boundary. Keep the
# ordinary typed sampler and its coverage counts unchanged.
NEGATIVE_NAT = "expr.minus-one.Model.tyOk.b6134e2427f5.1"


def nat_witness(output: str) -> str | None:
    lines = output.splitlines()
    if lines == ["Nat(-2) = false", "Nat(-1) = false", "Nat(0) = true"]:
        return None
    if lines == ["Nat(-2) = false", "Nat(-1) = true", "Nat(0) = true"]:
        return "Nat declared type at -1: expected false, translator true"
    raise ValueError(f"incomplete or unexpected Nat boundary: {output[-500:]}")


def negative_nat(root: Path) -> str | None:
    output = build(root / PIPELINE, ["lake", "env", "lean", "-j1", "scripts/NegativeNat.lean"])
    print(output, end="", flush=True)
    return nat_witness(output)


def translation(root: Path, work: Path, suite: str):
    """Freeze the graph and model inventory before mutating either translator."""
    spock = root / "spock"
    pipeline = root / PIPELINE / ".lake/build/bin/pipeline"
    specs = sorted(str(f.relative_to(spock)) for d in ["specs", "examples"]
                   for f in (spock / d).rglob("*.spock"))
    specs += ["../ci/rules/arithmetic_boundaries.spock", "../ci/rules/declared_bounds.spock"]
    graphs, ir, baseline = work / "graphs", work / "ir", work / "baseline"
    executable_only(root / PIPELINE)
    build(root / PIPELINE, ["lake", "build", "pipeline"], 1800)
    build(spock, CARGO + ["-p", "spock_types", "--example", "ast_dump"])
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
        if suite == "ir":
            current = out / "ir"
            build_ir(spock, current, specs)
        else:
            build(root / PIPELINE, ["lake", "build", "pipeline"], 900)
            if out.name == NEGATIVE_NAT:
                witness = negative_nat(root)
                if witness:
                    return witness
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
    # The clock exercises addition. The cat turns at next_box == BOXES,
    # distinguishing < from <= even when VM and machine code agree.
    specs = ["specs/hour_clock.spock", "specs/cat.spock"]
    ir = work / "ir"
    build_ir(spock, ir, specs)
    build(root / "formal/Cert", ["lake", "build", "spockwalk"], 1800)
    exe = root / "formal/Cert/.lake/build/bin/spockwalk"
    names = {f"specs_hour_clock__{model}" for model in ("hc", "hc2", "live")}
    names.update({"specs_cat__odd_boxes", "specs_cat__even_boxes"})

    def compare(out: Path):
        build(spock, CARGO + ["-p", "spock_engine", "--example", "walk_dump"])
        machine, vm = out / "machine", out / "vm"
        for directory in (machine, vm):
            directory.mkdir()
            env = os.environ.copy()
            env.pop("SPOCK_VM", None)
            if directory == vm:
                env["SPOCK_VM"] = "1"
            command(spock, [DUMP / "walk_dump", directory, "20", "40", *specs], 120, env=env)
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


def packed_binary(log: str, spock: Path) -> Path:
    binaries = []
    for line in log.splitlines():
        if line.startswith("{"):
            msg = json.loads(line)
            if (msg.get("reason") == "compiler-artifact" and msg["target"]["name"] == "rule_cpu"
                    and msg.get("executable")):
                binaries.append(Path(msg["executable"]).resolve(strict=True))
    if len(binaries) != 1 or not binaries[0].is_relative_to(spock.resolve() / "target"):
        raise ValueError("expected one scratch-local rule_cpu executable")
    return binaries[0]


PACKED_CASES = ["inline/lost_update_viol", "inline/int_auto_widen_300", "inline/deadlock",
                "inline/bitset64_step_prop", "inline/slab_84bit"]


def replay_flags(output: str, witness: str | None) -> dict[str, bool]:
    # A failing assertion terminates the test at the named fixture.
    cases = PACKED_CASES
    if witness is not None:
        label = witness.split(":", 1)[0]
        cases = cases[:cases.index(label) + 1]
    records = [line for line in output.splitlines() if line.startswith("rule-replay ")]
    if len(records) != len(cases):
        raise ValueError(f"incomplete packed replay flags: {records}")
    flags = {}
    for label, line in zip(cases, records):
        if line not in (f"rule-replay {label} true", f"rule-replay {label} false"):
            raise ValueError(f"expected packed replay flag for {label}, got {line}")
        flags[label] = line.endswith(" true")
    return flags


def packed(root: Path, replay: dict[str, bool]):
    # Hosted Linux has no CUDA device. Stage the CPU half of the existing parity
    # test in the disposable checkout, identically for control and mutant.
    spock = root / "spock"
    tests = spock / "crates/spock_gpu/tests"
    src = (tests / "parity.rs").read_text()
    native = '#[cfg(any(target_os = "macos", target_os = "linux"))]'
    checked = "GpuCheckResult::Checked { report, .. } => report,"
    observed = """GpuCheckResult::Checked { report, replayed_on_cpu, .. } => {
            eprintln!("rule-replay {label} {replayed_on_cpu}");
            report
        },"""
    if src.count(native) != 1 or src.count(checked) != 1:
        raise ValueError("packed parity test layout changed")
    staged = src.replace(native, "#[cfg(any())]").replace(checked, observed)
    (tests / "rule_cpu.rs").write_text(staged)

    def compare(out: Path):
        log = build(spock, ["cargo", "+1.97", "test", "--profile", "gate", "--locked",
                            "-p", "spock_gpu", "--test", "rule_cpu", "--no-run",
                            "--message-format=json-render-diagnostics"], 1200)
        # Run only the just-built libtest. A compiler exit 101 cannot be a kill.
        binary = packed_binary(log, spock)
        code, raw = command(spock, [binary, "--exact", PACKED_TEST, "--show-output"], 120, check=False)
        witness = parity(raw, code)
        replay.update(replay_flags(raw, witness))
        return witness
    return compare


def prepare(root: Path, work: Path, suite: str, replay: dict[str, bool]):
    if suite != "packed":
        examples = root / "spock/crates/spock_types/examples"
        shutil.copyfile(root / "tools/spock/ir_dump.rs", examples / "ir_dump.rs")
    if suite in ("walk", "packed"):
        compare = walks(root, work) if suite == "walk" else packed(root, replay)
        (work / "baseline").mkdir()
        witness = compare(work / "baseline")
        if witness:
            raise ValueError(f"clean {suite} mismatch: {witness}")
        return compare
    return translation(root, work, suite)


def checkout(work: Path, head: str) -> Path:
    root = work / "checkout"
    env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
    command(work, ["git", "clone", "--quiet", "--no-hardlinks", "--no-checkout", ROOT, root], env=env)
    command(root, ["git", "checkout", "--quiet", "--detach", head], env=env)
    # No hardlinks into the caller's builds. Lake rechecks dependencies.
    for src in (ROOT / "formal").glob("*/.lake"):
        dest = root / src.relative_to(ROOT)
        if src.is_symlink() or not dest.resolve().is_relative_to(root.resolve()):
            raise ValueError(f"unsafe cache link: {src}")
        shutil.copytree(src, dest, symlinks=True)
        for entry in dest.rglob("*"):
            if entry.is_symlink():
                try:
                    resolved = entry.resolve(strict=True)
                except (RuntimeError, OSError) as exc:
                    raise ValueError(f"broken cache link: {entry}") from exc
                if not resolved.is_relative_to(dest.resolve()):
                    raise ValueError(f"escaping cache link: {entry}")
    return root


def run(shard: str, report: Path, rows: list[Mutant], expected: dict[str, str]) -> bool:
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    chosen = plan(rows)[shard]
    with report.open("x") as log, tempfile.TemporaryDirectory() as scratch:
        replay = {}

        def emit(**data):
            if replay:
                data["replayed_on_cpu"] = replay.copy()
                replay.clear()
            line = json.dumps(dict(head=head, shard=shard, **data), ensure_ascii=False)
            print(line, flush=True)
            print(line, file=log, flush=True)

        work = Path(scratch)
        emit(plan=[m.id for m in chosen])
        try:
            root = checkout(work, head)
            if inventory(root) != rows:
                raise ValueError("working rules differ from HEAD")
            compare = prepare(root, work, chosen[0].suite, replay)
            if any(m.id == NEGATIVE_NAT for m in chosen) and negative_nat(root):
                raise ValueError("clean Nat predicate admitted -1")
        except BuildError as exc:
            emit(baseline="build-error", detail=str(exc))
            return False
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
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--shard")
    mode.add_argument("--plan", action="store_true")
    mode.add_argument("--exclusions", action="store_true")
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    excluded = []
    rows = inventory(ROOT, excluded)
    jobs = plan(rows)
    expected = ledger((ROOT / "ci/rule_survivors.txt").read_text(), {m.id for m in rows})
    if args.shard is not None or args.report is not None:
        if args.shard not in jobs or not args.report:
            parser.error("supply a shard from --plan and a fresh --report")
        if not run(args.shard, args.report, rows, expected):
            raise SystemExit(1)
    elif args.plan:
        print(json.dumps(list(jobs)))
    elif args.exclusions:
        for entry in excluded:
            print(json.dumps(entry, ensure_ascii=False))
    else:
        assignment = {m.id: name for name, group in jobs.items() for m in group}
        for row in rows:
            print(json.dumps(dict(shard=assignment[row.id], **asdict(row)), ensure_ascii=False))


if __name__ == "__main__":
    main()
