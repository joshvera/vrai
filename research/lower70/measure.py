"""One hosted job. Never modify or reuse a production build."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from analysis import report

REVS = {
    "A": "69105d4cccb50cc1aef8f5cc6bc5f3d71b16564e",
    "M": "7d3b410b9cd6c810dd559f58ace3dce9365797a0",
    "B": "6f3a1b098f9bf2b88311992d28d00aeac6756d9c",
}
OUT = Path("lower70-results")
LOWER = "spock/crates/spock_types/src/lower.rs"
MARK = "lower70_ns="
TIMER = """
    struct LowerTimer(std::time::Instant);
    impl Drop for LowerTimer {
        fn drop(&mut self) {
            eprintln!("lower70_ns={}", self.0.elapsed().as_nanos());
        }
    }
    let _timer = std::env::var_os("SPOCK_LOWER70").map(|_| LowerTimer(std::time::Instant::now()));
"""


def instrument(source: str) -> str:
    start = source.index("pub(crate) fn lower_files(")
    body = source.index(") -> Result<crate::Loaded, Vec<Diagnostic>> {", start)
    pos = source.index("\n", body)
    if MARK in source or not source[pos:].startswith("\n    let one = "):
        raise ValueError("unexpected lower_files body")
    return source[:pos] + TIMER + source[pos:]


def binary(root: Path, arm: str) -> Path:
    return root / arm / "spock/target/release/spock"


def executable_digests(root: Path) -> dict[str, str]:
    digests = {}
    for arm in REVS:
        with binary(root, arm).open("rb") as stream:
            digests[arm] = hashlib.file_digest(stream, "sha256").hexdigest()
    return digests


def prepare(root: Path) -> None:
    for arm, sha in REVS.items():
        tree = root / arm
        tree.mkdir()
        with tempfile.TemporaryFile() as archive:
            subprocess.run(["git", "--no-replace-objects", "archive", sha, "spock"], stdout=archive, check=True)
            archive.seek(0)
            subprocess.run(["tar", "-xf", "-", "-C", tree], stdin=archive, check=True)
        if arm == "B":
            # Only this disposable copy of perf.py drives all three arms. The
            # diagnostic tail can drop some or all timers before CLI warnings.
            harness = tree / "spock/bench/perf/perf.py"
            text = harness.read_text()
            stderr = 'err.read().decode(errors="replace")'
            tail = stderr + "[-2000:]"
            if text.count(tail) != 1:
                raise ValueError("unexpected pinned perf.py stderr capture")
            harness.write_text(text.replace(tail, stderr))
        source = tree / LOWER
        source.write_text(instrument(source.read_text()))
        subprocess.run(["cargo", "+1.97", "build", "--release", "--locked", "-j2",
                        "-p", "spock-cli"], cwd=tree / "spock", check=True)


def schedule(candidate: str):
    yield -1, ("A", candidate)
    for pair in range(10):
        yield pair, ("A", candidate) if pair % 2 == 0 else (candidate, "A")


def lowering(stderr: str) -> float:
    ns = [int(line.removeprefix(MARK)) for line in stderr.splitlines()
          if line.startswith(MARK)]
    if not ns or min(ns) <= 0:
        raise ValueError(f"invalid lowering timer: {stderr}")
    return sum(ns) / 1e9


def successful_check(run: dict) -> bool:
    # perf.one projects absent fields to None. Validate before comparing answers,
    # since JSON booleans and floats can compare equal to integer counts.
    answer = run.get("answer")
    common = run.get("common")
    if (run.get("code") != 0 or not isinstance(common, dict) or common.get("passed") is not True
            or not isinstance(answer, dict) or answer.get("outcome") != {"kind": "ok"}
            or answer.get("trace") != []):
        return False
    for field, bits in (("distinct", 64), ("generated", 64), ("depth", 32)):
        value = answer.get(field)
        if type(value) is not int or not 0 <= value < 2**bits:
            return False
    return True


def measure(root: Path, raw):
    corpus = root / "B/spock"
    sys.path.insert(0, str(corpus / "bench/perf"))
    import perf

    models = perf.parse_models(corpus / "bench/perf/models.txt", str(corpus))
    if len({m["name"] for m in models}) != 14 or len(models) != 14:
        raise ValueError("unexpected corpus")
    engines = {arm: perf.parse_engine(f"{arm}={binary(root, arm)},SPOCK_LOWER70=1")
               for arm in REVS}
    cells = {}
    for model in models:
        for workers in (1, 4):
            expected = None
            for candidate in ("B", "M"):
                key = (candidate, model["name"], workers)
                print(key, flush=True)
                cells[key] = []
                for pair, order in schedule(candidate):
                    runs = {}
                    for arm in order:
                        run = perf.one(engines[arm], model, workers, 900, perf.ANSWER_KEYS)
                        command = perf.spock_command(engines[arm], model, workers)
                        print(json.dumps(dict(candidate=candidate, model=model["name"],
                                              command=command, env=engines[arm]["env"],
                                              workers=workers, pair=pair, arm=arm, run=run)),
                              file=raw, flush=True)
                        if not successful_check(run):
                            raise ValueError(f"failed check {key} pair {pair} arm {arm}: {run}")
                        answer = run["answer"]
                        if expected is None:
                            expected = answer
                        if answer != expected:
                            raise ValueError(f"answer mismatch {key}: {answer} != {expected}")
                        runs[arm] = (lowering(run["err"]), run["wall"], run["rss_mb"])
                        if min(runs[arm]) <= 0:
                            raise ValueError(f"invalid measurement {key}")
                    if pair >= 0:
                        cells[key].append((runs["A"], runs[candidate]))
    return cells


if __name__ == "__main__":
    metadata = dict(revisions=REVS, harness=subprocess.check_output(
        ["git", "--no-replace-objects", "rev-parse", "HEAD"], text=True).strip(), python=sys.version,
        cpu=Path("/proc/cpuinfo").read_text().split("\n\n")[0], cpus=os.cpu_count(),
        rust=subprocess.check_output(["rustc", "+1.97", "-Vv"], text=True))
    with tempfile.TemporaryDirectory() as directory:
        workspace = Path(directory)
        prepare(workspace)
        metadata["executable_sha256"] = executable_digests(workspace)
        (OUT / "machine.json").write_text(json.dumps(metadata, indent=2))
        with (OUT / "pairs.jsonl").open("x") as stream:
            cells = measure(workspace, stream)
        (OUT / "report.md").write_text(report(cells))
