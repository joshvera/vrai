"""Experimental Tally fixtures for M1 capture, sealing and M2 offline confirmation."""

import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

from adapter import FAULTS, SEED, same

HERE = Path(__file__).resolve().parent
M1_REVISION = "a873ca6dd229652c11bc341caaf39156138a637b"
M1_SHA256 = "51dfe6af02f1db23bf4b7b982057f8b7dfff11cf5b0e1fb777ef179ee0c45f0b"
M1_RUST = "1.97.1"
WITNESSES = "504d2b74dcc373e1129f993cf6a9485105baae51"
DEMO = "da4931ad03b810457f62f8916c62d5cfbbe9c7b9"
MODEL_SHA = "a80d02275b3014bfd7214e5394eed9ce05e13fb38cd2c05d8b37733c5d42d7d0"
PYTHON_SHA = "c8a41706db062af069cf32b388a29eb2879b810d2d8dd4a5fd5bda3d163132ac"
BACKEND, CLIENT, CLEAN = "recorded-backend", "synthetic-client", "synthetic-clean"
TRACE_SHA = {
    BACKEND: "c77a4798f1b3adb018cce43dc8fb81348735242d5e4aa64271dfd49ac770dd57",
    CLIENT: "f590de9b13cf4e06bcb1a94eef4611259224546c0408bbbbb68572989013f164",
    CLEAN: "4b15c32cdbce0f0674efe7a31202e0b34d4a1cab53bfa1b53c4937e927160835",
}
FIELDS = ["store.total", "store.counts", "local", "sent", "ack", "display", "net.pending"]
REQUIRED_CONTROLS = {
    "missing-divergent", "missing-clean", "encoder-missing-display",
    "reordered", "partial-done", "wrong-differences",
}
ENV = {key: value for key, value in os.environ.items() if not key.startswith("SPOCK_")}
ENV.update(GIT_NO_REPLACE_OBJECTS="1", PYTHONOPTIMIZE="2")
PYTHON = Path(sys.executable).resolve()


class Rejected(ValueError):
    def __init__(self, phase: str, message: str):
        super().__init__(message)
        self.phase = phase


def require(phase: str, ok: bool, message: str) -> None:
    if not ok:
        raise Rejected(phase, message)


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def pin(path: Path, expected: str) -> Path:
    path = path.resolve(strict=True)
    same(f"SHA-256 of {path}", digest(path.read_bytes()), expected)
    print(f"SHA-256 {expected}  {path}", flush=True)
    return path


def git(repo: Path, *args: str) -> bytes:
    return subprocess.check_output(["git", "-C", repo, *args], env=ENV, timeout=20)


def load_inputs(repo: Path, demo: Path) -> tuple[bytes, dict[str, bytes]]:
    backend = git(repo, "show", f"{WITNESSES}:research/tally-witnesses/backend-867.jsonl")
    prefix, last = backend.rsplit(b"\n", 1)
    row = json.loads(last)
    row["state"].update(store={"counts": [2, 0], "total": 2}, display=[2, 0])
    client = prefix + b"\n" + json.dumps(row, separators=(",", ":")).encode()
    row["state"]["ack"] = [2, 0]
    clean = prefix + b"\n" + json.dumps(row, separators=(",", ":")).encode()
    traces = {BACKEND: backend, CLIENT: client, CLEAN: clean}
    for name, data in traces.items():
        same(f"{name} trace SHA-256", digest(data), TRACE_SHA[name])
    model = git(demo, "show", f"{DEMO}:model/sync.spock")
    same("model SHA-256", digest(model), MODEL_SHA)
    return model, traces


def misses(name: str) -> list[dict]:
    def step(count: int, pending: list) -> dict:
        return {"action": "State::deliver", "args": [0, count], "state": {
            "store": {"total": 2, "counts": [2, 0]}, "delivered": [2, 0], "local": [3, 0],
            "sent": [2, 0], "ack": [2, 0], "display": [2, 0], "peak": [2, 0],
            "net": {"pending": pending},
        }}

    ack = {"path": "ack", "seen": [1, 0], "spec": [2, 0]}
    store = {"path": "store", "seen": {"total": 1, "counts": [1, 0]},
             "spec": {"total": 2, "counts": [2, 0]}}
    diffs = [store, ack, {**ack, "path": "display"}] if name == BACKEND else [ack]
    return [{"from": step(2, [[0, 1]]), "why": {
        "kind": "differs", "step": step(1, []), "differences": diffs,
    }}]


def stream(checker: Path, root: Path, fault: str) -> tuple[int, int]:
    drive = [checker, "trace", "drive", "model/sync.spock", "--model", "system",
             "--seeds", str(SEED), "--steps", "16", "--max-states", "1000000",
             "--require-fields", ",".join(FIELDS), "--capture", "sealed"]
    with (root / "drive.stderr").open("wb") as log, (root / "adapter.stderr").open("wb") as errors:
        checker_process = subprocess.Popen(drive, cwd=root, stdin=subprocess.PIPE,
                                           stdout=subprocess.PIPE, stderr=log, env=ENV)
        try:
            with subprocess.Popen([PYTHON, "-OOB", "adapter.py", fault], cwd=root,
                                  stdin=checker_process.stdout, stdout=checker_process.stdin,
                                  stderr=errors, env=ENV) as adapter_process:
                checker_process.stdin.close()
                checker_process.stdout.close()
                try:
                    adapter_exit = adapter_process.wait(timeout=30)
                finally:
                    if adapter_process.poll() is None:
                        adapter_process.kill()
            checker_exit = checker_process.wait(timeout=30)
        finally:
            if checker_process.poll() is None:
                checker_process.kill()
                checker_process.wait()
    print(f"drive={checker_exit} adapter={adapter_exit}", flush=True)
    return checker_exit, adapter_exit


def finalize(checker: Path, root: Path, exits: tuple[int, int], terminal: bytes,
             name: str) -> subprocess.CompletedProcess[bytes]:
    stderr = (root / "drive.stderr").read_text().splitlines()
    tokens = [line[8:] for line in stderr if re.fullmatch(r"capture [0-9a-f]{64}", line)]
    receipt = {
        "done_count": int(bool(terminal)), "eof": bool(terminal),
        "checker_exit": exits[0], "adapter_exit": exits[1],
        "capture": tokens[0] if len(tokens) == 1 else "", "reset": "fixture-zero/1",
        "reset_ok": True, "checker_revision": M1_REVISION, "rust": M1_RUST,
        "driver": {"name": "tally-recorded-python", "source": ["adapter.py"], "binary": str(PYTHON)},
        "target": {"repo": "https://github.com/vrai-lang/vrai", "revision": WITNESSES,
                   "tree": ["trace.jsonl"], "backend": name, "editable": "trace.jsonl",
                   "binary": str(PYTHON)},
        "runtime": {"platform": sys.platform, "dependencies": [], "bug_flag": False,
                    "fixtures": [name, "deterministic playback; no Swift process"]},
        "mapping": "tally-system/1", "mapping_sources": ["adapter.py"], "fields": FIELDS,
    }
    host = json.dumps(receipt).encode()
    # Keep the received raw inner done token. If delivery failed, supply no done evidence.
    wire = (terminal[:-2] + b"," if terminal else b'{"done":null,') + host[1:]
    result = subprocess.run([checker, "trace", "experimental-finalize", "sealed"], cwd=root,
                            input=wire, capture_output=True, timeout=30, env=ENV)
    (root / "finalize.stdout").write_bytes(result.stdout)
    (root / "finalize.stderr").write_bytes(result.stderr)
    print(f"finalize={result.returncode} {result.stderr.decode().strip()}", flush=True)
    return result


def verify_report(name: str, report: dict) -> None:
    matched = 17 if name == CLEAN else 16
    outcome = {"kind": "matches"} if name == CLEAN else {
        "kind": "diverges", "line": 17, "misses": misses(name),
    }
    expected = {"version": 3, "mode": "trace", "search": "breadth_first", "model": "system",
                "matched": matched, "unchecked": [], "outcome": outcome}
    try:
        same("batch header", {key: report[key] for key in expected if key != "outcome"},
             {key: expected[key] for key in expected if key != "outcome"})
        same("batch outcome", report["outcome"], outcome)
        same("behavior lines", [step["line"] for step in report["behavior"]],
             list(range(1, matched + 1)))
    except ValueError as error:
        raise Rejected("report", str(error)) from error
    paths = [diff["path"] for miss in outcome.get("misses", []) for diff in miss["why"]["differences"]]
    print(f"batch exit={0 if name == CLEAN else 14} matched={matched} kind={outcome['kind']} "
          f"line={outcome.get('line')} differences={paths}")


def capture(checker: Path, root: Path, model: bytes, trace: bytes, name: str, fault: str = "") -> str:
    print(f"{name} fault={fault or 'none'}", flush=True)
    root.mkdir(mode=0o700)
    (root / "model").mkdir()
    (root / "model/sync.spock").write_bytes(model)
    (root / "trace.jsonl").write_bytes(trace)
    shutil.copyfile(HERE / "adapter.py", root / "adapter.py")
    exits = stream(checker, root, fault)
    terminal_path = root / "terminal.jsonl"
    terminal = terminal_path.read_bytes() if terminal_path.exists() else b""
    requests = (root / "requests.jsonl").read_bytes().splitlines(keepends=True)
    sealed = root / "sealed"
    pending = root / ".sealed.pending"
    if not terminal:
        last_size = len(requests[-1]) if requests else 0
        if fault == "partial-done":
            same("incomplete delivery evidence", [*exits, last_size, len(requests), pending.is_file()],
                 [14, 150, 16, 19, True])
        result = finalize(checker, root, exits, terminal, name)
        require("finalization", result.returncode == 150 and not result.stdout and not sealed.exists(),
                "incomplete delivery published a package")
        same("incomplete receipt rejection", result.stderr.decode().strip(),
             "spock trace experimental-finalize: need a successful reset, one done, EOF and both exits 14")
        raise Rejected("delivery", f"no complete terminal, final read bytes={last_size}, pending={pending.exists()}")
    same("terminal frame", terminal.startswith(b'{"done":{') and terminal.endswith(b"}}\n"), True)
    terminals = [raw for raw in requests if "done" in json.loads(raw)]
    same("exactly one terminal, received last", terminals == [terminal] and requests[-1] == terminal, True)
    done = json.loads(terminal)["done"]
    rows = [json.loads(line) for line in trace.splitlines()]
    package_id = ""
    if name == CLEAN:
        same("clean drive and adapter exits", list(exits), [0, 0])
        same("clean steps", {key: done[key] for key in ("seeds_run", "steps", "taken", "refused", "unsupported")},
             {"seeds_run": 1, "steps": 16, "taken": dict(Counter(row["action"] for row in rows[1:])),
              "refused": 0, "unsupported": 0})
        same("clean has no staging or seal", pending.exists() or sealed.exists(), False)
    else:
        same("divergent drive and adapter exits", list(exits), [14, 14])
        if fault == "reordered":
            same("swapped replies diverge on the first delivery", done["step"], 15)
        require("failure-prefix", type(done["step"]) is int and done["step"] == 16,
                f"expected step 16 (line 17), got step {done['step']} (line {done['step'] + 1})")
        inputs = [{key: row[key] for key in ("action", "args")} for row in rows[1:]]
        same("terminal input prefix", [done["failure"], done["seed"], done["inputs"]],
             ["conformance", SEED, inputs])
        same("pending before finalize", pending.is_file() and not sealed.exists(), True)
        result = finalize(checker, root, exits, terminal, name)
        if result.returncode != 0:
            require("finalizer-contract", result.returncode == 150 and not result.stdout and not sealed.exists(),
                    f"unexpected finalizer exit {result.returncode} or publication")
            if fault == "missing-divergent":
                same("partial Tally state rejection", result.stderr.decode().strip(),
                     "spock trace experimental-finalize: invalid Tally observation")
            raise Rejected("finalization", result.stderr.decode().strip())
        package_id = result.stdout.decode().strip()
        same("external package ID format", bool(re.fullmatch(r"[0-9a-f]{64}", package_id)), True)
        same("sealed layout", sorted(str(path.relative_to(sealed)) for path in sealed.rglob("*") if path.is_file()),
             ["done.json", "manifest.json", "model/sync.spock", "report.json"])
        same("pending removed after finalize", pending.exists(), False)
        same("received done bytes sealed verbatim", (sealed / "done.json").read_bytes() == terminal[8:-2], True)
        manifest = json.loads((sealed / "manifest.json").read_bytes())
        expected = {"mapping": "tally-system/1", "model": "system", "fields": FIELDS,
                    "bindings": {"Net": "Lossy", "Store": "Tally"}, "devices": [0, 1], "counts": [0, 3],
                    "seed": SEED, "applies": 16, "events": 17, "step": 16, "line": 17,
                    "receipt": {"checker_exit": 14, "adapter_exit": 14, "batch_exit": 14,
                                "done_count": 1, "eof": True}}
        same("sealed manifest fields", {key: manifest[key] for key in expected}, expected)
        verify_report(name, json.loads((sealed / "report.json").read_bytes()))
        same("captured observations", [json.loads(line) for line in done["trace"].splitlines()], rows)
        same("sealed model SHA-256", digest((sealed / "model/sync.spock").read_bytes()), MODEL_SHA)
    observed = [json.loads(line) for line in (root / "replies.jsonl").read_bytes().splitlines()]
    require("observations", len(observed) == len(rows), f"expected 17 replies, got {len(observed)}")
    for index, (actual, row) in enumerate(zip(observed, rows, strict=True)):
        # The pinned row, independent of the adapter's wire encoder, defines the observation.
        expected = {"state": row["state"]}
        if index:
            expected["applied"] = "took"
        try:
            same(f"reply at row {index + 1}", actual, expected)
        except ValueError as error:
            raise Rejected("observations", str(error)) from error
    if name == CLEAN:
        batch = subprocess.run([checker, "trace", "check", "model/sync.spock", "-", "--root", "model",
                                "--model", "system", "--json", "--max-states", "1000000"],
                               cwd=root, input=trace, capture_output=True, timeout=30, env=ENV)
        same("clean batch exit", batch.returncode, 0)
        (root / "clean-report.json").write_bytes(batch.stdout)
        verify_report(name, json.loads(batch.stdout))
    return package_id


def rejection(error: Rejected, root: Path) -> None:
    print(f"rejected phase={error.phase}: {error}", flush=True)
    # A mismatched witness can be a valid M1 seal. Keep it out of the export.
    if (root / "sealed").exists():
        (root / "quarantined-report.json").write_bytes((root / "sealed/report.json").read_bytes())
        shutil.rmtree(root / "sealed")
    (root / "rejection.json").write_text(json.dumps({"phase": error.phase, "message": str(error)}))


def run_capture(mode: str, checker: Path, sha: str, demo: Path, output: Path, fault: str) -> int:
    same("required control names", sorted(FAULTS), sorted(REQUIRED_CONTROLS))
    same("M1 checker argument SHA-256", sha, M1_SHA256)
    checker = pin(checker, M1_SHA256)
    repo = Path.cwd()
    if mode in ("red", "probe"):
        same("red control checkout HEAD", git(repo, "rev-parse", "HEAD").decode().strip(), M1_REVISION)
        same("red checkout tracked status", git(repo, "status", "--porcelain", "-uno").decode(), "")
    model, traces = load_inputs(repo, demo)
    if mode == "probe":
        name, _ = FAULTS[fault]
        try:
            capture(checker, output, model, traces[name], name, fault)
        except Rejected as error:
            rejection(error, output)
            return 1
        return 0
    output.mkdir(mode=0o700)
    if mode == "red":
        for fault, (_, phase) in FAULTS.items():
            child = subprocess.run([PYTHON, "-OOB", __file__, "--experimental", "probe", checker,
                                    sha, demo, output / fault, fault], env=ENV, timeout=90)
            print(f"red {fault}: exit={child.returncode}", flush=True)
            same("red exit", child.returncode, 1)
            same("red rejection phase", json.loads((output / fault / "rejection.json").read_bytes())["phase"], phase)
        print(f"red controls={len(FAULTS)}")
        return 0
    ids = {name: capture(checker, output / name, model, trace, name) for name, trace in traces.items()}
    for fault, (name, phase) in FAULTS.items():
        root = output / fault
        try:
            capture(checker, root, model, traces[name], name, fault)
        except Rejected as error:
            same("negative-control rejection phase", error.phase, phase)
            rejection(error, root)
        else:
            raise ValueError(f"fault accepted: {fault}")
    relocated = output / "relocated"
    relocated.mkdir()
    exported = {name: ids[name] for name in (BACKEND, CLIENT)}
    for name, package_id in exported.items():
        (output / name / "sealed").rename(relocated / name)
        print(f"export {name} manifest BLAKE3-256={package_id}")
    (output / "ids.json").write_text(json.dumps(exported, indent=2) + "\n")
    print(f"fixtures={len(ids)} controls={len(FAULTS)} exports={len(exported)}")
    return 0


def replay(reader: Path, reader_sha: str, checker: Path, checker_sha: str, output: Path) -> int:
    reader, checker = pin(reader, reader_sha), pin(checker, checker_sha)
    ids = json.loads((output / "ids.json").read_bytes())
    same("relocated cases", sorted(ids), sorted([BACKEND, CLIENT]))
    empty = output / "reader-cwd"
    empty.mkdir()
    for name, package_id in ids.items():
        package = output / "relocated" / name
        result = subprocess.run([reader, "trace", "experimental-replay", package, "--package-id",
                                 package_id, "--checker", checker], cwd=empty, capture_output=True,
                                timeout=30, env=ENV)
        (output / f"{name}.m2.json").write_bytes(result.stdout)
        (output / f"{name}.m2.stderr").write_bytes(result.stderr)
        print(f"M2 {name}: exit={result.returncode} {result.stderr.decode().strip()}", flush=True)
        same("M2 exit", result.returncode, 14)
        done = json.loads((package / "done.json").read_bytes())
        verdict = json.loads(result.stdout)
        same("M2 verdict", verdict, {
            "version": 1, "phase": "offline", "package_id": package_id,
            "kind": "implementation_divergence", "line": 17,
            "actual": json.loads(done["trace"].splitlines()[-1]), "misses": misses(name),
        })
        print(f"M2 {name}: {verdict['kind']} line={verdict['line']}")
    print(f"M2 confirmations={len(ids)}")
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--experimental", required=True, action="store_true")
    commands = parser.add_subparsers(dest="mode", required=True)
    for mode in ("capture", "red", "probe", "replay"):
        sub = commands.add_parser(mode)
        if mode == "replay":
            sub.add_argument("reader", type=Path)
            sub.add_argument("reader_sha")
        sub.add_argument("checker", type=Path)
        sub.add_argument("sha")
        if mode != "replay":
            sub.add_argument("demo", type=Path)
        sub.add_argument("output", type=Path)
        if mode == "probe":
            sub.add_argument("fault", choices=FAULTS)
    args = parser.parse_args()
    same("Python optimization", sys.flags.optimize, 2)
    pin(PYTHON, os.environ.get("TALLY_PYTHON_SHA256", PYTHON_SHA))
    print(f"Python {sys.version.split()[0]} optimize=2", flush=True)
    if args.mode == "replay":
        return replay(args.reader, args.reader_sha, args.checker, args.sha, args.output.resolve())
    return run_capture(args.mode, args.checker, args.sha, args.demo.resolve(), args.output.resolve(),
                       getattr(args, "fault", ""))


if __name__ == "__main__":
    sys.exit(main())
