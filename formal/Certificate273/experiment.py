"""Experimental #273. Use only a new private scratch directory for generated modules."""

import argparse
import json
import os
import subprocess
import sys
from pathlib import Path
from time import perf_counter

from binding import CAPTURE, ENTRY, REFERENCE, Files, bind, manifest, read, require, seal, sha

HERE = Path(__file__).resolve().parent
AXIOMS = "[propext, Classical.choice, Quot.sound]"


def lean(out: Path, *args: str, data: bytes = b"") -> bytes:
    # Never load modules from a candidate or capture directory.
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(out), os.environ["LEAN_PATH"]]))
    result = subprocess.run(["lean", *args], cwd=HERE, env=env, input=data,
                            stdout=subprocess.PIPE, timeout=30)
    if result.returncode:
        raise ValueError(result.stdout.decode(errors="replace"))
    return result.stdout


def compile_module(out: Path, module: str) -> str:
    source = out if module in ("Pin", "Supplied") else HERE
    if "." in module:
        source = HERE.parent
    path = Path(*module.split("."))
    target = (out / path).with_suffix(".olean")
    target.parent.mkdir(parents=True, exist_ok=True)
    start = perf_counter()
    print(f"Compiling {module} from {path}.lean", flush=True)
    log = lean(out, "-j1", "-R", str(source), "-o", str(target),
               str((source / path).with_suffix(".lean"))).decode()
    require(target.is_file(), f"missing output for {module}")
    (out / f"{module}.log").write_text(log)
    print(log, end="")
    print(f"Compiled {module} in {perf_counter() - start:.4f}s", flush=True)
    return log


def prove(out: Path, module: str, *names: str) -> None:
    log = compile_module(out, module)
    expected = [f"'Certificate273.{name}' depends on axioms: {AXIOMS}" for name in names]
    require(log.splitlines() == expected, f"unexpected Lean output for {module}: {log}")


def prove_bridge(out: Path) -> None:
    prove(out, "Certificate273.Bridge", "node_eq", "node_mem", "initial_mem", "successor_mem",
          "reachable_run", "closure_covers", "irReach_mem", "irSafe_of_closure", "cover_sound")


def round_trip(out: Path, raw: bytes) -> None:
    # SpockIR.Program drops only files and spans in this export. Compare
    # the compiled term back to the input, preserving JSON types.
    expected = json.loads(raw, object_hook=lambda item: {k: v for k, v in item.items() if k != "span"})
    del expected["files"]
    actual = json.loads(lean(out, "--run", "Evidence.lean", "encode"))
    require(json.dumps(actual, sort_keys=True) == json.dumps(expected, sort_keys=True),
            "decoded program differs from pinned IR")


def write_candidate(root: Path, transcript: bytes, states: bytes) -> None:
    root.mkdir()
    (root / "states.json").write_bytes(states)
    (root / "seal.sha256").write_bytes(seal(transcript, states))


def validate(out: Path, root: Path, transcript: bytes, *, negative: bool = False) -> None:
    files = read(root, {"states.json", "seal.sha256"})
    states = files["states.json"]
    require(files["seal.sha256"] == seal(transcript, states), "candidate seal")
    decoded = lean(out, "--run", "Evidence.lean", "decode", data=states)
    hint, _, term = decoded.partition(b"\n")
    require(hint in (b"true", b"false"), "decoder output")
    (out / "Supplied.lean").write_bytes(term)
    prove(out, "Supplied")
    if hint == b"false":
        prove(out, "Reject", "rejected")
        require(negative, "Lean proved check ctx supplied = false")
    else:
        prove(out, "Accept", "loaded", "requested", "accepted", "certificate", "safety")
        require(not negative, "accepted incomplete candidate")


def binding_controls(reference: Files, capture: Files) -> None:
    run = json.loads(reference["receipt.json"])["run_id"]
    for name, old, new, reason in [
        ("request.json", b'"workers": 1', b'"workers": 2', "request"),
        ("request.json", b"State::no_lost_update", b"State::terminated", "request"),
        ("build.json", b"64933234", b"74933234", "executable pin"),
        (ENTRY, b"self.x == ", b"self.x != ", "source"),
        ("graph.json", b"one_proc", b"two_procs", "graph"),
        ("ir.json", b'"invariants":[0]', b'"invariants":[]', "ir"),
        ("report.json", b'"kind":"ok"', b'"kind":"error"', "report"),
        ("report.json", b'"unchecked":[]', b'"unchecked":["State::no_lost_update"]', "report"),
        ("exit", b"0", b"1", "completion"),
        ("evidence.json", run.encode(), b"0" * 64, "receipt"),
    ]:
        require(old in capture[name], "missing mutation target")
        altered = {**capture, name: capture[name].replace(old, new)}
        altered["manifest.bin"] = manifest(run, altered)
        try:
            bind(reference, altered)
        except ValueError as error:
            require(str(error) == reason, str(error))
            print(f"rejected resealed {name} ({reason})")
        else:
            raise ValueError(f"accepted altered {name}")


def omissions(out: Path, transcript: bytes, states: bytes) -> None:
    rows = json.loads(states)
    # Use the IR constructor IDs, never the report counts or traversal order.
    for pc, label in enumerate(("Read", "Write", "Done")):
        kept = [row for row in rows if row["Struct"][1][1]["Map"][0][1]["Ctor"][1] != pc]
        require(len(kept) + 1 == len(rows), "expected one omitted state")
        variants = {label: kept}
        if label == "Write":
            variants["Write-same-count"] = kept + kept[:1]
        for name, subset in variants.items():
            changed = (json.dumps(subset, separators=(",", ":")) + "\n").encode()
            case = out / ("without-" + name)
            case.mkdir()
            write_candidate(case / "candidate", transcript, changed)
            print(f"resealed omission of {name}")
            validate(case, case / "candidate", transcript, negative=True)


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--experimental", action="store_true", required=True)
    parser.add_argument("mode", choices=("test", "verify", "hosted"))
    parser.add_argument("reference", type=Path)
    parser.add_argument("capture", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--candidate", type=Path)
    args = parser.parse_args()
    require((args.mode == "verify") == (args.candidate is not None), "candidate argument")
    reference = read(args.reference, set(REFERENCE))
    capture = read(args.capture, CAPTURE)
    bind(reference, capture)
    transcript = capture["manifest.bin"]
    print(f"bound archived manifest {sha(transcript)} (executable digest only)")
    out = args.out.resolve()
    out.mkdir()
    (out / "Pin.lean").write_bytes(lean(out, "--run", "Export.lean", data=capture["ir.json"]))
    for module in ("Pin", "Certificate273.IRClosure", "Check", "Pilot"):
        prove(out, module)
    round_trip(out, capture["ir.json"])
    if args.mode == "verify":
        validate(out, args.candidate, transcript)
    else:
        start = perf_counter()
        states = lean(out, "--run", "Evidence.lean", "generate")
        write_candidate(out / "candidate", transcript, states)
        print(f"Lean generation and sealing {perf_counter() - start:.4f}s, {len(states)} bytes")
        start = perf_counter()
        validate(out, out / "candidate", transcript)
        print(f"candidate validation including decode {perf_counter() - start:.4f}s")
        prove(out, "Direct", "verified", "directCertificate")
        prove(out, "Controls")
        binding_controls(reference, capture)
        # Negative proofs import Pilot from this run but have their own Supplied.
        os.environ["LEAN_PATH"] = os.pathsep.join([str(out), os.environ["LEAN_PATH"]])
        omissions(out, transcript, states)
        if args.mode == "hosted":
            prove_bridge(out)
            prove(out, "Verdict", "irSafe")
    print("experimental one_proc IR safety checked, binary correspondence unknown")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.TimeoutExpired) as error:
        sys.exit(f"unknown: {error}")
