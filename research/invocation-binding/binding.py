"""Experimental #273. Bind a collector observation, never issue a verdict."""

import argparse
import hashlib
import json
import math
import re
import secrets
import subprocess
from dataclasses import dataclass
from pathlib import Path

HERE = Path(__file__).resolve().parent
ENTRY = "specs/lost_update.spock"
BASE = "7ec8ff3e15a7bc481f47def366422fc67339653e"
# Admission is deliberately closed. Even a newly supplied, internally consistent
# request must not silently widen the supported settings or source language.
REQUEST = "d5070db30fe098adfc493418f010610c59371b0b3c3631d2d395707c1cf6521d"
LOCAL = "093010c47e66cd036c226af6a96a91146e72ad63c4c14cfbbf47c3a195a5f42b"
FILES = {
    ENTRY, "build.json", "request.json", "version.txt", "graph.json", "ir.json",
    "report.json", "stderr", "exit", "evidence.json",
}


def require(ok: bool, reason: str) -> None:
    if not ok:
        raise ValueError(reason)


def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def encode(value: object) -> bytes:
    return json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False).encode()


def decode(raw: bytes) -> dict:
    def unique(pairs: list[tuple]) -> dict:
        obj = dict(pairs)
        require(len(obj) == len(pairs), "duplicate JSON key")
        return obj

    obj = json.loads(raw.decode("utf-8"), object_pairs_hook=unique)
    require(type(obj) is dict, "expected one object")
    return obj


def read(path: Path) -> bytes:
    require(path.is_file() and not path.is_symlink(), f"missing or indirect {path.name}")
    return path.read_bytes()


@dataclass(frozen=True)
class Inputs:
    request: Path
    build: Path
    spock: Path
    ast: Path

    def expected(self) -> dict[str, bytes]:
        request = read(self.request)
        require(sha(request) == REQUEST, "unsupported request")
        build = read(self.build)
        pins = decode(build)
        cli = sha(read(self.spock))
        ast = sha(read(self.ast))
        require(cli == pins.get("release_sha256") == pins.get("executable_sha256"),
                "release or executable digest")
        require(ast == pins.get("ast_sha256"), "graph exporter digest")
        if sha(build) != LOCAL:
            # A fresh hosted build at the reviewed base, still only a pin.
            version = pins.get("version")
            require(type(version) is str and
                    any(version == f"spock 0.15.0 ({BASE[:i]})" for i in range(7, 41)),
                    "unsupported build version")
            require(pins == dict(provenance="hosted-pin", revision=BASE, version=version,
                                 release_sha256=cli, executable_sha256=cli,
                                 ast_revision=BASE, ast_sha256=ast), "unsupported build")
        source = read(HERE.parents[1] / "spock" / ENTRY)
        require(sha(source) == decode(request)["sources"][ENTRY], "reference source")
        return {ENTRY: source, "request.json": request, "build.json": build,
                "version.txt": (pins["version"] + "\n").encode()}


def check_exports(files: dict[str, bytes], request: dict) -> None:
    for name in ("graph", "ir"):
        require(sha(files[name + ".json"]) == request[name + "_sha256"], name + " drift")


def check_report(raw: bytes) -> dict:
    report = decode(raw)
    seconds = report.pop("seconds", None)
    require(type(seconds) in (float, int) and 0 <= seconds <= 10 and math.isfinite(seconds),
            "invalid elapsed time")
    # Compare JSON types as well as values (True == 1 in Python). The counts
    # are a drift tripwire for this single case, never a closure criterion.
    expected = dict(version=1, spec=ENTRY, model="one_proc", outcome={"kind": "ok"},
                    distinct=3, generated=3, depth=3, distinct_by_depth=[1, 2, 3],
                    unchecked=[], seen_set="plain", trace=[], warnings=[],
                    expected="ok", expectation_matched=True, passed=True)
    require(encode(report) == encode(expected), "unsupported or incomplete v1 result")
    return report


def observation(run_id: str, files: dict[str, bytes]) -> bytes:
    require(files["exit"] == b"0\n" and not files["stderr"], "exit or diagnostics")
    report = check_report(files["report.json"])
    return encode(dict(kind="process-observation-v1", run_id=run_id,
                       request=sha(files["request.json"]), ir=sha(files["ir.json"]),
                       stdout=sha(files["report.json"]), exit=0,
                       trace=report["trace"], distinct_by_depth=report["distinct_by_depth"]))


def manifest(run_id: str, files: dict[str, bytes]) -> bytes:
    """Rebuild the only permitted encoding. Never follow paths in a manifest."""
    def frame(data: bytes) -> bytes:
        return len(data).to_bytes(8, "big") + data

    require(re.fullmatch("[0-9a-f]{64}", run_id) is not None, "invalid run ID")
    entries = [frame(b"vrai/invocation-binding/1"), frame(bytes.fromhex(run_id))]
    for name, data in sorted(files.items()):
        entries.extend((frame(name.encode()), len(data).to_bytes(8, "big"),
                        hashlib.sha256(data).digest()))
    return b"".join(entries)


def inspect(inputs: Inputs, out: Path, run_id: str) -> bytes:
    expected = inputs.expected()
    require(out.is_dir() and not out.is_symlink(), "capture directory")
    require({p.name for p in out.iterdir()} ==
            (FILES - {ENTRY}) | {"manifest.bin", "specs"}, "capture inventory")
    specs = out / "specs"
    require(not specs.is_symlink() and list(specs.iterdir()) == [out / ENTRY],
            "source closure")
    files = {name: read(out / name) for name in FILES}
    for name, data in expected.items():
        require(files[name] == data, f"unexpected {name}")
    check_exports(files, decode(expected["request.json"]))
    require(files["evidence.json"] == observation(run_id, files), "mixed evidence")
    sealed = manifest(run_id, files)
    require(read(out / "manifest.bin") == sealed, "manifest mismatch")
    return encode(dict(run_id=run_id, manifest_sha256=sha(sealed)))


def verify(inputs: Inputs, out: Path, receipt: Path) -> None:
    for pin in (inputs.request, inputs.build, receipt):
        require(out.resolve() not in pin.resolve().parents, "need independent expectations")
    trusted = read(receipt)
    run_id = decode(trusted).get("run_id")
    require(type(run_id) is str, "missing run ID")
    require(inspect(inputs, out, run_id) == trusted, "collector receipt mismatch")


def capture(inputs: Inputs, out: Path, receipt: Path) -> None:
    require(not receipt.exists() and not receipt.is_symlink() and
            out.resolve() not in receipt.resolve().parents, "need fresh separate receipt")
    expected = inputs.expected()
    request = decode(expected["request.json"])
    run_id = secrets.token_hex(32)
    out.mkdir(mode=0o700)
    (out / "specs").mkdir()
    for name in (ENTRY, "request.json", "build.json"):
        (out / name).write_bytes(expected[name])

    def run(tool: Path, args: list[str]) -> subprocess.CompletedProcess:
        return subprocess.run([tool.absolute(), *args], cwd=out, env=request["environment"],
                              stdin=subprocess.DEVNULL, capture_output=True,
                              timeout=request["collector_timeout_seconds"])

    def export(tool: Path, args: list[str]) -> bytes:
        result = run(tool, args)
        require(result.returncode == 0 and not result.stderr, f"failed {args[0]}")
        return result.stdout

    version = export(inputs.spock, ["--version"])
    require(version == expected["version.txt"], "build version")
    files = {**expected, "graph.json": export(inputs.ast, [ENTRY])}
    require(not export(inputs.spock, request["export"]), "unexpected IR output")
    files["ir.json"] = read(out / "ir.json")
    check_exports(files, request)
    require(read(out / ENTRY) == expected[ENTRY], "source before check")

    result = run(inputs.spock, request["check"])
    files["report.json"] = result.stdout
    files["stderr"] = result.stderr
    files["exit"] = f"{result.returncode}\n".encode()
    for name in ("version.txt", "graph.json", "report.json", "stderr", "exit"):
        (out / name).write_bytes(files[name])
    files["evidence.json"] = observation(run_id, files)
    (out / "evidence.json").write_bytes(files["evidence.json"])
    (out / "manifest.bin").write_bytes(manifest(run_id, files))
    # Publish only after re-reading all artifacts and both tools.
    data = inspect(inputs, out, run_id)
    with receipt.open("xb") as stream:
        stream.write(data)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--experimental", action="store_true", required=True)
    parser.add_argument("action", choices=("capture", "verify"))
    for name in ("request", "build", "spock", "ast", "out", "receipt"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    inputs = Inputs(args.request, args.build, args.spock, args.ast)
    try:
        if args.action == "capture":
            capture(inputs, args.out, args.receipt)
        verify(inputs, args.out, args.receipt)
    except (ValueError, OSError, subprocess.TimeoutExpired, RecursionError) as error:
        parser.exit(1, f"unbound: {error}\n")
    print("bound only (no verdict)")


if __name__ == "__main__":
    main()
