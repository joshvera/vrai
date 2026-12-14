"""Experimental #273. Collect one scalar case and a one-byte control, or replay both."""
import argparse
import json
import os
from pathlib import Path
import re
import secrets
import tempfile

from demo import HERE, digest, require, run

ROOT = HERE / "scalar"
ENTRY = "capture.spock"
IR = "capture__demo.json"
SOURCE = "c2af765f61b9ee7fa324d728dc5e5c1a8fe9c89a4e9ed39e122cea9675a1e578"
# Byte pins include spans, the method bodies, all requests and effective defaults.
PINS = {
    2: ("155efd4199908098adde62a92e47144f616353667d7d022d134f6497957fd476",
        "2612bb6e3a9781eebb7112658e7bd6c9496a7238786b921f96f7b4dd86db8c0e"),
    1: ("33f671be9087d4c660a78a4a6f234bdfa7f1f146eeace7f8db723e017b71c68a",
        "4ab5ac96953d7f897eb46c7ed52f78a791424e2a0379f406408f3b1c65e5c1b8"),
}


def check_lowering(raw: bytes) -> None:
    # Retain exact timings in the receipt. Only these three vary on re-execution.
    normalized = re.sub(rb'("(?:check|elab|load)_ms":)(?:0|[1-9][0-9]*)', rb'\g<1>0', raw)
    require(normalized == b'{"check_ms":0,"diffs":[],"elab_ms":0,"load_ms":0,"ok":true,'
            b'"parts":5,"proved":{"checked":true,"diffs":[]}}\n', "lowering comparison")


def panel(folder: Path, cap: int, tools: argparse.Namespace) -> None:
    folder.mkdir()
    source = (ROOT / ENTRY).read_bytes()
    if cap == 1:
        source = source.replace(b"let x = 2;", b"let x = 1;")
    (folder / ENTRY).write_bytes(source)
    (folder / "states.json").write_text(f"[0,{cap}]\n")
    run(folder, "graph.json", tools.ast, "--inventory", ENTRY)
    report = json.loads(run(folder, "export", tools.ir, ".", ENTRY))
    require(report["model"] == "demo" and report["spec"] == ENTRY and "error" not in report
            and report["bytes"] == (folder / IR).stat().st_size, "incomplete IR export")
    require((digest(folder / "graph.json"), digest(folder / IR)) == PINS[cap],
            "wrong exported graph, request or IR")

    for script, imports, label in [("Bounded.lean", tools.fragment, "bounded"),
                                   ("Replay.lean", tools.preservation, "replay")]:
        os.environ["LEAN_PATH"] = imports
        (folder / script).write_bytes((ROOT / script).read_bytes())
        run(folder, label, tools.lean, "--run", script)
    os.environ.pop("LEAN_PATH")
    require((folder / "bounded").read_text() == "bounded 58 9 demo S::safe accepted\n",
            "missing #248 result")
    safe = cap == 1
    yes, no = ("true", "false") if safe else ("false", "true")
    require((folder / "replay").read_text() ==
            f"n=0 allowed=true safe=true next=[{cap}] error=false\n"
            f"n={cap} allowed=true safe={yes} next=[{cap}] error=false\n"
            f"letGraph(true)={no} verifyCK={yes} refuteCB={no}\n", "missing #249 replay")

    def pipeline(cmd: str, *args: str) -> str:
        return run(folder, cmd, tools.pipeline, cmd, "graph.json", *args)

    check_lowering(pipeline("lowercheck", ENTRY, "demo", IR).encode())
    require(pipeline("diff", "demo", IR, "16", "0", "0") ==
            '{"agree":18,"inconclusive":0,"mismatched":0,"mismatches":[],'
            '"predicates":["allowed","safe"],"sampled":0,"skipped":[],"states":2,"truncated":false}\n',
            "incomplete differential")
    expected = ('{"depth":2,"distinct":2,"generated":3,"ignored":[],"model":"demo","verdict":"safe"}'
                if safe else '{"ignored":[],"model":"demo","verdict":"unsafe"}')
    require(pipeline("verdict", "demo") == expected + "\n", f"wrong verdict for cap {cap}")

    if safe:
        require(run(folder, "drive", tools.driver, "one") == '{"n":0}\n{"n":1}\n{"n":1}\nmatched\n',
                "incomplete healthy drive")
    else:
        for label, mode, n in [("drive", "two", 2), ("fault", "off-by-one", 1),
                               ("reset", "off-by-one", 1)]:
            reason = ("invariant S::safe is violated at line 2" if n == 2 else
                      "the spec's S::step gives n = 2, and the line says n = 1")
            trace = run(folder, label, tools.driver, mode).splitlines()
            require(len(trace) == 5 and trace[2] == reason and
                    [json.loads(trace[i]) for i in (0, 1, 3, 4)] ==
                    [{"n": 0}, {"n": n}, {"state": {"n": 0}},
                     {"action": "S::step", "args": [], "state": {"n": n}}], label)
        require(digest(folder / "fault") == digest(folder / "reset"), "reset mismatch")
    require((folder / ENTRY).read_bytes() == source and
            (digest(folder / "graph.json"), digest(folder / IR)) == PINS[cap], "changed inputs")


def collect(out: Path, tools: argparse.Namespace) -> None:
    require(digest(ROOT / ENTRY) == SOURCE, "source pin")
    paths = [tools.ast, tools.ir, tools.pipeline, tools.lean, tools.driver]
    for imports, modules in [(tools.fragment, ["Fragment", "FragmentComplete"]),
                             (tools.preservation, ["Fragment", "Preservation/Source",
                                                   "Preservation/StrictLet"])]:
        for module in modules:
            candidates = (Path(d) / "Pipeline/Surface/Tr" / (module + ".olean")
                          for d in imports.split(os.pathsep))
            paths.append(next(p for p in candidates if p.is_file()))
    pins = {str(path): digest(path) for path in paths}
    (out / "tools.json").write_text(json.dumps(dict(
        hashes=pins, fragment=tools.fragment, preservation=tools.preservation, seed=273,
        adapter=digest(ROOT / "drive.rs"), collector=digest(Path(__file__)),
        runner=digest(HERE / "demo.py")), sort_keys=True))
    panel(out / "two", 2, tools)
    panel(out / "one", 1, tools)
    require(all(digest(path) == pins[str(path)] for path in paths), "tool changed")


def inventory(out: Path) -> dict[str, str]:
    files = {}
    for path in out.rglob("*"):
        require(not path.is_symlink(), "linked evidence")
        if path.is_file() and path != out / "manifest.json":
            files[str(path.relative_to(out))] = digest(path)
    return files


def manifest(out: Path, nonce: str) -> bytes:
    return json.dumps(["scalar-v1", nonce, inventory(out)], sort_keys=True,
                      separators=(",", ":")).encode()


def verify(out: Path, receipt: str, tools: argparse.Namespace) -> None:
    record = out / "manifest.json"
    require(record.is_file() and not record.is_symlink() and digest(record) == receipt, "wrong external receipt")
    _, nonce, files = json.loads(record.read_bytes())
    require(re.fullmatch("[0-9a-f]{32}", nonce) and record.read_bytes() == manifest(out, nonce),
            "record changed")
    # Never execute paths, arguments, sources or scripts from the submitted run.
    with tempfile.TemporaryDirectory() as scratch:
        fresh = Path(scratch)
        collect(fresh, tools)
        wanted = inventory(fresh)
        require(files.keys() == wanted.keys(), "missing or extra evidence")
        for name, expected in sorted(wanted.items()):
            if name.endswith("/lowercheck"):
                check_lowering((out / name).read_bytes())
            else:
                require(files[name] == expected, f"independent replay differs at {name}")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--experimental", action="store_true", required=True)
    parser.add_argument("--verify")
    for name in ("out", "ast", "ir", "pipeline", "driver", "lean"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    for name in ("fragment", "preservation"):
        parser.add_argument(name, type=lambda s: os.pathsep.join(
            str(Path(d).resolve(strict=True)) for d in s.split(os.pathsep)))
    args = parser.parse_args()
    os.environ.pop("LEAN_PATH", None)
    os.environ.update(LEAN_NUM_THREADS="1", SPOCK_DRIVE_SEED="273")
    if args.verify is not None:
        verify(args.out, args.verify, args)
        print("scalar replay matched")
    else:
        args.out.mkdir()
        collect(args.out, args)
        record = args.out / "manifest.json"
        record.write_bytes(manifest(args.out, secrets.token_hex(16)))
        print(digest(record))


if __name__ == "__main__":
    main()
