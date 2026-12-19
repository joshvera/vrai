"""Experimental #273 parent. Embedded in the opt-in binary, never a packet import API."""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from hashlib import sha256
import json
from pathlib import Path
import secrets
import subprocess
import sys
from tempfile import TemporaryDirectory

ENV = {"SPOCK_VM": "1", "SPOCK_PACK": "0", "SPOCK_SROA": "0", "SPOCK_FLAT": "0"}
SETTINGS = dict(backend="Vm", workers=1, gpu=False, progress=False, cache=False,
                max_distinct=None, expected_distinct=None, max_memory_bytes=None,
                coi=False, por=False)
TOOLS = ("spock", "ast_dump", "certified-check", "build.txt")


def require(ok: bool, reason: str) -> None:
    if not ok:
        raise ValueError(reason)


def unique(items: list[tuple[str, object]]) -> dict:
    result = dict(items)
    require(len(items) == len(result), "duplicate key")
    return result


def parse(raw: bytes):
    return json.loads(raw, object_pairs_hook=unique)


def encode(value: object) -> bytes:
    return json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False).encode()


def digest(value: object) -> str:
    return sha256(encode(value)).hexdigest()


def tools(directory: Path) -> dict[str, str]:
    return {name: sha256((directory / name).read_bytes()).hexdigest() for name in TOOLS}


def one(values: list, label: str):
    require(len(values) == 1, f"missing or ambiguous {label}")
    return values[0]


def records(stderr: bytes) -> dict[str, list]:
    fields: dict[str, list] = {}
    for line in stderr.splitlines():
        if line.startswith(b"#273 "):
            _, tag, raw = line.split(b" ", 2)
            fields.setdefault(tag.decode(), []).append(parse(raw))
    return fields


def sources(root: Path, graph: dict) -> dict[str, str]:
    files = {}
    for item in graph["files"]:
        name = item["path"]
        path = root / name
        require(not Path(name).is_absolute() and ".." not in Path(name).parts
                and path.resolve() == path and name not in files, "invalid source path")
        files[name] = path.read_bytes().decode("utf-8")
    return files


def imports(events: dict, entry: str, text: str, edges: list) -> dict[str, str]:
    # Each discovery or lowering pass reads a whole graph. Check every copy.
    reads = events.get("edges", [])
    require(bool(reads) and all(e == edges for e in reads), "resolution edges differ")
    files = {entry: text}
    for path, body in events.get("imported", []):
        require(files.setdefault(path, body) == body, "import changed")
    require(set(files) == {entry, *(edge[3] for edge in edges)}, "missing import")
    return files


@dataclass(frozen=True)
class Frozen:
    entry: str
    model: str
    graph: dict
    files: dict[str, str]
    edges: list
    inventory: dict
    identity: dict
    argv: list[str]
    env: dict[str, str]
    pins: dict[str, str]


def identity(entry: str, model: str, bindings: list, files: dict, edges: list,
             settings: dict, pins: dict, run: str) -> dict:
    return dict(entry=entry, model=model, bindings=digest(bindings), sources=digest(files),
                graph=digest([entry, files, edges]), settings=digest(settings),
                tools=digest(pins), run=run)


def freeze(directory: Path, source: Path, snapshot: Path, entry: str, model: str,
           run: str | None = None) -> Frozen:
    pins = tools(directory)
    run = run or secrets.token_hex(32)
    env = dict(ENV, VRAI_CAPTURE=run)
    argv = ["check", entry, "--root", ".", "--model", model, "--workers", "1",
            "--local", "--no-config", "--no-cache", "--no-gpu", "--ignore-expect", "--json"]

    def dump(root: Path) -> tuple[dict, dict]:
        export = subprocess.run([directory / "ast_dump", "--inventory", entry], cwd=root,
                                env=env, capture_output=True, timeout=60, check=True)
        graph = parse(export.stdout)
        require("error" not in graph, f"parser: {graph.get('error')}")
        require(graph["entry"] == entry and graph["root"] == ".", "parser entry or root")
        require(graph["models"].count(model) == 1, "missing or ambiguous model")
        require(graph["lowered"][model] is None, f"lowering: {graph['lowered'][model]}")
        return graph, records(export.stderr)

    graph, _ = dump(source)
    files = sources(source, graph)
    for name, body in files.items():
        dest = snapshot / name
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(body.encode())
    frozen, events = dump(snapshot)
    require(encode(graph) == encode(frozen), "source graph changed")
    edges = events["edges"][0]
    require(imports(events, entry, files[entry], edges) == files, "parser input mismatch")
    bindings = one([b for b in events["bindings"] if b[0] == model], "bindings")
    inventory = one([i for i in frozen["inventory"] if i["model"] == model], "inventory")
    requested = identity(entry, model, bindings, files, edges, SETTINGS, pins, run)
    return Frozen(entry, model, frozen, files, edges, inventory, requested, argv, env, pins)


def render(program: dict, value: dict) -> object:
    """Compare the tagged engine fields with the CLI's untagged state projection."""
    tag, body = one(list(value.items()), "value tag")
    if tag in ("Int", "Bool"):
        return body
    if tag in ("Seq", "Tuple", "Set"):
        return [render(program, v) for v in body]
    if tag == "Map":
        return [[render(program, k), render(program, v)] for k, v in body]
    kind = program["types"][body[0]]["kind"]
    if tag == "Atom":
        return kind["Atoms"][body[1]]
    require(tag in ("Struct", "Ctor"), f"unsupported value {tag}")
    vs = [render(program, v) for v in body[-1]]
    if tag == "Struct":
        fields = kind["Struct"]
    else:
        ctor = kind["Variant"][body[1]]
        if not vs:
            return ctor["name"]
        fields = ctor["fields"]
        if all(f["name"].isascii() and f["name"].isdigit() for f in fields):
            return {ctor["name"]: vs[0] if len(vs) == 1 else vs}
    require(len(fields) == len(vs), "field count mismatch")
    obj = unique([(f["name"], v) for f, v in zip(fields, vs)])
    return obj if tag == "Struct" else {ctor["name"]: obj}


@dataclass(frozen=True)
class Evidence:
    packet: dict
    receipt: str


def observe(q: Frozen, child: subprocess.CompletedProcess, public: dict) -> Evidence:
    events = records(child.stderr)
    result = one(events.get("result", []), "explicit search result")
    require(result["cached"] is False, "stale cache")
    actual = one(events.get("input", []), "selected input")
    program = one(events.get("ir", []), "program")
    require(actual["root"] == "." and actual["model"] == result["model"] == program["model"]["name"]
            and program["files"] == result["files"], "selected instance mismatch")
    files = imports(events, actual["entry"], actual["source"], q.edges)
    require(files == q.files, "search input mismatch")
    bindings = [result["model"], program["consts"], program["types"]]
    observed = identity(actual["entry"], result["model"], bindings, files, events["edges"][0],
                        result["settings"], q.pins, result["run"])
    require(child.args[1:] == q.argv and observed == q.identity, "invocation mismatch")
    require(not program["model"].get("assumptions_only"), "assumptions-only model")
    report = result["report"]
    require(not report["unchecked"] and not public["unchecked"], "unchecked obligation")
    raw = report["outcome"]
    rows = []
    name = ""
    if raw == "Ok":
        kind = "ok"
    elif isinstance(raw, dict) and list(raw) == ["InvariantViolated"]:
        kind = "invariant"
        witness = raw["InvariantViolated"]
        name = witness["name"]
        rows = [{"Struct": [program["state"], step["fields"]]} for step in witness["trace"]]
    else:
        raise ValueError(f"unsupported outcome {public['outcome']['kind']}")
    require(public["spec"] == q.entry and public["model"] == q.model
            and public["seen_set"] == report["search"]["seen"] == "plain"
            and all(public[k] == report[k] for k in ("distinct", "generated", "depth"))
            and public["distinct_by_depth"] == report["search"]["distinct_by_depth"],
            "inconsistent reports")
    require(encode([render(program, row) for row in rows])
            == encode([step["state"] for step in public["trace"]]), "public trace mismatch")
    # The origin travels with the raw witness, before constructing the envelope.
    packet = dict(requested=q.identity, observed=observed, graph=q.graph, program=program,
                  invariants=q.inventory["invariant"], steps=q.inventory["step_property"],
                  kind=kind, name=name, rows=rows, origin=observed.copy() if rows else None,
                  publicKind=public["outcome"]["kind"], publicName=public["outcome"].get("name", ""),
                  publicRows=rows, cached=result["cached"], unchecked=report["unchecked"],
                  distinct=report["distinct"], cover=events.get("row", []), exit=child.returncode,
                  capture=digest([q.argv, q.env, q.pins, sha256(child.stderr).hexdigest(),
                                  sha256(child.stdout).hexdigest(), child.returncode]))
    return Evidence(packet, digest(packet))


def check(directory: Path, evidence: Evidence) -> str:
    packet = dict(evidence.packet, receipt=digest(evidence.packet), expectedReceipt=evidence.receipt)
    try:
        answer = subprocess.run([directory / "certified-check"], input=encode(packet),
                                capture_output=True, timeout=600, env={})
    except subprocess.TimeoutExpired as exc:
        raise ValueError(f"checker timeout after 600s for {packet['requested']['model']}") from exc
    sys.stderr.buffer.write(answer.stderr)
    if answer.returncode == 0 and answer.stdout == b"certified\n":
        return "certified"
    if answer.returncode == 1 and answer.stdout.startswith(b"uncertified: "):
        return answer.stdout.decode().strip()
    raise ValueError(f"checker failed (exit {answer.returncode})")


class Arguments(argparse.ArgumentParser):
    def error(self, message: str) -> None:
        raise ValueError(f"unsupported invocation: {message}")


def selection(args: list[str]) -> tuple[Path, str, str]:
    parser = Arguments(allow_abbrev=False, add_help=False)
    parser.add_argument("command", choices=["check"])
    parser.add_argument("--experimental-certified-run", action="store_true", required=True)
    parser.add_argument("file", type=Path)
    parser.add_argument("--model", required=True)
    parser.add_argument("--root", type=Path)
    opts = parser.parse_args(args)
    path = opts.file.absolute()
    require(path.is_file(), "expected one source file")
    default = next((p for p in path.parents if p.name == "spec"), path.parent)
    root = (opts.root or default).resolve(strict=True)
    entry = str(path.relative_to(root))
    require(not entry.startswith("-") and path.resolve(strict=True) == path, "invalid entry")
    return root, entry, opts.model


def emit(directory: Path, run: str, args: list[str]) -> int:
    """The strict CLI's collector: search and package, but leave checking to the caller.

    The Rust caller supplies the fresh run identifier, runs the checker itself on the exact
    `artifact` bytes printed here, and binds them to the identity it computed on its own."""
    try:
        require(len(run) == 64 and all(c in "0123456789abcdef" for c in run), "invalid run")
        root, entry, model = selection(args)
        with TemporaryDirectory() as temp:
            snapshot = Path(temp).resolve()
            q = freeze(directory, root, snapshot, entry, model, run)
            child = subprocess.run([directory / "spock", *q.argv], cwd=snapshot, env=q.env,
                                   capture_output=True)
            require(child.returncode >= 0, f"abnormal search exit {child.returncode}")
            require(bool(child.stdout), f"missing report (exit {child.returncode})")
            public = parse(child.stdout)
            require(isinstance(public, dict), "expected one report")
            require(sources(snapshot, q.graph) == q.files, "snapshot changed")
            evidence = observe(q, child, public)
            require(tools(directory) == q.pins, "tool identity changed")
        packet = dict(evidence.packet, receipt=digest(evidence.packet),
                      expectedReceipt=evidence.receipt)
        print(encode(dict(artifact=encode(packet).decode(), exit=child.returncode,
                          report=public)).decode())
        return 0
    except (ValueError, OSError, KeyError, TypeError, IndexError, AttributeError, RecursionError,
            subprocess.SubprocessError) as exc:
        print(encode(dict(error=str(exc))).decode())
        return 3


def main(directory: Path, args: list[str]) -> int:
    if args[:1] == ["--emit-artifact"] and len(args) > 1:
        return emit(directory, args[1], args[2:])
    output = {}
    status = 1
    try:
        root, entry, model = selection(args)
        with TemporaryDirectory() as temp:
            snapshot = Path(temp).resolve()
            q = freeze(directory, root, snapshot, entry, model)
            child = subprocess.run([directory / "spock", *q.argv], cwd=snapshot, env=q.env,
                                   capture_output=True)
            require(child.returncode >= 0, f"abnormal search exit {child.returncode}")
            require(bool(child.stdout), f"missing report (exit {child.returncode})")
            public = parse(child.stdout)
            require(isinstance(public, dict), "expected one report")
            output = dict(report=public, exit=child.returncode)
            status = child.returncode
            require(sources(snapshot, q.graph) == q.files, "snapshot changed")
            evidence = observe(q, child, public)
            verdict = check(directory, evidence)
            build = (directory / "build.txt").read_text().splitlines()
            require(tools(directory) == q.pins, "tool identity changed")
            output.update(certification=verdict, evidence=evidence.receipt, scope="typed safety",
                          tier="compiled Lean", invocation=q.identity, tools=q.pins, build=build)
    except (ValueError, OSError, KeyError, TypeError, IndexError, AttributeError, RecursionError,
            subprocess.SubprocessError) as exc:
        output["certification"] = f"uncertified: {exc}"
    print(encode(output).decode())
    return status


if __name__ == "__main__":
    sys.exit(main(Path(sys.argv[1]).parent, sys.argv[2:]))
