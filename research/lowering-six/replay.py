"""Experimental replay of the F0020 comparison gaps recorded by translation-gaps."""
import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
BASE = "4fa98e78bc2a4c14d9b78d8ad7ccc82bb107d9fa"
INVENTORY = "e6ce6c7faeff014f02c2628b48d97bfe4528c58a"
PACKAGES = ("TypedTLA", "Composed", "SpockIR", "Cert", "Surface", "Pipeline")
INIT_ORDER = ("examples/effects/init_order.spock", "m")
TWO_COUNTERS = ("examples/effects/two_counters.spock", "m")
FOLKLORE_NEXT = "bcast_folklore/four:next"
SEEDS = ("none", "parts-zero", "swap-model", "probe-alpha-only", "probe-drop-expression", "fixture",
         "diffs-object", "diffs-string", "diff-item", "proved-refused",
         "reply-lift", "reply-rejected", "reply-unknown", "proved-unknown", "diff-unknown",
         "timing-missing", "timing-bool", "timing-negative", "duplicate-proved",
         "diagnostic-surrogate", "publish-first-row")
PINS = json.loads((HERE / "inputs.json").read_text())
JsonObject = dict[str, object]

# The compared branches of lowercheck in formal/Pipeline/Main.lean.
COMPARED_RESPONSE = {"parts": int, "ok": bool, "proved": dict, "diffs": list,
                     "load_ms": int, "elab_ms": int, "check_ms": int}
PROVED_COMPARISON = {"checked": bool, "diffs": list}
DIFFERENCE = {"part": str, "diff": str}


def digest(path: Path) -> str:
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def run(argv: list[str | Path], cwd: Path = HERE, env: dict[str, str] | None = None
        ) -> subprocess.CompletedProcess[bytes]:
    return subprocess.run(argv, cwd=cwd, env=env, capture_output=True)


def checked(result: subprocess.CompletedProcess[bytes]) -> bytes:
    if result.returncode != 0:
        raise ValueError(f"{result.args} exit={result.returncode}\n"
                         f"{result.stdout.decode()}{result.stderr.decode()}")
    return result.stdout


def record_tool(path: Path, *version: str) -> None:
    print(f"SHA-256 {digest(path)}  {path.resolve()}", flush=True)
    if version:
        print(checked(run([path, *version])).decode().strip(), flush=True)


def tool(name: str) -> Path:
    found = shutil.which(name)
    if found is None:
        raise ValueError(f"tool not found: {name}")
    return Path(found)


def expect(actual: object, wanted: object, label: str) -> None:
    if type(actual) is not type(wanted) or actual != wanted:
        raise ValueError(f"{label}: observed {actual!r}, expected {wanted!r}")


def decode(data: bytes) -> list[JsonObject]:
    rows = [json.loads(line) for line in data.splitlines()]
    if any(not isinstance(row, dict) for row in rows):
        raise ValueError("expected JSON objects")
    return rows


def cases() -> dict[tuple[str, str], dict[str, str]]:
    data = checked(run(["git", "--no-replace-objects", "show",
                        f"{INVENTORY}:research/translation-gaps/inventory.jsonl"], REPO))
    expect(hashlib.sha256(data).hexdigest(), PINS["inventory"], "inventory SHA-256")
    summary, *rows = decode(data)
    expect(len(rows), 264, "corrected inventory population")
    expect(len({r["model"] for r in rows}), len(rows), "distinct inventory models")
    for row in rows:
        expect(row["accepted"], True, "accepted")
        expect(row["ir"], True, "IR present")
        expect(type(row["proved"]) is bool, True, "typed proved verdict")
    unresolved = [r for r in rows if not r["proved"]]
    refused = [r for r in unresolved if r["refusedPart"]]
    compared = [r for r in unresolved if not r["refusedPart"]]
    counts = summary["counts"]
    groups = {
        "proved check": len(rows) - len(unresolved),
        "unproved": len(unresolved),
        "match without proved check": sum(r["spike"] == "match" for r in unresolved),
        "structural differences": sum(any(d["diagnostic"] == "structural"
                                          for d in r["differences"]) for r in compared),
        "spike normalizer succeeds": sum(r["spike"] == "match" for r in compared),
    }
    for key, count in groups.items():
        expect(count, counts[key], f"inventory {key}")
    expect((len(unresolved), len(refused), len(compared)), (76, 68, 8), "unproved partition")
    result = {}
    for row in compared:
        spec, model = row["model"].split()
        diffs = {d["part"]: d["diagnostic"] for d in row["differences"]}
        expect(len(diffs), len(row["differences"]), f"{spec} {model} distinct parts")
        if not diffs or set(diffs.values()) != {
            "normalisation" if row["spike"] == "match" else "structural"
        }:
            raise ValueError(f"{spec} {model}: inconsistent inventory disposition")
        result[spec, model] = diffs
    parts = Counter(part for diff in result.values() for part, status in diff.items()
                    if status == "normalisation")
    expect(parts, Counter(init=5, next=3), "normalisation parts")
    expect(len({spec for spec, _ in result}), 7, "distinct replay entries")
    print(f"inventory models={len(rows)} proved={len(rows) - len(unresolved)} "
          f"refusals={len(refused)} compared={len(compared)} "
          f"normalisation_models={groups['spike normalizer succeeds']} "
          f"structural_models={groups['structural differences']} init={parts['init']} "
          f"next={parts['next']}", flush=True)
    return result


def ir_name(spec: str, model: str) -> str:
    return spec.removesuffix(".spock").replace("/", "_") + f"__{model}.json"


def verify_exports(directory: Path, models: dict[tuple[str, str], dict[str, str]]) -> str:
    graph_bytes = (directory / "graphs.jsonl").read_bytes()
    graph_lines = graph_bytes.splitlines(keepends=True)
    hashes = {json.loads(line)["entry"]: hashlib.sha256(line).hexdigest() for line in graph_lines}
    expect(len(hashes), len(graph_lines), "distinct graph entries")
    expect(set(hashes), {spec for spec, _ in models}, "graph entries")
    expect(hashes, PINS["graphs"], "graph SHA-256")
    names = [ir_name(spec, model) for spec, model in models]
    expect(len(set(names)), len(names), "distinct IR names")
    hashes = {name: digest(directory / "ir" / name) for name in names}
    expect(hashes, PINS["ir"], "IR SHA-256")
    print(f"pinned exports graphs={len(graph_lines)} ir={len(hashes)}", flush=True)
    return hashlib.sha256(graph_bytes).hexdigest()


def prepare(directory: Path) -> None:
    models = cases()
    directory.mkdir(parents=True, exist_ok=True)
    base = directory / "base"
    base.mkdir()
    archive = directory / "base.tar"
    with archive.open("wb") as stream:
        subprocess.run(["git", "--no-replace-objects", "archive", BASE], cwd=REPO,
                       stdout=stream, check=True)
    with tarfile.open(archive) as snapshot:
        snapshot.extractall(base, filter="data")
    print(f"base={BASE} archive SHA-256={digest(archive)}", flush=True)

    spock = base / "spock"
    shutil.copyfile(base / "tools/spock/ir_dump.rs",
                    spock / "crates/spock_types/examples/ir_dump.rs")
    target = directory / "target"
    cargo = tool("cargo")
    record_tool(cargo)
    rustup = tool("rustup")
    record_tool(rustup, "--version")
    for name in ("cargo", "rustc"):
        resolved = checked(run([rustup, "which", "--toolchain", "1.97", name])).decode().strip()
        record_tool(Path(resolved), "--version")
    subprocess.run([cargo, "+1.97", "build", "--locked", "--offline", "-p", "spock_types",
                    "--example", "ast_dump", "--example", "ir_dump", "--target-dir", target],
                   cwd=spock, check=True)

    ast = target / "debug/examples/ast_dump"
    ir = target / "debug/examples/ir_dump"
    entries = sorted({spec for spec, _ in models})
    for binary in (ast, ir):
        record_tool(binary)
    graphs = checked(run([ast, "--inventory", *entries], spock))
    (directory / "graphs.jsonl").write_bytes(graphs)
    (directory / "ir").mkdir()
    exports = checked(run([ir, directory / "ir", *entries], spock))
    (directory / "exports.jsonl").write_bytes(exports)
    verify_exports(directory, models)


def checked_cache(formal: Path) -> tuple[Path, dict[str, str]]:
    libraries = [formal / package / ".lake/build/lib/lean" for package in PACKAGES]
    for library in libraries:
        if not library.is_dir():
            raise ValueError(f"missing verified Lean cache: {library}")
    files = sorted(p for library in libraries for p in library.rglob("*")
                   if p.is_file() and (".olean" in p.suffixes or p.suffix in {".so", ".dylib"}))
    manifest = "".join(f"{digest(path)}  {path.relative_to(formal)}\n" for path in files)
    expect(hashlib.sha256(manifest.encode()).hexdigest(), PINS["cache"], "Lean cache SHA-256")
    print(f"Lean cache files={len(files)} SHA-256={PINS['cache']}", flush=True)
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(map(str, libraries))
    return formal / "Pipeline/.lake/build/bin/pipeline", env


def fixture_id(spec: str, model: str, part: str) -> str:
    return f"{Path(spec).stem}/{model}:{part}"


def serialize_rows(rows: list[JsonObject], *, compact: bool = False) -> bytes:
    if not rows:
        raise ValueError("cannot publish zero JSONL rows")
    separators = (",", ":") if compact else None
    return "".join(json.dumps(row, ensure_ascii=False, sort_keys=True, allow_nan=False,
                              separators=separators) + "\n" for row in rows).encode("utf-8")


def publish(path: Path, payload: bytes, *, fail_after_first_row: bool = False) -> None:
    staged = payload[:payload.index(b"\n") + 1] if fail_after_first_row else payload
    temporary = tempfile.NamedTemporaryFile(mode="wb", dir=path.parent,
                                            prefix=f".{path.name}.", delete=False)
    try:
        with temporary:
            if temporary.write(staged) != len(staged):
                raise OSError(f"short write while staging {path.name}")
            if fail_after_first_row:
                temporary.flush()
                raise OSError("seeded write failure after first serialized row")
        os.replace(temporary.name, path)
    finally:
        Path(temporary.name).unlink(missing_ok=True)


def unique_object(pairs: list[tuple[str, object]]) -> JsonObject:
    obj: JsonObject = {}
    for key, value in pairs:
        if key in obj:
            raise ValueError(f"duplicate JSON key {key!r}")
        obj[key] = value
    return obj


def exact_object(value: object, schema: dict[str, type], label: str) -> JsonObject:
    if not isinstance(value, dict):
        raise ValueError(f"{label}: expected JSON object")
    if value.keys() != schema.keys():
        missing = sorted(schema.keys() - value.keys())
        unexpected = sorted(value.keys() - schema.keys())
        raise ValueError(f"{label}: missing keys {missing}, unknown keys {unexpected}")
    for key, kind in schema.items():
        field = value[key]
        if type(field) is not kind:
            raise ValueError(f"{label}.{key}: expected {kind.__name__}, observed {type(field).__name__}")
        # All integer fields in these schemas are Lean Nat values.
        if type(field) is int and field < 0:
            raise ValueError(f"{label}.{key}: expected nonnegative integer, observed {field}")
        if type(field) is str:
            try:
                field.encode("utf-8")
            except UnicodeEncodeError as error:
                raise ValueError(f"{label}.{key}: expected UTF-8 encodable string") from error
    return value


def check_whole_model(pipeline: Path, graphs: Path, graph_digest: str, ir: Path, spec: str,
                      model: str, differences: dict[str, str], seed: str) -> JsonObject:
    label = f"{spec} {model}"
    wanted = (pipeline, "lowercheck", graphs, spec, model, ir)
    argv = list(wanted)
    at_seed_model = (spec, model) == INIT_ORDER
    if at_seed_model and seed == "swap-model":
        entry, name = TWO_COUNTERS
        argv = [pipeline, "lowercheck", graphs, entry, name, ir.with_name(ir_name(entry, name))]
    whole = run(argv)
    actual = list(map(os.fspath, whole.args))
    expect(actual, list(map(os.fspath, wanted)), f"{label} pipeline invocation identity")
    _, _, graph_arg, entry_arg, model_arg, ir_arg = actual
    actual_graph_digest = digest(Path(graph_arg))
    actual_ir_digest = digest(Path(ir_arg))
    expect(actual_graph_digest, graph_digest, f"{label} pipeline graph file SHA-256")
    expect(actual_ir_digest, PINS["ir"][ir.name], f"{label} pipeline IR SHA-256")

    positive = all(d == "normalisation" for d in differences.values())
    expect(whole.returncode, 0 if positive else 1, f"{label} pipeline exit")
    response = whole.stdout
    if at_seed_model and seed == "duplicate-proved":
        response = b'{"proved":{"refused":"init"},' + response.lstrip()[1:]
    try:
        verdict = json.loads(response, object_pairs_hook=unique_object)
    except ValueError as error:
        raise ValueError(f"{label} compared response: {error}") from error
    if at_seed_model:
        if seed == "parts-zero":
            verdict["parts"] = 0
        elif seed == "diffs-object":
            verdict["diffs"] = {}
        elif seed == "diffs-string":
            verdict["diffs"] = ""
        elif seed == "diff-item":
            verdict["proved"]["diffs"][0] = []
        elif seed == "proved-refused":
            verdict["proved"]["refused"] = "init"
        elif seed == "reply-lift":
            verdict["lift"] = "init"
        elif seed == "reply-rejected":
            verdict["rejected"] = "init"
        elif seed == "reply-unknown":
            verdict["note"] = "init"
        elif seed == "proved-unknown":
            verdict["proved"]["note"] = "init"
        elif seed == "diff-unknown":
            verdict["proved"]["diffs"][0]["note"] = "init"
        elif seed == "timing-missing":
            del verdict["load_ms"]
        elif seed == "timing-bool":
            verdict["load_ms"] = False
        elif seed == "timing-negative":
            verdict["load_ms"] = -1
    if seed == "diagnostic-surrogate" and (spec, model) == ("specs/bosco.spock", "four"):
        verdict["diffs"][0]["diff"] = "\ud800"
    verdict = exact_object(verdict, COMPARED_RESPONSE, f"{label} compared response")
    proved = exact_object(verdict["proved"], PROVED_COMPARISON, f"{label} proved comparison")
    expect(verdict["parts"], PINS["wholeModelParts"][ir.name], f"{label} pipeline coverage")
    expect(verdict["ok"], positive, f"{label} spike match")
    expect(proved["checked"], False, f"{label} proved check")
    for route, diffs in (("spike", verdict["diffs"]), ("proved", proved["diffs"])):
        expected_parts = set() if route == "spike" and positive else set(differences)
        expect(len(diffs), len(expected_parts), f"{label} {route} difference count")
        part_names = set()
        for index, diff in enumerate(diffs):
            item = f"{label} {route} diffs[{index}]"
            fields = exact_object(diff, DIFFERENCE, item)
            part, message = fields["part"], fields["diff"]
            if not part:
                raise ValueError(f"{item}.part: expected nonempty string")
            if not message:
                raise ValueError(f"{item}.diff: expected nonempty string")
            if (message == "normalisation") != positive:
                raise ValueError(f"{item}.diff: unexpected diagnostic {message!r}")
            part_names.add(part)
        expect(part_names, expected_parts, f"{label} {route} parts")
    print(f"pipeline {label} exit={whole.returncode} parts={verdict['parts']} "
          f"spike={str(positive).lower()} proved=false differing={','.join(sorted(differences))}",
          flush=True)
    return dict(argv=actual, entry=entry_arg, model=model_arg, exit=whole.returncode,
                graphFileSha256=actual_graph_digest, graphEntrySha256=PINS["graphs"][entry_arg],
                irSha256=actual_ir_digest, verdict=verdict)


def check_fixture_rows(rows: list[JsonObject], expected: set[str]) -> None:
    ids = [row["id"] for row in rows]
    expect(len(set(ids)), len(ids), "distinct fixture IDs")
    expect(set(ids), expected | {"undefined_alias"}, "fixture coverage")
    failures = []
    for row in rows:
        identity = row["id"]
        fields: JsonObject = dict(spike=True, proved=False, witness=True, rightAlphaEquivalent=True)
        if identity != "undefined_alias":
            guards = 1 if identity == FOLKLORE_NEXT else 0
            fields.update(rightRenamed=True, rightAlphaOnly=False, rightActionAliasesOnly=True,
                          subsetAliasGuards=guards, probedSubsetAliasGuards=guards,
                          controlSpike=False, controlProved=False)
        else:
            fields.update(rightActionAliasesOnly=False)
        invalid = {key: row.get(key) for key, value in fields.items()
                   if type(row.get(key)) is not type(value) or row.get(key) != value}
        print("fixture " + json.dumps(row, sort_keys=True), flush=True)
        if invalid:
            failures.append((identity, invalid))
    if failures:
        raise ValueError(f"fixture contract failed {len(failures)}/{len(rows)} rows: {failures}")
    print(f"fixtures={len(expected)} inequivalent_controls={len(expected)} "
          f"undefined_alias_controls=1 optimize={sys.flags.optimize}", flush=True)


def replay(directory: Path, formal: Path, seed: str) -> None:
    dump = directory / "pairs.jsonl"
    fixture_log = directory / "fixtures.jsonl"
    whole_log = directory / "whole-models.jsonl"
    dump.unlink(missing_ok=True)
    fixture_log.unlink(missing_ok=True)
    whole_log.unlink(missing_ok=True)
    models = cases()
    graph_digest = verify_exports(directory, models)
    expect(set(PINS["wholeModelParts"]), {ir_name(*key) for key in models},
           "whole-model count pins")
    pipeline, env = checked_cache(formal)
    default_lean = Path.home() / ".elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"
    lean = Path(os.environ.get("LOWERING_LEAN", default_lean)).resolve(strict=True)
    for filename, expected in PINS["leanRuntime"].items():
        library = lean.parent.parent / "lib/lean" / filename
        expect(digest(library), expected, f"{filename} SHA-256")
        print(f"SHA-256 {expected}  {library}", flush=True)
    for name, binary in (("lean", lean), ("pipeline", pipeline)):
        expect(digest(binary), PINS[name], f"{name} SHA-256")
        record_tool(binary, *(["--version"] if name == "lean" else []))

    driver = [lean, "--run", HERE / "Fixtures.lean"]
    graphs = directory / "graphs.jsonl"
    whole_rows = []
    originals = []
    expected_ids = set()
    for (spec, model), differences in sorted(models.items()):
        ir = directory / "ir" / ir_name(spec, model)
        positive = all(d == "normalisation" for d in differences.values())
        whole_rows.append(check_whole_model(pipeline, graphs, graph_digest, ir, spec, model,
                                            differences, seed))
        if positive:
            probe_seed = ("probe-alpha-only" if seed == "probe-alpha-only" and
                          (spec, model) == INIT_ORDER else "none")
            if seed == "probe-drop-expression" and fixture_id(spec, model, "next") == FOLKLORE_NEXT:
                probe_seed = seed
            raw = checked(run([*driver, "--experimental-extract", probe_seed, graphs, spec, model, ir,
                               *sorted(differences)], env=env))
            rows = decode(raw)
            expect(len(rows), len(differences), f"{spec} {model} extraction count")
            expect({r["part"] for r in rows}, set(differences), f"{spec} {model} extracted parts")
            for row in rows:
                identity = fixture_id(spec, model, row["part"])
                guards = 1 if identity == FOLKLORE_NEXT else 0
                fields = dict(spike=True, proved=False, spikeOnProvedPair=True,
                              leftRenamed=False, rightRenamed=True, bothRenamed=True,
                              rightAlphaEquivalent=True, rightAlphaOnly=False,
                              rightActionAliasesOnly=True, subsetAliasGuards=guards,
                              probedSubsetAliasGuards=guards)
                for key, value in fields.items():
                    expect(row[key], value, f"{identity} {key}")
                for key in ("left", "right", "spikeLifted"):
                    if not isinstance(row[key], str) or not row[key]:
                        raise ValueError(f"{identity} {key}: empty extracted action")
                expected_ids.add(identity)
                originals.append(dict(id=identity, spec=spec, model=model, **row))
                print(f"extract {identity} alpha_only=false right_action_aliases_only=true "
                      f"subset_alias_guards={row['subsetAliasGuards']}->{row['probedSubsetAliasGuards']}",
                      flush=True)
    expect(len(expected_ids), 8, "nonempty extracted comparison gaps")
    pair_bytes = serialize_rows(originals)
    pair_digest = hashlib.sha256(pair_bytes).hexdigest()
    expect(pair_digest, digest(HERE / "pairs.jsonl"), "extracted pairs SHA-256")

    fixture_seed = ["fixture"] if seed == "fixture" else []
    raw = checked(run([*driver, "--experimental-fixtures", *fixture_seed], env=env))
    fixture_rows = decode(raw)
    check_fixture_rows(fixture_rows, expected_ids)
    fixture_bytes = serialize_rows(fixture_rows, compact=True)
    whole_bytes = serialize_rows(whole_rows)

    publish(dump, pair_bytes)
    print(f"extracted pairs={len(originals)} SHA-256={pair_digest} {dump}", flush=True)
    publish(fixture_log, fixture_bytes)
    publish(whole_log, whole_bytes, fail_after_first_row=seed == "publish-first-row")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--experimental", required=True, action="store_true")
    commands = parser.add_subparsers(dest="command", required=True)
    commands.add_parser("prepare").add_argument("directory", type=Path)
    replay_args = commands.add_parser("replay")
    replay_args.add_argument("directory", type=Path)
    replay_args.add_argument("formal_cache", type=Path)
    replay_args.add_argument("--seed", choices=SEEDS, default="none")
    args = parser.parse_args()
    directory = args.directory.resolve()
    if not directory.is_relative_to("/private/tmp") or directory == Path("/private/tmp"):
        parser.error("use a private subdirectory of /private/tmp")
    expect(sys.flags.optimize, 2, "PYTHONOPTIMIZE")
    for path, version in ((Path(sys.executable), "--version"), (tool("just"), "--version"),
                          (tool("git"), "--version")):
        record_tool(path, version)
    if args.command == "prepare":
        prepare(directory)
    else:
        replay(directory, args.formal_cache.resolve(strict=True), args.seed)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, subprocess.CalledProcessError) as error:
        sys.exit(str(error))
