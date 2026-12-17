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
from typing import NamedTuple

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
         "diagnostic-surrogate", "publish-first-row", "fixture-duplicate-key")
JsonObject = dict[str, object]
ELAPSED_MS = object()


class Expected(NamedTuple):
    comparisons: list[JsonObject]
    extracts: dict[tuple[str, str], list[JsonObject]]
    fixtures: list[JsonObject]
    pairs_digest: str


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


def unique_object(pairs: list[tuple[str, object]]) -> JsonObject:
    obj: JsonObject = {}
    for key, value in pairs:
        if key in obj:
            raise ValueError(f"duplicate JSON key {key!r}")
        obj[key] = value
    return obj


def invalid_json_constant(value: str) -> None:
    raise ValueError(f"invalid JSON constant {value!r}")


def load_json(data: bytes, label: str) -> object:
    try:
        return json.loads(data.decode("utf-8"), object_pairs_hook=unique_object,
                          parse_constant=invalid_json_constant)
    except ValueError as error:
        raise ValueError(f"{label}: {error}") from error


def decode(data: bytes, label: str) -> list[JsonObject]:
    rows = []
    for index, line in enumerate(data.splitlines(), 1):
        row = load_json(line, f"{label} line {index}")
        if type(row) is not dict:
            raise ValueError(f"{label} line {index}: expected JSON object")
        rows.append(row)
    return rows


def match_observation(actual: object, wanted: object, label: str) -> None:
    # Millisecond durations are chosen by the real CLI at run time.
    if wanted is ELAPSED_MS:
        if type(actual) is not int or actual < 0:
            raise ValueError(f"{label}: expected nonnegative integer, observed {actual!r}")
        return
    if type(actual) is not type(wanted):
        raise ValueError(f"{label}: expected {type(wanted).__name__}, observed {type(actual).__name__}")
    if isinstance(wanted, dict):
        if actual.keys() != wanted.keys():
            missing = sorted(wanted.keys() - actual.keys())
            unknown = sorted(actual.keys() - wanted.keys())
            raise ValueError(f"{label}: missing keys {missing}, unknown keys {unknown}")
        for key, value in wanted.items():
            match_observation(actual[key], value, f"{label}.{key}")
    elif isinstance(wanted, list):
        expect(len(actual), len(wanted), f"{label} count")
        for index, (value, expected) in enumerate(zip(actual, wanted, strict=True)):
            match_observation(value, expected, f"{label}[{index}]")
    else:
        if isinstance(actual, str):
            try:
                actual.encode("utf-8")
            except UnicodeEncodeError as error:
                raise ValueError(f"{label}: expected UTF-8 encodable string") from error
        expect(actual, wanted, label)


def validate_rows(rows: list[JsonObject], wanted: list[JsonObject], label: str) -> None:
    if not wanted:
        raise ValueError(f"{label}: empty expected inventory")
    match_observation(rows, wanted, label)


def load_expected(pairs: bytes | None = None) -> Expected:
    inventory = load_json((HERE / "expected.json").read_bytes(), "expected.json")
    comparisons = inventory["comparisons"]
    for row in comparisons:
        for field in ("load_ms", "elab_ms", "check_ms"):
            expect(row["verdict"][field], "@elapsed-ms", f"expected.json timing rule {field}")
            row["verdict"][field] = ELAPSED_MS
    extracts: dict[tuple[str, str], list[JsonObject]] = {}
    if pairs is None:
        pairs = (HERE / "pairs.jsonl").read_bytes()
    for row in decode(pairs, "pairs.jsonl"):
        extracts.setdefault((row["spec"], row["model"]), []).append(
            {key: value for key, value in row.items() if key not in ("id", "spec", "model")})
    return Expected(comparisons, extracts, inventory["fixtures"], hashlib.sha256(pairs).hexdigest())


PINS = load_json((HERE / "inputs.json").read_bytes(), "inputs.json")


def inventory(data: bytes) -> tuple[JsonObject, list[JsonObject]]:
    expect(hashlib.sha256(data).hexdigest(), PINS["inventory"], "inventory SHA-256")
    summary, *rows = decode(data, "pinned translation inventory")
    expect(len(rows), 264, "corrected inventory population")
    expect(len({r["model"] for r in rows}), len(rows), "distinct inventory models")
    for row in rows:
        expect(row["accepted"], True, "accepted")
        expect(row["ir"], True, "IR present")
        expect(type(row["proved"]) is bool, True, "typed proved verdict")
    return summary, rows


def cases(data: bytes | None = None) -> dict[tuple[str, str], dict[str, str]]:
    if data is None:
        data = checked(run(["git", "--no-replace-objects", "show",
                            f"{INVENTORY}:research/translation-gaps/inventory.jsonl"], REPO))
    summary, rows = inventory(data)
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
    graph_rows = decode(graph_bytes, "pinned graph input")
    hashes = {row["entry"]: hashlib.sha256(line).hexdigest()
              for row, line in zip(graph_rows, graph_lines, strict=True)}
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


def check_whole_model(pipeline: Path, graphs: Path, graph_digest: str, ir: Path, spec: str,
                      model: str, seed: str) -> JsonObject:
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

    response = whole.stdout
    if at_seed_model and seed == "duplicate-proved":
        response = b'{"proved":{"refused":"init"},' + response.lstrip()[1:]
    verdict = load_json(response, f"{label} compared response")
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
    return dict(argv=actual, entry=entry_arg, model=model_arg, exit=whole.returncode,
                graphFileSha256=actual_graph_digest, graphEntrySha256=PINS["graphs"][entry_arg],
                irSha256=actual_ir_digest, verdict=verdict)


def replay(directory: Path, formal: Path, seed: str) -> None:
    for name in ("pairs.jsonl", "fixtures.jsonl", "whole-models.jsonl"):
        (directory / name).unlink(missing_ok=True)
    models = cases()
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
    check_fixtures(directory, pipeline, lean, env, models, load_expected(), seed)


def check_fixtures(directory: Path, pipeline: Path, lean: Path, env: dict[str, str],
                   models: dict[tuple[str, str], dict[str, str]], expected: Expected,
                   seed: str = "none") -> None:
    dump = directory / "pairs.jsonl"
    fixture_log = directory / "fixtures.jsonl"
    whole_log = directory / "whole-models.jsonl"
    graph_digest = verify_exports(directory, models)
    expect(set(PINS["wholeModelParts"]), {ir_name(*key) for key in models},
           "whole-model count pins")
    driver = [lean, "--run", HERE / "Fixtures.lean"]
    graphs = directory / "graphs.jsonl"
    normalisation = {key: sorted(diffs) for key, diffs in sorted(models.items())
                     if all(diagnostic == "normalisation" for diagnostic in diffs.values())}
    expect([(r["entry"], r["model"], r["exit"], r["verdict"]["parts"])
            for r in expected.comparisons],
           [(spec, model, 0 if (spec, model) in normalisation else 1,
             PINS["wholeModelParts"][ir_name(spec, model)]) for spec, model in sorted(models)],
           "comparison inventory routes")
    expect({key: [r["part"] for r in rows] for key, rows in expected.extracts.items()},
           normalisation, "extraction inventory routes")

    whole_rows = [check_whole_model(pipeline, graphs, graph_digest,
                                    directory / "ir" / ir_name(spec, model), spec, model, seed)
                  for spec, model in sorted(models)]
    compared = [{key: row[key] for key in ("entry", "model", "exit", "verdict")}
                for row in whole_rows]
    validate_rows(compared, expected.comparisons, "whole-model comparisons")
    for row in compared:
        verdict = row["verdict"]
        differing = ",".join(d["part"] for d in verdict["proved"]["diffs"])
        print(f"pipeline {row['entry']} {row['model']} exit={row['exit']} parts={verdict['parts']} "
              f"spike={str(verdict['ok']).lower()} proved={str(verdict['proved']['checked']).lower()} "
              f"differing={differing}", flush=True)

    originals = []
    expected_ids = set()
    for (spec, model), parts in normalisation.items():
        ir = directory / "ir" / ir_name(spec, model)
        probe_seed = ("probe-alpha-only" if seed == "probe-alpha-only" and
                      (spec, model) == INIT_ORDER else "none")
        if seed == "probe-drop-expression" and fixture_id(spec, model, "next") == FOLKLORE_NEXT:
            probe_seed = seed
        raw = checked(run([*driver, "--experimental-extract", probe_seed, graphs, spec, model, ir,
                           *parts], env=env))
        label = f"{spec} {model} extracted pairs"
        rows = decode(raw, label)
        validate_rows(rows, expected.extracts[spec, model], label)
        for row in rows:
            identity = fixture_id(spec, model, row["part"])
            expected_ids.add(identity)
            originals.append(dict(id=identity, spec=spec, model=model, **row))
            print(f"extract {identity} alpha_only=false right_action_aliases_only=true "
                  f"subset_alias_guards={row['subsetAliasGuards']}->{row['probedSubsetAliasGuards']}",
                  flush=True)
    expect(len(expected_ids), 8, "nonempty extracted comparison gaps")
    pair_bytes = serialize_rows(originals)
    pair_digest = hashlib.sha256(pair_bytes).hexdigest()
    expect(pair_digest, expected.pairs_digest, "extracted pairs SHA-256")

    fixture_seed = ["fixture"] if seed == "fixture" else []
    raw = checked(run([*driver, "--experimental-fixtures", *fixture_seed], env=env))
    if seed == "fixture-duplicate-key":
        original = b'"spike":true'
        if original not in raw:
            raise ValueError("duplicate fixture seed did not find spike:true")
        raw = raw.replace(original, b'"spike":false,"spike":true', 1)
    fixture_rows = decode(raw, "Lean fixtures")
    validate_rows(fixture_rows, expected.fixtures, "Lean fixtures")
    expect({r["id"] for r in fixture_rows}, expected_ids | {"undefined_alias"}, "fixture coverage")
    expect(len(fixture_rows), len(expected_ids) + 1, "distinct fixture count")
    for row in fixture_rows:
        print("fixture " + json.dumps(row, sort_keys=True), flush=True)
    print(f"fixtures={len(expected_ids)} inequivalent_controls={len(expected_ids)} "
          f"undefined_alias_controls=1 optimize={sys.flags.optimize}", flush=True)
    fixture_bytes = serialize_rows(fixture_rows, compact=True)
    whole_bytes = serialize_rows(whole_rows)

    publish(dump, pair_bytes)
    print(f"extracted pairs={len(originals)} SHA-256={pair_digest} {dump}", flush=True)
    publish(fixture_log, fixture_bytes)
    publish(whole_log, whole_bytes, fail_after_first_row=seed == "publish-first-row")


def record_environment() -> None:
    expect(sys.flags.optimize, 2, "PYTHONOPTIMIZE")
    for path, version in ((Path(sys.executable), "--version"), (tool("just"), "--version"),
                          (tool("git"), "--version")):
        record_tool(path, version)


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
    record_environment()
    if args.command == "prepare":
        prepare(directory)
    else:
        replay(directory, args.formal_cache.resolve(strict=True), args.seed)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, subprocess.CalledProcessError) as error:
        sys.exit(str(error))
