"""Check the evidence contract both before publication and after download."""
from hashlib import sha256
from pathlib import Path
import os
import re
import subprocess
import sys

from evidence import (EXPECTED, PIPE, PROBE, ROOT, SPOCK, decode, exact, graphs,
                      kernel, observe, pairs, require, sources)


PHASES = {
    "export": "bootstrap provenance export",
    "native": "bootstrap provenance compare export inputs build probes checks",
    "compare": "bootstrap provenance compare",
}
# SHA256 of the sorted source.sha256 records from the two pinned trees.
SOURCE_DIGEST = {
    "parent": "7348cb485ef330b0e1b2cb1439cb6456962480a6039f4bd2173030819a66f598",
    "head": "5ee29a70b913dc05e0a805cf34b38b99c8e0226a349cb9edc71f914bda1460d9",
}


def data(path):
    require(path.is_file() and path.stat().st_size, f"missing or empty {path}")
    return path.read_text()


def digest(path):
    with path.open("rb") as f:
        return sha256(f.read()).hexdigest()


def binaries(path, names):
    rows = data(path).splitlines()
    require(all(re.fullmatch(r"[0-9a-f]{64}  .+", row) for row in rows), path)
    require([Path(row[66:]).name for row in rows] == names.split(), path)


def provenance(out, stage, side):
    pin = os.environ["BASE" if side == "parent" else "CANDIDATE"]
    identity = [os.environ[k] for k in ("GITHUB_SHA", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT")]
    require(data(out / "identity").split() == identity + [stage, side, pin], "wrong producer")
    for name in ("driver.sha256", "driver.diff", "expected.diff"):
        require(data(out / name) == data(Path(os.environ["OUT"]) / name), name)
    source = sorted(data(out / "source.sha256").splitlines(True), key=lambda line: line[66:])
    require(sha256("".join(source).encode()).hexdigest() == SOURCE_DIGEST.get(side, SOURCE_DIGEST["head"]),
            "source provenance")
    status = []
    for phase in PHASES[stage].split():
        log = out / f"{phase}.log"
        require(log.stat().st_size > 0, log)
        status.append(f"{phase} exit=0 capture=0 sha256={digest(log)}")
    require(data(out / "status.txt").splitlines() == status, "incomplete or failed phase or log capture")
    if stage != "export":
        for name in ("parent.manifest", "head.manifest"):
            data(out / name)
    if stage != "compare":
        tools = "rustc cargo python3 just" + (" lean lake" if stage == "native" else "")
        binaries(out / "tools.sha256", tools)
        binaries(out / "exporter.sha256", "surface_ast_dump")
    if stage == "native":
        binaries(out / "native.sha256", "pair observe surface pipeline")
        for name in ("surface-build.log", "lakefile.toml", "lake-manifest.json"):
            data(out / name)
    return pin


def expected_commands(out, stage):
    # Use the producer's paths, including when validating a downloaded artifact.
    inputs = Path(os.environ["OUT"]) / "inputs"
    exporter = SPOCK / "target/release/examples/surface_ast_dump"
    shards = sources()
    for key, (cwd, names) in shards.items():
        for variant, flags in (("raw", []), ("types", ["--types"]), ("inventory", ["--inventory"])):
            yield f"inputs/{key}.{variant}", cwd, [exporter, *flags, *names]
        require(data(out / "inputs" / f"{key}.entries").splitlines() == names, key)
        rows = decode(data(out / "inputs" / f"{key}.ledger"))
        require([r["entry"] for r in rows] == names, key)
        for r in rows:
            expected = EXPECTED[r["entry"]]
            if isinstance(expected, list):
                require(r["models"] == expected and "error" not in r, r["entry"])
                exact(r["entry"], expected, r["lowered"])
            else:
                require(r == {"entry": r["entry"], "error": expected}, r["entry"])
    surface = sorted(shards["bench"][1] + shards["corpus"][1])
    yield "inputs/rewritten", ROOT, [exporter, "--rewritten", *shards["cases"][1],
                                     *("spock/" + p for p in surface)]
    for name in ("surface.raw", "surface.types", "trir.raw"):
        require((out / "inputs" / name).stat().st_size, name)
    if stage == "export":
        return
    probes = Path(os.environ["RUNNER_TEMP"]) / "native/.lake/build/bin"
    surface = ROOT / "formal/Surface/.lake/build/bin/surface"
    pipeline = PIPE / ".lake/build/bin/pipeline"
    yield "results/pairs", ROOT, [probes / "pair"]
    for key in shards:
        raw = inputs / f"{key}.raw"
        yield f"results/{key}.records", ROOT, [probes / "observe", raw]
        for op in ("why", "mono"):
            yield f"results/{key}.{op}", ROOT, [surface, op, raw]
    for key in ["surface", "cases", "negative", "extra", "other", "discipline", "fragment", "leaf"]:
        raw = inputs / f"{key}.raw"
        minimum = {"surface": "280", "cases": "230"}.get(key, "1")
        yield f"results/{key}.roundtrip", ROOT, [surface, "roundtrip", raw]
        yield f"results/{key}.d0", ROOT, [surface, "d0", raw, minimum]
        yield f"results/{key}.d05", ROOT, [surface, "d05", inputs / f"{key}.types",
                                         "70000" if key == "surface" else "0"]
    yield "results/production.txt", ROOT, [pipeline, "trcensus", inputs / "corpus.raw"]
    yield "results/properties.txt", ROOT, [pipeline, "trcensus", inputs / "corpus.inventory"]
    yield "results/cases-census.txt", ROOT, [pipeline, "trcensus", inputs / "trir.raw", "29"]
    yield "results/rewrites", ROOT, [surface, "rewrite", inputs / "rewritten", "140"]
    for op, n in [("rewrite", "20"), ("d0", "30")]:
        yield f"results/{op}-mutants", ROOT, [f"tools/surface/{op}_mutants.sh", "1", n]
    yield "kernel.txt", PIPE, ["lake", "env", "lean", "-j1", PROBE / "blocker.lean"]
    yield "fragment.txt", PIPE, ["just", "experimental-fragment", exporter, "complete"]


def check_mono(path):
    # Surface prints nothing when no accepted model has a nonempty monoTy.
    require(path.is_file(), f"missing mono output: {path}")
    expected = {
        "cases.mono": ("tools/surface/cases/case0242_p_garage.spock mc: "
                       "725 types, 416 names, 51 patterns, 0 clashes in 71 instances"),
        "leaf.mono": ("leaf-fixtures/laws.spock demo: "
                      "2 types, 1 names, 0 patterns, 0 clashes in 2 instances"),
    }.get(path.name)
    if expected:
        prefix = expected.partition(":")[0] + ":"
        rows = [line for line in path.read_text().splitlines() if line.startswith(prefix)]
        require(rows == [expected], f"{path}: expected exactly one row for {prefix} got {rows}")


def validate(out, stage, side):
    pin = provenance(out, stage, side)
    if stage == "compare":
        return
    commands = graphs(out / "commands.jsonl")
    for actual, (name, cwd, argv) in zip(commands, expected_commands(out, stage), strict=True):
        rc = int(side == "parent" and name == "kernel.txt")
        require(actual == [str(cwd), list(map(str, argv)), rc, name], f"command/status: {name}")
        require((out / (name + ".stderr")).is_file(), name + ".stderr")
        if name.endswith(".mono"):
            check_mono(out / name)
        else:
            require((out / name).stat().st_size, name)
    if stage == "native":
        results = out / "results"
        for key in ("production", "properties", "cases-census"):
            require(isinstance(decode(data(results / f"{key}.rust-refused.json")), list), key)
        coverage = decode(data(results / "coverage.json"))
        require(coverage["pairs"] == pairs(results / "pairs"), "pair counts")
        for key, (_, names) in sources().items():
            count = sum(len(EXPECTED[p]) for p in names if isinstance(EXPECTED[p], list))
            errors = sum(isinstance(EXPECTED[p], str) for p in names)
            row = coverage[key]
            ledger = decode(data(out / "inputs" / f"{key}.ledger"))
            require(row == observe(ledger, results / f"{key}.records"), f"{key} observations")
            require(row["models"] == count and row.get("parser_errors", 0) == errors and
                    row.get("ok", 0) + row.get("error", 0) == 2 * count and
                    row.get("recording_witnesses", 0) == int(key in ("leaf", "cases")), key)
        script = subprocess.check_output(["git", "show", f"{pin}:formal/Pipeline/scripts/FragmentTest.lean"],
                                         text=True)
        common = kernel(side, out / "kernel.txt", out / "fragment.txt", script)
        require(data(results / "common-fragment.txt") == common, "fragment transcript")


if __name__ == "__main__":
    stage, side, directory = sys.argv[1:]
    validate(Path(directory), stage, side)
    print(f"Verified {stage} evidence for {side}")
