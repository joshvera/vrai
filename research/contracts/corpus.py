"""F0026 standalone contract differential. Run from spock/ via just corpus."""
from __future__ import annotations

from collections import Counter
from dataclasses import asdict, dataclass
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time

MODES = {
    "feasibility": ["--experimental-contract-feasibility"],
    "provider": ["--experimental-contract-feasibility", "--experimental-contract-provider"],
    "public-feasibility": ["--contract-feasibility"],
    "public-provider": ["--contract-feasibility", "--contract-provider"],
}
NO_REQUEST = "model has no contracts"
SURFACE = "../formal/Surface/.lake/build/bin/surface"
RELEASE = Path(os.environ.get("CARGO_TARGET_DIR", "target")) / "release"
CLI = str(RELEASE / "spock")
DUMP = str(RELEASE / "examples/ast_dump")
OBSERVER = str(RELEASE / "examples/contract_inventory")
LEDGER = Path("../ci/props_expected.txt")
# Surface checks the symmetry setting's shape but Rust also rejects the
# SharedWire handler's order-dependent sequence before it emits any IR.
WIRE = "bench/effects/symmetry/two_phase_sym.spock"
PARTIAL = {(WIRE, "shared_wire_sym"), (WIRE, "shared_wire_order_sym")}
ORDER = ("symmetry over RM, but this sequence lists RM's atoms in spock's order, "
         "which renaming them changes: the reduced search would miss states")


# Core identities added after the property census, Rust lowering and
# Surface contracts' exact first refusal, including earlier front-end limits.
ADDITIONS = Path(__file__).with_name("core-018.txt")


def additions() -> dict[str, tuple[str | None, str]]:
    rows = {}
    for line in ADDITIONS.read_text().splitlines():
        key, rust, lean = line.split(" | ")
        if key in rows:
            raise ValueError(f"duplicate core identity {key}")
        rows[key] = (None if rust == "ok" else rust, lean)
    return rows


EXTRA = additions()


@dataclass(frozen=True)
class Observation:
    code: int
    stdout: str
    stderr: str


def run(cmd: list[str]) -> Observation:
    p = subprocess.run(cmd, capture_output=True, text=True, timeout=60)
    return Observation(p.returncode, p.stdout, p.stderr)


def require_exact(label: str, expected: list[str], actual: list[str]) -> None:
    want, got = set(expected), set(actual)
    if len(want) != len(expected) or len(got) != len(actual) or want != got:
        raise ValueError(f"{label}: missing={sorted(want-got)} extra={sorted(got-want)} "
                         f"duplicates={len(expected)-len(want)}/{len(actual)-len(got)}")


def check_declarations(graph: dict, models: list[str]) -> None:
    declared = [item["Model"] for item in graph["files"][0]["ast"]["items"] if "Model" in item]
    require_exact(graph["entry"], [m["name"]["text"] for m in declared],
                  sorted({m.partition("[")[0] for m in models}))
    for model in declared:
        if any("Set" in e and e["Set"]["key"]["text"] == "contracts" for e in model["entries"]):
            raise ValueError(f"{graph['entry']} {model['name']['text']}: "
                             "declares contracts, add reviewed expectations")


def check_responses(outputs: dict[str, Observation], rust: Observation,
                    surface_reason: str = NO_REQUEST) -> None:
    lean = Observation(150, "", surface_reason + "\n")
    expected = {"lean-off": lean}
    for mode in MODES:
        expected["rust-" + mode] = rust
        expected["lean-" + mode] = lean
    if outputs != expected:
        raise ValueError(f"unexpected contract response: {outputs}")


def classify(requests: int, baseline: bytes, enabled: bytes,
             outputs: dict[str, Observation], warnings: str = "",
             surface_reason: str = NO_REQUEST) -> str:
    if requests != 0:
        raise ValueError(f"{requests} applicable contract requests need an expectation")
    if not baseline or baseline != enabled:
        raise ValueError("ordinary and contract IR differ")
    check_responses(outputs, Observation(150, "", warnings + NO_REQUEST + "\n"), surface_reason)
    return NO_REQUEST


def check_surface(d0: Observation, total: int) -> None:
    wider = [f"wider {f} {m}: lower.rs rejects: {ORDER}" for f, m in PARTIAL]
    rejected = [(k, r, l) for k, (r, l) in EXTRA.items() if r]
    messages = [f"msg {k}: lower.rs: {r} | check: {l}" for k, r, l in rejected if r != l]
    summary = (f"models: {total-len(wider)} agree ({len(rejected)} rejected by both, "
               f"{len(rejected)-len(messages)} with the same first message), {len(wider)} accepted only by check, "
               "0 rejected only by check (D0 failures); 0 entries the parser rejected")
    if d0.code or d0.stderr:
        raise ValueError(f"Surface failure: {d0}")
    require_exact("Surface baseline", [*wider, *messages, summary], d0.stdout.splitlines())


def inventory(files: list[str], cmd: list[str]) -> dict[str, dict]:
    lines = subprocess.check_output([*cmd, *files], timeout=120).splitlines()
    records = [json.loads(line) for line in lines]
    require_exact(cmd[0], files, [r["entry"] for r in records])
    for record in records:
        if "error" in record:
            raise ValueError(f"{record['entry']}: {record['error']}")
    return {r["entry"]: r for r in records}


def observe(spec: str, model: str, graph: Path) -> dict[str, Observation]:
    rust = [CLI, "check", "--model", model, spec]
    lean = [SURFACE, "contracts", str(graph), model]
    outputs = {"lean-off": run(lean)}
    for mode, flags in MODES.items():
        outputs["rust-" + mode] = run(rust + flags)
        outputs["lean-" + mode] = run(lean + flags)
    return outputs


def expected_response(spec: str, model: str) -> tuple[str | None, str]:
    if (spec, model) in PARTIAL:
        return ORDER, NO_REQUEST
    return EXTRA.get(f"{spec} {model}", (None, NO_REQUEST))


def compare(graph: Path, spec: str, model: str, loaded: dict, row: dict) -> None:
    ir = graph.with_suffix(".ir")
    ir.unlink(missing_ok=True)
    ordinary = run([CLI, "check", "--ir-json", str(ir), "--model", model, spec])
    outputs = observe(spec, model, graph)
    row["ordinary"] = asdict(ordinary)
    row["observations"] = {k: asdict(v) for k, v in outputs.items()}
    refusal, surface = expected_response(spec, model)
    row["surface_reason"] = surface
    if refusal:
        if (ordinary.code != 150 or ordinary.stdout or ir.exists() or
                ordinary.stderr.splitlines()[:1] != ["error: " + refusal] or
                loaded.get("errors") != [refusal]):
            raise ValueError(f"unexpected lowering result: {ordinary}")
        check_responses(outputs, ordinary, surface)
        row.update(status="refused", reason=refusal)
        return
    if ordinary.code != 0 or not ir.is_file():
        raise ValueError(f"ordinary lowering failed: {ordinary}")
    if "errors" in loaded:
        raise ValueError(f"contract lowering failed: {loaded['errors']}")
    baseline, enabled = ir.read_bytes(), loaded["ir"].encode()
    row["ir_sha256"] = hashlib.sha256(baseline).hexdigest()
    row["enabled_ir_sha256"] = hashlib.sha256(enabled).hexdigest()
    row["requests"] = loaded["requests"]
    row["reason"] = classify(loaded["requests"], baseline, enabled, outputs, ordinary.stderr, surface)
    row["status"] = "refused"


def main(out: Path) -> None:
    started = time.monotonic()
    out.mkdir(exist_ok=True, parents=True)
    files = sorted(str(p) for d in ("examples", "specs", "bench/effects")
                   for p in Path(d).rglob("*.spock") if p.is_file())
    graphs = inventory(files, [DUMP, "--inventory"])
    suite = inventory(files, [OBSERVER])
    expected = [line.split(" | ")[0] for line in LEDGER.read_text().splitlines()
                if not line.startswith("#") and " | model | " in line]
    if len(expected) < 264:
        raise ValueError("expected at least 264 reviewed core identities")
    expected.extend(EXTRA)
    require_exact("core", expected, [f"{f} {m}" for f, g in graphs.items()
                                    if not f.startswith("bench/") for m in g["models"]])
    effects = sum(len(g["models"]) for f, g in graphs.items() if f.startswith("bench/"))
    if effects < 56:
        raise ValueError(f"effects inventory shrank to {effects}")
    manifest = {
        "head": subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip(),
        "recipe": "just corpus", "flags": MODES, "core": len(expected), "effects": effects,
        "run": os.environ.get("GITHUB_RUN_ID"), "attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
        "sha256": {p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
                   for p in [CLI, DUMP, OBSERVER, SURFACE, str(LEDGER), str(ADDITIONS), *files]},
    }
    (out / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
    counts = {"core": Counter(), "effects": Counter()}
    with tempfile.TemporaryDirectory() as tmp, (out / "models.jsonl").open("w") as sink:
        graph = Path(tmp) / "one.json"
        full = Path(tmp) / "all.jsonl"
        full.write_text("".join(json.dumps(g) + "\n" for g in graphs.values()))
        d0 = run([SURFACE, "d0", str(full), str(len(expected) + effects)])
        (out / "surface.txt").write_text(d0.stdout + d0.stderr)
        for spec, entry in graphs.items():
            group = "effects" if spec.startswith("bench/") else "core"
            models = entry["models"]
            check_declarations(entry, models)
            observed = suite[spec]["rows"]
            require_exact(spec, models, [r["model"] for r in observed])
            require_exact(spec, models, list(entry["lowered"]))
            # ast_dump can only inventory requests for models with emitted IR.
            accepted = [m for m in models if entry["lowered"][m] is None]
            require_exact(spec, accepted, [r["model"] for r in entry["inventory"]])
            graph.write_text(json.dumps(entry))
            for loaded in observed:
                model = loaded["model"]
                row = {"group": group, "entry": spec, "model": model}
                try:
                    error = entry["lowered"][model]
                    if error != expected_response(spec, model)[0]:
                        raise ValueError(f"unexpected baseline: {error}")
                    compare(graph, spec, model, loaded, row)
                except (ValueError, subprocess.TimeoutExpired, OSError) as error:
                    row.update(status="failed", reason=str(error))
                    print(spec, model, error, flush=True)
                counts[group][row["status"]] += 1
                print(json.dumps(row), file=sink, flush=True)
    summary = ["| Corpus | Passed | Refused with reason | Failed |", "|---|---:|---:|---:|"]
    for group, c in counts.items():
        summary.append(f"| {group} | {c['passed']} | {c['refused']} | {c['failed']} |")
    summary.extend(["", "All modes must refuse each model with its expected diagnostic.",
                    "See models.jsonl for Rust and Surface reasons. No contract evidence is emitted.",
                    f"Elapsed {time.monotonic()-started:.1f} seconds.", "", d0.stdout])
    report = "\n".join(summary)
    print(report)
    (out / "summary.md").write_text(report)
    check_surface(d0, len(expected) + effects)
    if any(c["failed"] for c in counts.values()):
        raise SystemExit("unexplained contract results")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
