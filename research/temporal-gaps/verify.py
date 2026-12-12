"""Run opt-in temporal translation fixtures against the pinned F0019 pipeline."""

import argparse
import csv
import hashlib
import json
import os
import re
import subprocess
import sys
from collections import Counter
from pathlib import Path
from tempfile import mkdtemp

HERE = Path(__file__).resolve().parent
BASE = "64ef4b929c4ec0eb9732b8fbe6e985bbd4c406ab"
INVENTORY_SHA256 = "5038de39a0da475d965033de74da5ca01caec639a8e0cfd0467351030ee449be"
TABLE = "requests.tsv"
MODEL = "witness"


class CheckError(ValueError):
    def __init__(self, subject, error):
        super().__init__(error)
        self.subject = subject


def expect(actual, expected, subject):
    # JSON equality distinguishes Booleans from integers.
    if json.dumps(actual, sort_keys=True) != json.dumps(expected, sort_keys=True):
        raise CheckError(subject, f"{subject}: expected {expected!r}, got {actual!r}")


def sha256(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def json_lines(content):
    return [json.loads(line) for line in content.splitlines()]


def unique(rows, key):
    indexed = {key(row): row for row in rows}
    expect(len(indexed), len(rows), "unique observation identities")
    return indexed


def run(argv, cwd, log, exit_codes=(0,)):
    result = subprocess.run(argv, cwd=cwd, capture_output=True, text=True, timeout=120)
    Path(f"{log}.stdout").write_text(result.stdout)
    Path(f"{log}.stderr").write_text(result.stderr)
    Path(f"{log}.command").write_text(f"{argv!r}\ncwd={cwd}\nexit={result.returncode}\n")
    if result.returncode not in exit_codes:
        raise ValueError(f"unexpected exit {result.returncode}: {log}.command")
    return result


def line_of(source, offset):
    return source.count(b"\n", 0, offset) + 1


def documents(scratch, cases):
    by_model = {}
    inventory = scratch / "inventory.jsonl"
    expect(sha256(inventory), INVENTORY_SHA256, "pinned inventory SHA-256")
    _, *entries = json_lines(inventory.read_text())
    checking = Counter()
    for row in entries:
        path, model = row["model"].split(maxsplit=1)
        for request, info in row["requests"].items():
            kind, name = request.split(maxsplit=1)
            if kind != "temporal":
                continue
            if info["error"] is not None:
                expect(row["accepted"], True, (path, model))
                fair = [int(n) for n in row["settings"].split()[0].removeprefix("fair=").split("/")]
                by_model[path, model, name] = (info["error"], fair)
            elif info["cli"] in ("unsupported:shape", "unsupported:constraints not supported"):
                checking[info["cli"]] += 1
    expect(dict(checking), {"unsupported:shape": 5, "unsupported:constraints not supported": 19},
           "checker-only requests in the pinned ledger")
    with (HERE / TABLE).open() as f:
        rows = unique(list(csv.DictReader(f, delimiter="\t")),
                      lambda r: (r["source"].removeprefix("spock/"), r["model"], r["property"]))
    expect(len(rows), 41, "documented requests")
    expect(sorted(rows), sorted(by_model), "request identities against inventory")
    expect(len({(path, model) for path, model, _ in rows}), 33, "affected models")
    for key, row in rows.items():
        expect(cases[row["family"]]["diagnostic"], by_model[key][0], key)
    return rows, by_model, checking


def source_files(work, cases, mutant):
    selected = {}
    for case, spec in cases.items():
        template = (HERE / "templates" / f"{spec['template']}.spock").read_text()
        variants = {"rejected": spec["rejected"], "neighbor": spec["neighbor"]}
        if "unwrapped" in spec:
            variants["unwrapped"] = spec["unwrapped"]
        for variant, body in variants.items():
            # Seed faults in the exact input to ast_dump -> trcensus.
            if mutant == "translate" and (case, variant) == ("bounded_leads_to", "rejected"):
                body = spec["neighbor"]
            name = spec["property"]
            return_type = "Temporal"
            if case == "fairness_value" and variant == "rejected":
                return_type = "Fairness"
            definition = f"fn {name}() -> {return_type} {{ {body} }}"
            path = f"{case}-{variant}.spock"
            source = template.replace("@DEFINITION@", definition).replace("@PROPERTY@", name)
            # Rust requires a whole qualitative probability property on random models.
            source = source.replace("@CHOICE@", "any" if variant == "neighbor" else "random")
            source = source.replace("@FAIRNESS@", spec.get("fairness_declaration", ""))
            if mutant == "omit" and (case, variant) == ("once", "neighbor"):
                source = source.replace(f"[State::{name}]", "[]")
            if mutant == "fairness" and (case, variant) == ("possibly_fair", "neighbor"):
                source = source.replace("weakly_fair(State::acknowledge), ", "")
            if mutant == "checker" and (case, variant) == ("temporal_call", "neighbor"):
                source = source.replace(body, "always(eventually(State::in_sync))")
            (work / path).write_text(source)
            selected[path] = (case, variant)
    return {} if mutant == "empty" else selected


def census(ast, pipeline, paths, cwd, log, label):
    dump = run([ast, "--inventory", *paths], cwd, log / f"{label}-export")
    graphs = unique(json_lines(dump.stdout), lambda r: r["entry"])
    expect(sorted(graphs), sorted(paths), f"{label} exported entries")
    observation = run([pipeline, "trcensus", log / f"{label}-export.stdout"], cwd,
                      log / f"{label}-census")
    *rows, summary = json_lines(observation.stdout)
    if not rows or type(summary["models"]) is not int or summary["models"] <= 0:
        raise ValueError(f"{label}: no observed models")
    expect(summary, {"models": summary["models"], "accepted": summary["models"],
                     "spock_refuses": 0, "accepted_spock_refuses": 0}, f"{label} census totals")
    requests = unique([r for r in rows if "requests" in r], lambda r: r["entry"])
    counts = unique([r for r in rows if "spec" in r], lambda r: (r["spec"], r["model"]))
    expect(len(counts), summary["models"], f"{label} model coverage")
    expect(sorted(requests), sorted(graphs), f"{label} request entries")
    return graphs, requests, counts


def effective_claim(graph, request, model, name, fair):
    expect(graph["lowered"][model], None, (model, "Rust accepted"))
    claimed = unique(request["requests"], lambda r: r["model"])[model]
    rust = unique(graph["inventory"], lambda r: r["model"])[model]
    props = unique([p for p in claimed["claims"] if p["kind"] == "temporal"], lambda r: r["name"])
    expect(claimed["fairness"], fair[0], (model, "fairness declared"))
    expect(rust["fairness"], fair[1], (model, "Rust fairness binders"))
    if name not in props or name not in rust["temporal"]:
        raise CheckError("missing request", f"{model}: missing effective request {name}")
    return props[name]


def corpus(scratch, ast, pipeline, rows, expected, log):
    cwd = scratch / "base" / "spock"
    paths = sorted({path for path, _, _ in rows})
    pins = {}
    for line in (HERE / "sources.sha256").read_text().splitlines():
        digest, path = line.split(maxsplit=1)
        pins[path] = digest
    expect({path: sha256(cwd / path) for path in paths}, pins, "corpus source SHA-256 before export")
    graphs, requests, observed = census(ast, pipeline, paths, cwd, log, "corpus")
    for path, graph in graphs.items():
        expect([file["path"] for file in graph["files"]], [path], (path, "graph source closure"))
    expect({path: sha256(cwd / path) for path in paths}, pins, "corpus source SHA-256 after census")
    errors = []
    for (path, model), obs in observed.items():
        model_claims = unique(requests[path]["requests"], lambda r: r["model"])[model]["claims"]
        aliases = unique([c for c in model_claims if c["kind"] == "temporal"], lambda c: c["alias"])
        for alias, error in obs["unsupported"]:
            errors.append(((path, model, aliases[alias]["name"]), error))
    errors = dict(unique(errors, lambda r: r[0]).values())
    expect(sorted(errors), sorted(expected), "observed corpus rejection identities")

    for key, row in rows.items():
        path, model, name = key
        error, (declared, lean_count, rust_count) = expected[key]
        obs = observed[path, model]
        claim = effective_claim(graphs[path], requests[path], model, name, (bool(declared), rust_count))
        expect(obs["fairness"], lean_count, (key, "Lean expanded fairness"))
        expect("fairness" in obs["ignored"], False, (key, "ignored fairness"))
        expect(errors[key], error, key)
        expect(claim["file"], path, (key, "claim source"))
        source = (cwd / path).read_bytes()
        text = source.decode()
        expect(line_of(source, claim["offset"]), int(row["request_line"]), (key, "request line"))
        for field, header in (
            ("model_line", rf"^model {re.escape(model)}\b"),
            ("definition_line", rf"^    fn {name.split('::')[1]}\(\) -> (?:Temporal|Fairness)\b"),
        ):
            starts = [text.count("\n", 0, m.start()) + 1 for m in re.finditer(header, text, re.M)]
            expect(starts, [int(row[field])], (key, field))
    print(f"corpus: {len(paths)} source files, {len(observed)} lowered and translated models, "
          f"{len(rows)} rejected requests across 33 models")


def fixtures(ast, pipeline, cases, log, mutant):
    work = log / "fixtures"
    work.mkdir()
    selected = source_files(work, cases, mutant)
    if not selected:
        raise CheckError("empty fixtures", "fixtures: zero cases")
    source_pins = {path: sha256(work / path) for path in selected}
    (log / "fixture-sources.sha256.json").write_text(json.dumps(source_pins, indent=2) + "\n")
    graphs, requests, counts = census(ast, pipeline, sorted(selected), work, log, "fixtures")
    expect(sorted(counts), sorted((path, MODEL) for path in selected), "fixture model identities")
    for path, (case, variant) in selected.items():
        spec = cases[case]
        name = spec["property"]
        lean_count, rust_count = spec["fairness"]
        request = requests[path]
        obs = counts[path, MODEL]
        claim = effective_claim(graphs[path], request, MODEL, f"State::{name}", (rust_count > 0, rust_count))
        expect(claim["alias"], name, path)
        expect(len(request["requests"][0]["claims"]), 1, path)
        expect(graphs[path]["inventory"][0]["temporal"], [f"State::{name}"], (path, "Rust identity"))
        expect(obs["ok"], True, path)
        expect(obs["fairness"], lean_count, path)
        expect("fairness" in obs["ignored"], False, path)

        error = {"neighbor": None, "rejected": spec["diagnostic"],
                 "unwrapped": spec.get("unwrapped_diagnostic")}[variant]
        expect(obs["translated"], [] if error else [name], (path, "translated"))
        expect(obs["unsupported"], [[name, error]] if error else [], (path, "unsupported"))
        graph = log / f"{path}.json"
        graph.write_text(json.dumps(graphs[path]))
        checked = run([pipeline, "props", graph, MODEL], work, log / f"props-{path}", (0, 1))
        report = json.loads(checked.stdout)
        expect(report["model"], MODEL, path)
        if type(report["states"]) is not int or report["states"] <= 0:
            raise ValueError(f"{path}: checker did not reach a state")
        [prop] = report["properties"]
        expect(prop["property"], name, path)
        if error:
            expect(prop["verdict"], f"not modelled: {error}", path)
        elif "checker_neighbor" in spec:
            expect(prop["verdict"], spec["checker_neighbor"], path)
        elif prop["verdict"] not in ("holds", "not shown", "not a checked shape"):
            raise ValueError(f"{path}: unexpected checker result {prop['verdict']!r}")
        expect(checked.returncode, 0 if prop["verdict"] == "holds" else 1, path)
        print(f"{case}/{variant}: State::{name}, fairness {lean_count}, "
              f"{prop['verdict']}, states {report['states']}, props exit {checked.returncode}")
    expect({path: sha256(work / path) for path in selected}, source_pins, "fixture source SHA-256 after checks")
    print(f"fixtures: {len(cases)} pairs and {len(selected) - 2 * len(cases)} unwrapped controls")
    # The unmodified probability graph admits no linear-time neighbor in Rust.
    probability = []
    for case, spec in cases.items():
        if spec["template"] == "probability":
            neighbor = (work / f"{case}-neighbor.spock").read_text()
            path = f"{case}-random-neighbor.spock"
            (work / path).write_text(neighbor.replace("any ack in", "random ack in"))
            probability.append(path)
    expect(len(probability), 3, "random neighbor boundary inputs")
    exported = run([ast, "--inventory", *probability], work, log / "random-neighbors")
    random_rows = unique(json_lines(exported.stdout), lambda r: r["entry"])
    expect(sorted(random_rows), sorted(probability), "random neighbor boundary coverage")
    for row in random_rows.values():
        expect(row["lowered"], {MODEL: "a random model supports only whole qualitative probability properties"},
               row["entry"])
    print(f"random-model boundary: {len(random_rows)} Rust refusals for the linear-time neighbors")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--experimental", action="store_true", required=True)
    parser.add_argument("scratch", type=Path)
    parser.add_argument("pipeline", type=Path)
    parser.add_argument("pipeline_sha")
    parser.add_argument("--controls", action="store_true")
    parser.add_argument("--mutant", choices=("translate", "omit", "empty", "fairness", "checker"))
    args = parser.parse_args()
    scratch = args.scratch.resolve(strict=True)
    if not scratch.is_relative_to("/private/tmp") or os.environ.get("GIT_NO_REPLACE_OBJECTS") != "1":
        raise ValueError("use the justfile with a private directory under /private/tmp")
    expect((scratch / "base.sha").read_text().strip(), BASE, "baseline checkout")
    expect(sys.flags.optimize, 2, "Python optimization")
    ast = scratch / "target/debug/examples/ast_dump"
    pipeline = args.pipeline.resolve(strict=True)
    expect(sha256(pipeline), args.pipeline_sha, "pipeline SHA-256")
    pins = {str(binary): sha256(binary) for binary in (ast, pipeline, Path(sys.executable))}
    log = Path(mkdtemp(prefix="observations-", dir=scratch))
    (log / "sha256.json").write_text(json.dumps(pins, indent=2) + "\n")
    print(f"logs: {log}")
    for binary, digest in pins.items():
        print(f"SHA-256 {digest} {binary}")
    cases = json.loads((HERE / "cases.json").read_text())
    if args.controls:
        for mutant, subject in (
            ("translate", ["bounded_leads_to-rejected.spock", "translated"]),
            ("omit", "missing request"),
            ("empty", "empty fixtures"),
            ("fairness", [MODEL, "Rust fairness binders"]),
            ("checker", "temporal_call-neighbor.spock"),
        ):
            command = [sys.executable, __file__, "--experimental", scratch, pipeline,
                       args.pipeline_sha, "--mutant", mutant]
            red = run(command, HERE, log / mutant, (0, 1))
            expect(red.returncode, 1, f"{mutant} red exit")
            # Child emits one structured failure. The full command, stdout and failure are retained.
            failure = json.loads(red.stderr)
            expect(failure["subject"], subject, f"{mutant} failure subject")
            print(f"{mutant}: exit {red.returncode}, {failure['error']}")
    else:
        if args.mutant is None:
            rows, expected, checking = documents(scratch, cases)
            corpus(scratch, ast, pipeline, rows, expected, log)
            print(f"checker-only (pinned ledger): {dict(checking)}")
        fixtures(ast, pipeline, cases, log, args.mutant)
    expect({path: sha256(Path(path)) for path in pins}, pins, "binaries after execution")


if __name__ == "__main__":
    try:
        main()
    except CheckError as error:
        print(json.dumps({"subject": error.subject, "error": str(error)}), file=sys.stderr)
        sys.exit(1)
