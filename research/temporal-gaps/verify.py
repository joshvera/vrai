"""Run opt-in temporal translation fixtures against the pinned F0019 pipeline."""

import argparse
import csv
import hashlib
import io
import json
import os
import re
import shutil
import subprocess
import sys
from collections import Counter
from pathlib import Path
from tempfile import mkdtemp

from replay_inventory import STREAMS, expected_rows, exporter_row, match_rows, replay_inputs
from report_schema import (
    CHECK_VERDICTS, TRANSLATED, CheckError, census_model, inventory_row, property_check,
    read_json, record, refusal, require,
)

HERE = Path(__file__).resolve().parent
BASE = "64ef4b929c4ec0eb9732b8fbe6e985bbd4c406ab"
INVENTORY_SHA256 = "5038de39a0da475d965033de74da5ca01caec639a8e0cfd0467351030ee449be"
MODEL = "witness"
GENERIC = "translator: a temporal formula of another form"
MODEL_TO_DROP = ("specs/internal_memory.spock", "two_procs")
TRANSLATION_TO_DROP = ("specs/internal_memory.spock", "live")
CENSUS_ALIAS = "liveness_property"
BLOCKER_FIXTURE = "possibly_fair-neighbor.spock"
PIN_CONTROLS = ("drop-checker-expectation", "matching-blocker")
CROSSED_CASES = ("temporal_call_writes_under_execution_fairness",
                 "temporal_call_executions_under_write_fairness")
REPORT_MUTANTS = ("drop-translation", "null-refusal", "unknown-key", "unknown-ignored", "mixed-row")
CORPUS_MUTANTS = ("drop-model", "misclassify", "drop-crossed-pairs", *REPORT_MUTANTS)
REQUIRED_PAIRS = frozenset((
    "once", "historically", "since", "prev_distinct", "possibly", "possibly_next",
    "inevitably", "potentially_always", "always_branch", "possibly_fair", "almost_surely",
    "positively_all", "positively_exists", "bounded_leads_to", "bounded_possibly",
    "bounded_branch_and", "bounded_possibly_fair", "temporal_call", "fairness_value",
    "temporal_call_writes", "temporal_call_executions", *CROSSED_CASES,
))
REQUIRED_UNWRAPPED = frozenset((
    "always_branch", "bounded_possibly", "bounded_branch_and", "bounded_possibly_fair",
))
REQUIRED_VARIANTS = (
    {(case, variant) for case in REQUIRED_PAIRS for variant in ("rejected", "neighbor")}
    | {(case, "unwrapped") for case in REQUIRED_UNWRAPPED}
)
FAMILY_TOTALS = {
    "almost_surely": 4, "always_branch": 1, "bounded_branch_and": 1, "bounded_leads_to": 2,
    "bounded_possibly": 2, "bounded_possibly_fair": 1, "fairness_value": 1, "historically": 2,
    "inevitably": 2, "once": 5, "possibly": 4, "possibly_fair": 1, "positively_all": 3,
    "positively_exists": 1, "potentially_always": 1, "prev_distinct": 3, "since": 2,
    "temporal_call": 1, "temporal_call_executions": 2, "temporal_call_writes": 2,
}


def expect(actual, expected, subject):
    # JSON equality distinguishes Booleans from integers.
    if json.dumps(actual, sort_keys=True) != json.dumps(expected, sort_keys=True):
        raise CheckError(subject, f"{subject}: expected {expected!r}, got {actual!r}")


def sha256(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def json_lines(content):
    return [read_json(line, f"JSONL row {index}") for index, line in enumerate(content.splitlines(), 1)]


def unique(rows, key):
    indexed = {key(row): row for row in rows}
    expect(len(indexed), len(rows), "unique observation identities")
    return indexed


def same_identities(observed, expected, subject):
    observed, expected = set(observed), set(expected)
    missing = sorted(expected - observed)
    extra = sorted(observed - expected)
    if missing or extra:
        raise CheckError(subject, f"{subject}: missing {missing!r}, unexpected {extra!r}",
                         missing=missing, unexpected=extra)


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


def documents(scratch, table, mutant):
    inventory = (scratch / "inventory.jsonl").read_bytes()
    expect(hashlib.sha256(inventory).hexdigest(), INVENTORY_SHA256, "pinned inventory SHA-256")
    _, *entries = json_lines(inventory.decode())
    models = {}
    rejected = set()
    checking = Counter()
    for row in entries:
        path, model = row["model"].split(maxsplit=1)
        temporal = {}
        for request, info in row["requests"].items():
            kind, name = request.split(maxsplit=1)
            if kind != "temporal":
                continue
            error = info["error"]
            temporal[name] = TRANSLATED if error is None else refusal(error, (path, model, name, "inventory"))
            if error is not None:
                rejected.add((path, model, name))
            elif info["cli"] in ("unsupported:shape", "unsupported:constraints not supported"):
                checking[info["cli"]] += 1
        expect(row["accepted"], True, (path, model))
        fair = tuple(int(n) for n in row["settings"].split()[0].removeprefix("fair=").split("/"))
        models[path, model] = (fair, temporal)
    expect(dict(checking), {"unsupported:shape": 5, "unsupported:constraints not supported": 19},
           "checker-only requests in the pinned ledger")
    rows = unique(list(csv.DictReader(io.StringIO(table), delimiter="\t")),
                  lambda r: (r["source"].removeprefix("spock/"), r["model"], r["property"]))
    if mutant == "misclassify":
        rows["examples/lease_deadline.spock", "one_change", "State::respond_in_one"]["family"] = "fairness_value"
    expect(len(rows), 41, "documented requests")
    same_identities(rows, rejected, "request identities against inventory")
    expect(len({(path, model) for path, model, _ in rows}), 33, "affected models")
    paths = {path for path, _, _ in rows}
    return rows, {key: value for key, value in models.items() if key[0] in paths}, checking


def source_files(work, cases, inputs, mutant):
    selected = {}
    for case, spec in cases.items():
        template = inputs[f"templates/{spec['template']}.spock.in"]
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


def census(ast, pipeline, paths, cwd, log, label, mutant=None):
    dump = run([ast, "--inventory", *paths], cwd, log / f"{label}-export")
    graphs = unique(json_lines(dump.stdout), lambda r: r["entry"])
    expect(sorted(graphs), sorted(paths), f"{label} exported entries")
    graph_input = log / f"{label}-export.stdout"
    if mutant == "drop-model":
        entry, model = MODEL_TO_DROP
        del graphs[entry]["lowered"][model]
        graph_input = log / "seeded-export.jsonl"
        graph_input.write_text("".join(json.dumps(row) + "\n" for row in graphs.values()))
    observation = run([pipeline, "trcensus", graph_input], cwd, log / f"{label}-census")
    rows = [read_json(line, (label, f"census line {index}"))
            for index, line in enumerate(observation.stdout.splitlines(), 1)]
    require(bool(rows), (label, "census"), "empty census report")
    summary = rows.pop()
    record(summary, (label, "summary"), models=int, accepted=int, spock_refuses=int, accepted_spock_refuses=int)
    require(summary["models"] > 0, (label, "summary"), "no observed models")
    expect(summary, {"models": summary["models"], "accepted": summary["models"],
                     "spock_refuses": 0, "accepted_spock_refuses": 0}, f"{label} census totals")
    if mutant in REPORT_MUTANTS:
        [model] = [row for row in rows if (row.get("spec"), row.get("model")) == TRANSLATION_TO_DROP]
        match mutant:
            case "drop-translation" | "null-refusal":
                model["translated"].remove(CENSUS_ALIAS)
                if mutant == "null-refusal":
                    model["unsupported"].append([CENSUS_ALIAS, None])
            case "unknown-key":
                model["unknown_key"] = "unexpected"
            case "unknown-ignored":
                model["ignored"].append("unknown_setting")
            case "mixed-row":
                model["error"] = "contradictory model refusal"
        (log / "seeded-census.jsonl").write_text("".join(json.dumps(row) + "\n" for row in [*rows, summary]))
    inventories, model_rows = [], []
    for row in rows:
        require(type(row) is dict, (label, "census row"), "expected an object")
        if "entry" in row:
            inventories.append(inventory_row(row, label))
        else:
            model_rows.append(row)
    requests = unique(inventories, lambda row: row["entry"])
    by_model = {}
    for path, inventory in requests.items():
        same_identities((row["model"] for row in inventory["requests"]), inventory["declared"],
                        (label, path, "declared models"))
        by_model.update({(path, row["model"]): row for row in inventory["requests"]})
    models = [census_model(row, by_model, label) for row in model_rows]
    counts = {identity: model for identity, model in unique(models, lambda pair: pair[0]).values()}
    expect(len(counts), summary["models"], f"{label} model coverage")
    expect(sorted(requests), sorted(graphs), f"{label} request entries")
    return graphs, requests, counts, [*rows, summary]


def check_recorded_census(label, graphs, rows, inventory):
    match_rows(f"{label}-export", [exporter_row(row) for row in graphs.values()],
               inventory[f"{label}-export"])
    match_rows(f"{label}-census", rows, inventory[f"{label}-census"])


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


def segments(path):
    return tuple(part["text"] for part in path["segments"])


def call_name(expr, arity):
    call = expr["kind"].get("Call")
    if call and len(call["args"]) == arity:
        path = call["callee"]["kind"].get("Path")
        if path:
            return segments(path)
    return ()


def return_type(function):
    path, arguments = function["ret"]["kind"]["Path"]
    expect(arguments, [], "property return type arguments")
    return segments(path)


def source_family(definitions, name):
    function = definitions[name]
    tail = function["body"]["tail"]
    kind = tail["kind"]
    if return_type(function) == ("Fairness",) and "Seq" in kind:
        return "fairness_value"
    if "Within" in kind:
        bounded = kind["Within"]["body"]["tail"]
        for operator, arity in (("leads_to", 2), ("possibly", 1), ("possibly_fair", 1)):
            if call_name(bounded, arity) == (operator,):
                return f"bounded_{operator}"
        binary = bounded["kind"].get("Binary")
        if binary and binary["op"] == "And" and all(
            call_name(binary[side], 1) == ("possibly",) for side in ("lhs", "rhs")
        ):
            return "bounded_branch_and"
    binary = kind.get("Binary")
    if binary and binary["op"] == "Implies":
        callee = call_name(binary["lhs"], 0)
        families = {
            ("State", "only_gossips_eventually"): "temporal_call",
            ("State", "only_writes_eventually"): "temporal_call_writes",
            ("State", "only_executions_eventually"): "temporal_call_executions",
        }
        if callee in families and return_type(definitions["::".join(callee)]) == ("Temporal",):
            return families[callee]
    return None


def model_fairness(items, model, source):
    [entries] = [item["Model"]["entries"] for item in items
                 if item.get("Model", {}).get("name", {}).get("text") == model]
    spec = [segments(entry["Spec"]["spec"]) for entry in entries if "Spec" in entry]
    if spec:
        [(spec_name,)] = spec
        [entries] = [item["Spec"]["entries"] for item in items
                     if item.get("Spec", {}).get("name", {}).get("text") == spec_name]
    [span] = [entry["Set"]["value"]["span"] for entry in entries
              if entry.get("Set", {}).get("key", {}).get("text") == "fairness"]
    return source[span["lo"]:span["hi"]].decode()


def check_model_identities(label, graphs, requests, observed, expected):
    same_identities(observed, expected, f"{label} model identities")
    for selection, group in (
        ("Rust declarations", {p: g["models"] for p, g in graphs.items()}),
        ("Rust lowering", {p: g["lowered"] for p, g in graphs.items()}),
        ("Rust inventory", {p: unique(g["inventory"], lambda row: row["model"])
                            for p, g in graphs.items()}),
        ("Lean declarations", {p: r["declared"] for p, r in requests.items()}),
        ("Lean requests", {p: unique(r["requests"], lambda row: row["model"])
                           for p, r in requests.items()}),
    ):
        for path, models in group.items():
            expect(len(set(models)), len(models), (label, path, selection, "unique models"))
        same_identities(((p, model) for p, models in group.items() for model in models),
                        expected, f"{label} {selection} model identities")


def check_corpus_models(graphs, requests, observed, expected):
    check_model_identities("corpus", graphs, requests, observed, expected)
    for (path, model), ((declared, lean_count, rust_count), temporal) in expected.items():
        graph, obs = graphs[path], observed[path, model]
        rust = unique(graph["inventory"], lambda row: row["model"])[model]
        request = unique(requests[path]["requests"], lambda row: row["model"])[model]
        claims = [p for p in request["claims"] if p["kind"] == "temporal"]
        subject = (path, model)
        expect(graph["lowered"][model], None, (*subject, "Rust accepts"))
        expect(request["fairness"], bool(declared), (*subject, "fairness declared"))
        expect(rust["fairness"], rust_count, (*subject, "Rust fairness binders"))
        expect(obs.fairness, lean_count, (*subject, "Lean expanded fairness"))
        expect("fairness" in obs.ignored, False, (*subject, "ignored fairness"))
        expect(sorted(rust["temporal"]), sorted(temporal), (*subject, "Rust temporal requests"))
        expect(sorted(p["name"] for p in claims), sorted(temporal), (*subject, "Lean temporal requests"))
        same_identities(obs.dispositions, temporal, (*subject, "translation dispositions"))
        expect(obs.dispositions, temporal, (*subject, "translation dispositions"))


def corpus(scratch, ast, pipeline, cases, source_manifest, table, inventory, log, mutant):
    rows, expected, checking = documents(scratch, table, mutant)
    cwd = scratch / "base" / "spock"
    paths = sorted({path for path, _, _ in rows})
    pins = {}
    for line in source_manifest.splitlines():
        digest, path = line.split(maxsplit=1)
        pins[path] = digest
    sources = {path: (cwd / path).read_bytes() for path in paths}
    expect({path: hashlib.sha256(source).hexdigest() for path, source in sources.items()},
           pins, "corpus source SHA-256 before export")
    graphs, requests, observed, census_rows = census(ast, pipeline, paths, cwd, log, "corpus", mutant)
    for path, graph in graphs.items():
        expect([file["path"] for file in graph["files"]], [path], (path, "graph source closure"))
    expect({path: sha256(cwd / path) for path in paths}, pins, "corpus source SHA-256 after census")
    check_corpus_models(graphs, requests, observed, expected)
    families = Counter()
    call_requests = {}
    for key, row in rows.items():
        path, model, name = key
        (declared, lean_count, rust_count), temporal = expected[path, model]
        claim = effective_claim(graphs[path], requests[path], model, name, (bool(declared), rust_count))
        family = row["family"]
        _, error = temporal[name]
        expect(cases[family]["diagnostic"], error, key)
        expect(claim["file"], path, (key, "claim source"))
        source = sources[path]
        items = graphs[path]["files"][0]["ast"]["items"]
        if error == GENERIC:
            definitions = {f"{item['Impl']['ty']['text']}::{f['name']['text']}": f
                           for item in items if "Impl" in item for f in item["Impl"]["items"]}
            expect(family, source_family(definitions, name), (*key, "source family"))
        families[family] += 1
        if family in ("temporal_call", "temporal_call_writes", "temporal_call_executions"):
            call_requests[path, model] = (name, [lean_count, rust_count], model_fairness(items, model, source))
        text = source.decode()
        expect(line_of(source, claim["offset"]), int(row["request_line"]), (key, "request line"))
        for field, header in (
            ("model_line", rf"^model {re.escape(model)}\b"),
            ("definition_line", rf"^    fn {name.split('::')[1]}\(\) -> (?:Temporal|Fairness)\b"),
        ):
            starts = [text.count("\n", 0, m.start()) + 1 for m in re.finditer(header, text, re.M)]
            expect(starts, [int(row[field])], (key, field))
    expect(dict(families), FAMILY_TOTALS, "corpus family totals")
    call_cases = unique([case for case in cases.values() if "corpus_model" in case],
                        lambda case: tuple(case["corpus_model"].split(maxsplit=1)))
    same_identities(call_cases, call_requests, "Temporal call fixture model identities")
    for key, (name, fairness, declaration) in call_requests.items():
        case = call_cases[key]
        expect(f"State::{case['property']}", name, (key, "fixture property"))
        expect(case["fairness"], fairness, (key, "fixture fairness counts"))
        expect(f"[{case['fairness_declaration']}]", declaration, (key, "fixture fairness declaration"))
    check_recorded_census("corpus", graphs, census_rows, inventory)
    translated = sum(result == TRANSLATED for _, temporal in expected.values() for result in temporal.values())
    print(f"corpus: {len(paths)} source files, {len(observed)} lowered and translated models, "
          f"{translated} translated requests, {len(rows)} rejected requests across 33 models")
    print(f"corpus family totals: {json.dumps(families, sort_keys=True)}")
    print(f"Temporal call fixture matrix: {len(call_cases)} requests with their source fairness")
    print(f"checker-only (pinned ledger): {dict(checking)}")


def seed_matching_blocker(report, inventory):
    # The controls run in an isolated lane copy. Edit its file without changing
    # the snapshot already loaded by this replay.
    registered = json.loads(json.dumps(inventory["fixtures-props"]))
    [row] = [row for row in registered if row["file"] == BLOCKER_FIXTURE]
    old, new = "machine closure not shown", "fairness not modelled"
    expect(report.get("why"), old, "real blocker before seed")
    expect(row["report"].get("why"), old, "registered blocker before seed")
    row["report"]["why"] = report["why"] = new
    (HERE / "expected/fixtures-props.jsonl").write_text(
        "".join(json.dumps(row, sort_keys=True, separators=(",", ":")) + "\n" for row in registered))


def fixtures(ast, pipeline, cases, inputs, inventory, log, mutant):
    configured = {(case, variant) for case, spec in cases.items()
                  for variant in ("rejected", "neighbor", "unwrapped") if variant in spec}
    same_identities(configured, REQUIRED_VARIANTS, "required fixture variants")
    same_identities(cases, REQUIRED_PAIRS, "required fixture cases")
    work = log / "fixtures"
    work.mkdir()
    selected = source_files(work, cases, inputs, mutant)
    if not selected:
        raise CheckError("empty fixtures", "fixtures: zero cases")
    same_identities(selected.values(), REQUIRED_VARIANTS, "rendered fixture variants")
    source_pins = {path: sha256(work / path) for path in selected}
    (log / "fixture-sources.sha256.json").write_text(json.dumps(source_pins, indent=2) + "\n")
    graphs, requests, counts, census_rows = census(ast, pipeline, sorted(selected), work, log, "fixtures")
    check_model_identities("fixtures", graphs, requests, counts, {(path, MODEL) for path in selected})
    props = []
    for path, (case, variant) in selected.items():
        spec = cases[case]
        name = spec["property"]
        lean_count, rust_count = spec["fairness"]
        request = requests[path]
        obs = counts[path, MODEL]
        claim = effective_claim(graphs[path], request, MODEL, f"State::{name}", (rust_count > 0, rust_count))
        expect(claim["alias"], name, path)
        expect("inline" in claim, False, (path, name, "named claim"))
        expect(len(request["requests"][0]["claims"]), 1, path)
        expect(graphs[path]["inventory"][0]["temporal"], [f"State::{name}"], (path, "Rust identity"))
        expect(obs.fairness, lean_count, path)
        expect("fairness" in obs.ignored, False, path)
        if "corpus_model" in spec:
            items = graphs[path]["files"][0]["ast"]["items"]
            expect(model_fairness(items, MODEL, (work / path).read_bytes()),
                   f"[{spec['fairness_declaration']}]", (path, "fixture fairness declaration"))

        error = {"neighbor": None, "rejected": spec["diagnostic"],
                 "unwrapped": spec.get("unwrapped_diagnostic")}[variant]
        qualified = f"State::{name}"
        disposition = TRANSLATED if error is None else refusal(error, (path, qualified, "fixture diagnostic"))
        expect(obs.dispositions, {qualified: disposition}, (path, "translation dispositions"))
        graph = log / f"{path}.json"
        graph.write_text(json.dumps(graphs[path]))
        checked = run([pipeline, "props", graph, MODEL], work, log / f"props-{path}", (0, 1))
        report_row = read_json(checked.stdout, (path, "checker report"))
        if mutant == "matching-blocker" and path == BLOCKER_FIXTURE:
            seed_matching_blocker(report_row, inventory)
        report = property_check(report_row, path)
        expect(report.model, MODEL, path)
        expect(report.property, name, path)
        expect(report.ok, checked.returncode == 0, (path, "checker exit"))
        if error is not None:
            expect(report.verdict, f"not modelled: {error}", path)
        else:
            require(report.verdict in CHECK_VERDICTS, path,
                    f"checker did not model translated property: {report.verdict!r}")
            if "checker_neighbor" in spec:
                expect(report.verdict, spec["checker_neighbor"], path)
        expect(checked.returncode, 0 if report.verdict == "holds" else 1, path)
        props.append({"file": path, "exit": checked.returncode, "report": report_row})
        print(f"{case}/{variant}: State::{name}, fairness {lean_count}, "
              f"{report.verdict}, states {report.states}, props exit {checked.returncode}, "
              f"translation {disposition[0]}" + (f", blocker {report.blocker}" if report.blocker else ""))
    check_recorded_census("fixtures", graphs, census_rows, inventory)
    match_rows("fixtures-props", props, inventory["fixtures-props"])
    expect({path: sha256(work / path) for path in selected}, source_pins, "fixture source SHA-256 after checks")
    print(f"fixtures: {len(REQUIRED_PAIRS)} pairs and {len(REQUIRED_UNWRAPPED)} unwrapped controls")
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
    match_rows("random-neighbors", [exporter_row(row) for row in random_rows.values()],
               inventory["random-neighbors"])
    print(f"random-model boundary: {len(random_rows)} Rust refusals for the linear-time neighbors")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--experimental", action="store_true", required=True)
    parser.add_argument("scratch", type=Path)
    parser.add_argument("pipeline", type=Path)
    parser.add_argument("pipeline_sha")
    parser.add_argument("--controls", action="store_true")
    parser.add_argument("--mutant", choices=("translate", "omit", "empty", "fairness", "checker",
                                             "drop-case", "drop-unwrapped", "matching-blocker",
                                             *CORPUS_MUTANTS))
    args = parser.parse_args()
    scratch = args.scratch.resolve(strict=True)
    if not scratch.is_relative_to("/private/tmp") or os.environ.get("GIT_NO_REPLACE_OBJECTS") != "1":
        raise ValueError("use the justfile with a private directory under /private/tmp")
    if args.mutant == "matching-blocker":
        require(HERE.is_relative_to(scratch), "matching-blocker", "seed requires a private lane copy")
    expect((scratch / "base.sha").read_text().strip(), BASE, "baseline checkout")
    expect(sys.flags.optimize, 2, "Python optimization")
    inputs = replay_inputs()
    inventory = {stream: expected_rows(stream) for stream in STREAMS}
    ast = scratch / "target/debug/examples/ast_dump"
    pipeline = args.pipeline.resolve(strict=True)
    expect(sha256(pipeline), args.pipeline_sha, "pipeline SHA-256")
    pins = {str(binary): sha256(binary) for binary in (ast, pipeline, Path(sys.executable))}
    log = Path(mkdtemp(prefix="observations-", dir=scratch))
    (log / "sha256.json").write_text(json.dumps(pins, indent=2) + "\n")
    print(f"logs: {log}")
    for binary, digest in pins.items():
        print(f"SHA-256 {digest} {binary}")
    cases = read_json(inputs["cases.json"], "fixture configuration")
    require(type(cases) is dict and all(type(case) is dict for case in cases.values()),
            "fixture configuration", "expected an object of named cases")
    if args.controls:
        for mutant, subject, missing in (
            ("translate", ["bounded_leads_to-rejected.spock", "translation dispositions"], None),
            ("omit", "missing request", None),
            ("empty", "empty fixtures", None),
            ("fairness", [MODEL, "Rust fairness binders"], None),
            ("checker", "temporal_call-neighbor.spock", None),
            ("drop-model", "corpus model identities", [MODEL_TO_DROP]),
            ("drop-translation", [*TRANSLATION_TO_DROP, "translation dispositions"], [f"State::{CENSUS_ALIAS}"]),
            ("null-refusal", [*TRANSLATION_TO_DROP, f"State::{CENSUS_ALIAS}", "refusal diagnostic"], None),
            ("unknown-key", ["corpus", *TRANSLATION_TO_DROP, "model row"], None),
            ("unknown-ignored", ["corpus", *TRANSLATION_TO_DROP, "ignored settings"], None),
            ("mixed-row", ["corpus", *TRANSLATION_TO_DROP, "model row"], None),
            ("drop-case", "required fixture variants", [("possibly_next", variant)
                                                       for variant in ("neighbor", "rejected")]),
            ("drop-unwrapped", "required fixture variants", [("always_branch", "unwrapped")]),
            ("misclassify", ["examples/lease_deadline.spock", "one_change",
                             "State::respond_in_one", "source family"], None),
            ("drop-crossed-pairs", "Temporal call fixture model identities",
             [("specs/replicated_log.spock", model) for model in ("effectively_false_a", "effectively_false_b")]),
            ("drop-checker-expectation", ["replay input SHA-256", "cases.json"], None),
            ("matching-blocker", ["fixtures-props", BLOCKER_FIXTURE, "expected inventory"], None),
        ):
            driver = HERE / "verify.py"
            flags = ["--mutant", mutant]
            if mutant in PIN_CONTROLS:
                copy = log / f"lane-{mutant}"
                shutil.copytree(HERE, copy)
                driver = copy / driver.name
                if mutant == "drop-checker-expectation":
                    del cases["fairness_value"]["checker_neighbor"]
                    (copy / "cases.json").write_text(json.dumps(cases, indent=2) + "\n")
                    flags = []
            command = [sys.executable, driver, "--experimental", scratch, pipeline, args.pipeline_sha, *flags]
            red = run(command, HERE, log / mutant, (0, 1))
            expect(red.returncode, 1, f"{mutant} red exit")
            # Child emits one structured failure. The full command, stdout and failure are retained.
            failure = json.loads(red.stderr)
            expect(failure["subject"], subject, f"{mutant} failure subject")
            if missing is not None:
                expect(failure["missing"], missing, f"{mutant} missing identities")
                expect(failure["unexpected"], [], f"{mutant} unexpected identities")
            if mutant in ("unknown-key", "mixed-row"):
                field = "unknown_key" if mutant == "unknown-key" else "error"
                expect(failure["unexpected"], [field], f"{mutant} unexpected key")
            elif mutant == "unknown-ignored":
                expect(failure["unknown"], "unknown_setting", f"{mutant} unexpected value")
            elif mutant == "matching-blocker":
                expect(failure["field"], ["report", "why"], f"{mutant} blocker field")
            print(f"{mutant}: exit {red.returncode}, {failure['error']}")
    else:
        if args.mutant == "drop-crossed-pairs":
            for case in CROSSED_CASES:
                del cases[case]
        elif args.mutant == "drop-case":
            del cases["possibly_next"]
        elif args.mutant == "drop-unwrapped":
            del cases["always_branch"]["unwrapped"]
        if args.mutant is None or args.mutant in CORPUS_MUTANTS:
            corpus(scratch, ast, pipeline, cases, inputs["sources.sha256"], inputs["requests.tsv"],
                   inventory, log, args.mutant)
        fixtures(ast, pipeline, cases, inputs, inventory, log, args.mutant)
    expect({path: sha256(Path(path)) for path in pins}, pins, "binaries after execution")


if __name__ == "__main__":
    try:
        main()
    except CheckError as error:
        print(json.dumps({"subject": error.subject, "error": str(error), **error.details}), file=sys.stderr)
        sys.exit(1)
