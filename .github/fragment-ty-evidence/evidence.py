"""Disposable two-revision comparison. Run only against the verified source checkout."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import json
import os
import re
import subprocess
import sys

ROOT = Path.cwd()
PROBE = Path(__file__).resolve().parent
PIPE = ROOT / "formal/Pipeline"
SPOCK = ROOT / "spock"
sys.path.insert(0, str(ROOT / "ci"))
from props import decode, exact, indexed, reconcile, require, unique
import refusals


def run(path, *command, cwd=ROOT, expected=0, merge=False):
    args = list(map(str, command))
    print(cwd, args, flush=True)
    with path.open("xb") as stdout, Path(str(path) + ".stderr").open("xb") as stderr:
        proc = subprocess.run(args, cwd=cwd, stdout=stdout,
                              stderr=subprocess.STDOUT if merge else stderr)
    with (OUT / "commands.jsonl").open("a") as log:
        print(json.dumps([str(cwd), args, proc.returncode, str(path.relative_to(OUT))]), file=log)
    require(proc.returncode == expected, f"{args[:2]} exited {proc.returncode}, see {path}")


def sources():
    def files(root, pattern, count):
        paths = sorted(str(p.relative_to(root)) for p in root.glob(pattern))
        require(len(paths) == count and all((root / p).is_file() for p in paths), pattern)
        return paths

    corpus = sorted(files(SPOCK, "specs/**/*.spock", 134) + files(SPOCK, "examples/**/*.spock", 19))
    cases = files(ROOT, "tools/surface/cases/*.spock", 257)
    negative = ["ci/nat/boundaries.spock", "ci/nat/nested.spock", "ci/sum/open.spock"]
    extra = [f"ci/{stem}.spock" for stem in (
        "fair/gate", "fair/gate_spec", "vacuous/phantom", "vacuous/tick_spec",
        "overflow/overflow", "live/token_ring_bump", "effects/ring_mutants",
        "effects/ring_spec", "effects/ring_strict", "errs/abs_specs", "errs/counter",
        "range/range_len")]
    other = sorted(set(files(ROOT, "ci/**/*.spock", 31)) - set(extra + negative))
    shards = {
        "corpus": (SPOCK, corpus),
        "bench": (SPOCK, files(SPOCK, "bench/effects/**/*.spock", 14)),
        "cases": (ROOT, cases),
        "negative": (ROOT, negative),
        "extra": (SPOCK, ["../" + p for p in extra]),
        "other": (ROOT, other),
        "discipline": (ROOT, files(ROOT, "spock/crates/spock_types/tests/*_cases/*.spock", 136)),
        "fragment": (PIPE, files(PIPE, "scripts/fragment-*.spock", 27)),
        "leaf": (PROBE, files(PROBE, "leaf-fixtures/*.spock", 8)),
    }
    paths = [(cwd / name).resolve(strict=True) for cwd, names in shards.values() for name in names]
    require(len(paths) == len(set(paths)) == 626, "missing or duplicate source")
    exact("pinned input paths", EXPECTED, [p for _, names in shards.values() for p in names])
    return shards


def graphs(path):
    with path.open() as data:
        for line in data:
            yield decode(line)


# Frozen at the common sources, independent of both live exporter runs.
# Values are ordered model names (including generated laws) or the exact
# expected diagnostic. case0025 intentionally refers to a missing module.
EXPECTED = unique(graphs(PROBE / "expected.jsonl"), "pinned source inventory")


def check_entry(name, row):
    expected = EXPECTED[name]
    if isinstance(expected, str):
        require(row == {"entry": row["entry"], "error": expected}, f"{name}: changed diagnostic")
    else:
        require("error" not in row and row.get("models") == expected,
                f"{name}: expected {expected}, got {row.get('error', row.get('models'))}")


def ledger(raw, typed, detailed):
    entry = raw["entry"]
    check_entry(entry, raw)
    if "error" in raw:
        require(typed == detailed == raw and raw["error"], f"{entry}: inconsistent parser error")
        return {"entry": entry, "error": raw["error"]}
    types = typed.pop("types")
    inventory = indexed(detailed.pop("inventory"), "model", entry)
    require(raw == typed == detailed and raw["files"][0]["path"] == entry, f"{entry}: graph mismatch")
    names = raw["models"]
    lowered = raw["lowered"]
    require(len(names) == len(set(names)), f"{entry}: duplicate model")
    exact(entry, names, lowered)
    ok = [name for name in names if lowered[name] is None]
    exact(f"{entry}: types", ok, types)
    exact(f"{entry}: inventory", ok, inventory)
    for name in set(names) - set(ok):
        require(isinstance(lowered[name], str) and lowered[name], f"{entry}: missing Rust refusal")
    return {"entry": entry, "models": names, "lowered": lowered}


def read_shard(key, entries):
    require(entries == sources()[key][1], f"{key}: incomplete or reordered paths")
    variants = [graphs(INPUT / f"{key}.{v}") for v in ("raw", "types", "inventory")]
    rows = []
    for name, raw, typed, detailed in zip(entries, *variants, strict=True):
        require(raw["entry"] == name, f"{key}: missing or out of order {name}")
        row = ledger(raw, typed, detailed)
        if key in ("corpus", "fragment", "leaf"):
            require("error" not in row, row)
        rows.append(row)
    models = sum(len(r.get("models", [])) for r in rows)
    errors = sum("error" in r for r in rows)
    refused = sum(v is not None for r in rows for v in r.get("lowered", {}).values())
    require(models > 0, f"{key}: empty")
    print(key, len(rows), "entries", errors, "parser errors", models, "models", refused, "Rust refusals")
    return rows


def export(exporter):
    INPUT.mkdir()
    shards = sources()
    for key, (cwd, entries) in shards.items():
        (INPUT / f"{key}.entries").write_text("".join(f"{p}\n" for p in entries))
        for variant, flags in [("raw", []), ("types", ["--types"]), ("inventory", ["--inventory"])]:
            dest = INPUT / f"{key}.{variant}"
            run(dest, exporter, *flags, *entries, cwd=cwd)
            require(not Path(str(dest) + ".stderr").stat().st_size, dest)
        rows = read_shard(key, entries)
        (INPUT / f"{key}.ledger").write_text(json.dumps(rows, indent=2))
    # Recreate the exact sorted Surface batches and the Pipeline cases batch.
    for variant in ("raw", "types"):
        records = unique(((decode(line)["entry"], line) for k in ("bench", "corpus")
                          for line in (INPUT / f"{k}.{variant}").read_bytes().splitlines(True)), variant)
        surface = sorted(records)
        (INPUT / f"surface.{variant}").write_bytes(b"".join(records[k] for k in surface))
    (INPUT / "trir.raw").write_bytes((INPUT / "cases.raw").read_bytes() + (INPUT / "negative.raw").read_bytes())
    rewrite = shards["cases"][1] + ["spock/" + p for p in surface]
    run(INPUT / "rewritten", exporter, "--rewritten", *rewrite)
    for name, row in zip(rewrite, graphs(INPUT / "rewritten"), strict=True):
        require(row["entry"] == name and ("error" in row or "rewritten" in row), name)
        check_entry(name.removeprefix("spock/"), row)


def pairs(path):
    # A tuple's repr can continue for hundreds of lines. Only headers identify pairs.
    headers = re.findall(r"^(\d+),(\d+) eq=(true|false) compatible=(true|false) "
                         r"needsCoerce=(true|false) coerceTy=.+$", path.read_text(), re.M)
    require(len(headers) == 2500, f"{len(headers)} pair headers")
    for k, (i, j, eq, compatible, coerce) in enumerate(headers):
        require((i, j) == (str(k // 50), str(k % 50)), f"missing or duplicate pair at {k}")
        require(eq == str(i == j).lower(), (i, j, eq))
        if i == j:
            require((compatible, coerce) == ("true", "false"), (i, j, compatible, coerce))
    counts = Counter(h[2] for h in headers)
    require(counts == {"true": 50, "false": 2450}, counts)
    return counts


TABLES = ("typed tyAt resAt patTy wantAt monoTy monoRes monoPat monoWant monoClash "
          "monoOrigin aliasTys constTys ctors atoms types refinements order").split()


# Entries in the actual Lean table representation, including source spans.
# The garage exercises a generic Map instance, beyond the leaf's synthetic bodies.
WITNESSES = {
    ("laws.spock", "demo"): {
        "tyAt": "((0, 123, 138), Surface.Check.Ty.def_ 1)",
        "resAt": "((0, 133, 136), Surface.Check.Res.ctor (Surface.Check.Ty.def_ 0) 0)",
        "monoTy": '(("Laws::safe", 0, 89, 93), Surface.Check.Ty.bool)',
        "monoRes": '(("Laws::start", 0, 192, 196), Surface.Check.Res.local_ "prev")',
    },
    ("case0242_p_garage.spock", "mc"): {
        "patTy": "((0, 2783, 2784), Surface.Check.Ty.def_ 1)",
        "monoTy": '(("Map<Alias, Lww<Bool>>::merge", 0, 1567, 1750), Surface.Check.Ty.def_ 7)',
        "monoRes": '(("Map<Alias, Lww<Bool>>::merge", 0, 1588, 1589), Surface.Check.Res.local_ "k")',
        "monoPat": '(("Map<Alias, Lww<Bool>>::merge", 0, 1755, 1756), Surface.Check.Ty.def_ 1)',
    },
}


def observe(rows, path):
    stream = graphs(path)

    def take(expected):
        label, value = next(stream)
        require(label == expected and isinstance(value, str) and value, (expected, label))
        return value

    counts = Counter()
    for row in rows:
        entry = row["entry"]
        if "error" in row:
            require(decode(decode(take("parser-error"))) == row, entry)
            counts["parser_errors"] += 1
            continue
        require(take("entry").startswith(f'("{entry}",'), entry)
        for name in row["models"]:
            witness = WITNESSES.get((Path(entry).name, name))
            for mode in ("false", "true"):
                identity = re.sub(r"\s+", " ", take("model"))
                require(identity == f'("{entry}", "{name}", {mode})', identity)
                verdict, data = next(stream)
                require(verdict in ("ok", "error") and data, identity)
                counts[verdict] += 1
                if verdict == "ok":
                    tables = {field: take(field) for field in TABLES}
                if witness:
                    require(verdict == "ok", f"recording witness rejected: {identity}")
                    recording = mode == "true"
                    require(tables["typed"].startswith("#[(") if recording else tables["typed"] == "#[]",
                            f"{identity}: typed")
                    for field, item in witness.items():
                        values = decode(tables[field])
                        require(isinstance(values, list) and (item in values if recording else not values),
                                f"{identity}: {field}")
                    if recording:
                        counts["recording_witnesses"] += 1
            counts["models"] += 1
    require(counts["models"] and take("models") == str(counts["models"]), counts)
    require(next(stream, None) is None, "extra observations")
    return counts


def identities(rows):
    return unique((((r["entry"], m), why) for r in rows for m, why in r.get("lowered", {}).items()),
                  "exported identities")


def census(rows, path, detailed=False, limit=0):
    # trcensus emits individual verdicts only for models lowered by Rust.
    # Recover the exact complement and join the wider exceptions by identity.
    all_models = identities(rows)
    rust = {k: why for k, why in all_models.items() if why is not None}
    text = path.read_text()
    lines = text.splitlines()
    records = [decode(line) for line in lines if line.startswith("{")]
    verdicts = unique((((r["spec"], r["model"]), r) for r in records if "spec" in r), path)
    exact(path, all_models.keys() - rust.keys(), verdicts)
    wider = re.findall(r"^accepted, and spock refuses it: (\S+) (\S+): ", text, re.M)
    require(len(wider) == len(set(wider)) <= limit and set(wider) <= rust.keys(), wider)
    for (entry, model) in wider:
        require(f"accepted, and spock refuses it: {entry} {model}: {rust[entry, model]}\n"
                in text, (entry, model))
    accepted = sum(v["ok"] is True for v in verdicts.values())
    summary = {"models": len(verdicts), "accepted": accepted, "spock_refuses": len(rust),
               "accepted_spock_refuses": len(wider)}
    require(accepted and [r for r in records if "models" in r] == [summary], summary)
    entries = indexed((r for r in records if "entry" in r), "entry", path)
    errors = {r["entry"]: r for r in rows if "error" in r}
    if detailed:
        exact(path, [r["entry"] for r in rows], entries)
    else:
        require(entries == errors, f"{path}: parser errors differ")
    require(len(records) == len(verdicts) + len(entries) + 1, path)
    for key, result in verdicts.items():
        if result["ok"] is True:
            require("ignored" in result, key)
            if detailed:
                require({"translated", "unsupported", "fairness"} <= result.keys(), key)
        else:
            require(result["ok"] is False and result["error"], key)
    refusal_rows = [[p, m, rust[p, m], (p, m) in wider] for p, m in sorted(all_models.keys() - verdicts.keys())]
    path.with_suffix(".rust-refused.json").write_text(json.dumps(refusal_rows, indent=2))
    return summary, verdicts, entries


def properties(entries, verdicts):
    # Reuse the pinned property differential for generated laws, request names,
    # bindings, translated and unsupported properties and fairness accounting.
    for g in graphs(INPUT / "corpus.inventory"):
        path = g["entry"]
        src = entries[path]
        declared = unique(((x["Model"]["name"]["text"], x["Model"]["span"])
                           for x in g["files"][0]["ast"]["items"] if "Model" in x), path)
        require(list(declared) == src["declared"], path)
        requests = indexed(src["requests"], "model", path)
        ir = indexed(g["inventory"], "model", path)
        laws = indexed(src["laws"], "alias", path)
        exact(path, g["models"], requests)
        exact(path, g["models"], ir)
        require(declared.keys() <= requests.keys(), path)
        for name, request in requests.items():
            if laws and name in declared:
                included = [alias for alias, law in laws.items() if name in law["included"]]
                generated = name + "_laws"
                exact(path, included, ir.get(generated, {}).get("invariant", []))
                require(bool(included) == (generated in ir), path)
            reconcile(path, INPUT / "corpus.inventory", (SPOCK / path).read_bytes(), request,
                      verdicts[path, name], ir[name], declared, laws)


def translation(ledgers):
    pipeline = PIPE / ".lake/build/bin/pipeline"
    raw = RESULTS / "production.txt"
    detailed = RESULTS / "properties.txt"
    cases = RESULTS / "cases-census.txt"
    run(raw, pipeline, "trcensus", INPUT / "corpus.raw")
    summary, plain, _ = census(ledgers["corpus"], raw)
    run(detailed, pipeline, "trcensus", INPUT / "corpus.inventory")
    counts, verdicts, entries = census(ledgers["corpus"], detailed, detailed=True)
    require(summary == counts, "census counts differ")
    for key, result in verdicts.items():
        require({k: v for k, v in result.items() if k not in ("translated", "unsupported", "fairness")}
                == plain[key], key)
    properties(entries, verdicts)
    run(cases, pipeline, "trcensus", INPUT / "trir.raw", "29")
    negatives, results, _ = census(ledgers["cases"] + ledgers["negative"], cases, limit=29)
    require(negatives["spock_refuses"] > 0, "missing Rust-refused cases")
    by_name = unique(((p.replace("/", "_").removesuffix(".spock") + "__" + m, v)
                      for (p, m), v in results.items()), cases)
    require(refusals.check("ci/tr_refused_cases.txt",
                           {k: v["error"] for k, v in by_name.items() if not v["ok"]},
                           {k for k, v in by_name.items() if v["ok"]}), cases)
    return {"production": summary, "cases": negatives}


def kernel(side, blocker, transcript, script):
    # Fixed Lean 4.36.0 transcripts. Normalize only the absolute probe filename.
    red = side == "parent"
    text = blocker.read_text().replace(str(PROBE / "blocker.lean") + ":", "blocker.lean:")
    errors = re.findall(r"^blocker.lean:(\d+):\d+: error: Tactic `decide` failed to reduce$", text, re.M)
    require(errors == (["8", "9", "10", "11"] if red else []), errors)
    expected = ("12d1fe5f3ce3f1d7245ca7b3022188165d8d746e04be8c17bafae16b5a7effee" if red else
                "7695ff09e18aa7632f1e88f75e7156b03283ce09c85c4f4c7d191eb1dd1e1dd0")
    require(sha256(text.encode()).hexdigest() == expected, "unexpected kernel diagnostics or axioms")
    require(script.count("decide +kernel") == (0 if red else 18), "kernel example count")
    log = transcript.read_bytes()
    start = log.index(b"Pipeline.Surface.Tr.Fragment.wellFormed_file: [")
    require(not re.search(rb"error:|sorryAx|declaration uses .sorry.", log[:start]), "fragment build")
    # Exact ordered names, axiom lists, messages, requests, constructor indices and sizes.
    harness = log[start:]
    expected = ("291423196400a8a5dfcabbeff1406790f7ab405f5261d5b5e3ebd69b80d3fdb2" if red else
                "164d56162e1e2a29400369dc710020119110b5925a55d8a28bce0be3b42645cc")
    require(sha256(harness).hexdigest() == expected, "fragment transcript changed")
    lines = harness.decode().splitlines(keepends=True)
    audits = 60 if red else 71
    require(len(lines) == audits + 98 and len(set(lines[:audits])) == audits, "audit coverage")
    for pattern, n in [(r" valid \{ nodes", 16), ("settings retained", 16), ("^rejected ", 45),
                       ("^effect .* refused:", 10), ("^effect threaded .* ok", 2),
                       ("Front.run refused:", 5), ("^same-type.*init B, next B", 3), ("^ordered-types E,", 1)]:
        require(sum(bool(re.search(pattern, line)) for line in lines) == n, pattern)
    print(side, len(errors), "kernel failures", audits, "audits", len(lines), "harness lines")
    return "".join(lines[:60] + lines[audits:])


def native(exporter):
    RESULTS.mkdir()
    side = os.environ["SIDE"]
    probes = Path(os.environ["RUNNER_TEMP"]) / "native/.lake/build/bin"
    surface = ROOT / "formal/Surface/.lake/build/bin/surface"
    run(RESULTS / "pairs", probes / "pair")
    coverage = {"pairs": pairs(RESULTS / "pairs")}
    ledgers = {}
    for key, (_, entries) in sources().items():
        rows = read_shard(key, entries)
        ledgers[key] = rows
        raw = INPUT / f"{key}.raw"
        records = RESULTS / f"{key}.records"
        run(records, probes / "observe", raw)
        coverage[key] = observe(rows, records)
        why = RESULTS / f"{key}.why"
        run(why, surface, "why", raw)
        keys = re.findall(r"^(\S+) (\S+): ", why.read_text(), re.M)
        require(Counter(keys) == Counter(identities(rows).keys()), f"{key}: why coverage")
        run(RESULTS / f"{key}.mono", surface, "mono", raw)
    require(sum(coverage[k]["recording_witnesses"] for k in ledgers) == len(WITNESSES),
            "missing recording witnesses")
    for key in ["surface", "cases", "negative", "extra", "other", "discipline", "fragment", "leaf"]:
        minimum = {"surface": "280", "cases": "230"}.get(key, "1")
        raw = INPUT / f"{key}.raw"
        run(RESULTS / f"{key}.roundtrip", surface, "roundtrip", raw)
        run(RESULTS / f"{key}.d0", surface, "d0", raw, minimum)
        run(RESULTS / f"{key}.d05", surface, "d05", INPUT / f"{key}.types",
            "70000" if key == "surface" else "0")
    coverage["census"] = translation(ledgers)
    run(RESULTS / "rewrites", surface, "rewrite", INPUT / "rewritten", "140")
    for name, seeds in [("rewrite", 20), ("d0", 30)]:
        log = RESULTS / f"{name}-mutants"
        run(log, f"tools/surface/{name}_mutants.sh", "1", seeds)
        counts = Counter(map(int, re.findall(r"^seed (\d+):", log.read_text(), re.M)))
        require(counts == {i: 2 if name == "d0" else 1 for i in range(1, seeds + 1)}, counts)
    blocker = OUT / "kernel.txt"
    transcript = OUT / "fragment.txt"
    run(blocker, "lake", "env", "lean", "-j1", PROBE / "blocker.lean", cwd=PIPE,
        expected=1 if side == "parent" else 0, merge=True)
    run(transcript, "just", "experimental-fragment", exporter, "complete", cwd=PIPE, merge=True)
    common = kernel(side, blocker, transcript, (PIPE / "scripts/FragmentTest.lean").read_text())
    (RESULTS / "common-fragment.txt").write_text(common)
    (RESULTS / "coverage.json").write_text(json.dumps(coverage, indent=2) + "\n")
    print(coverage)


if __name__ == "__main__":
    OUT = Path(os.environ["OUT"])
    INPUT = OUT / "inputs"
    RESULTS = OUT / "results"
    stage, binary = sys.argv[1:]
    {"export": export, "native": native}[stage](Path(binary).resolve(strict=True))
