"""Run the experimental F0020 fixtures against a freshly audited Pipeline checkout."""
import argparse
from collections import Counter
from copy import deepcopy
import json
import os
from pathlib import Path
import shutil
import subprocess

import replay as r


def revision(root: Path) -> str:
    return r.checked(r.run(["git", "rev-parse", "HEAD"], root)).decode().strip()


def export(base: Path, out: Path) -> None:
    """Build both exporters from the reviewed snapshot, including its lock and corpus."""
    r.expect(revision(base), r.BASE, "lowering source revision")
    spock = base / "spock"
    r.checked(r.run(["git", "diff", "--exit-code", "HEAD", "--", "spock", "tools/spock"], base))
    shutil.copyfile(base / "tools/spock/ir_dump.rs", spock / "crates/spock_types/examples/ir_dump.rs")
    for name in ("rustc", "cargo"):
        path = r.checked(r.run(["rustup", "which", "--toolchain", "1.97", name]))
        r.record_tool(Path(path.decode().strip()), "--version")
    subprocess.run(["cargo", "+1.97", "build", "--locked", "-p", "spock_types",
                    "--example", "ast_dump", "--example", "ir_dump"], cwd=spock, check=True)
    entries = sorted(str(path.relative_to(spock)) for folder in ("examples", "specs")
                     for path in (spock / folder).rglob("*.spock"))
    r.expect(len(entries), 153, "pinned corpus size")
    (out / "ir").mkdir()
    for name, arg, dest in (("ast_dump", "--inventory", "corpus.jsonl"),
                            ("ir_dump", out / "ir", "exports.jsonl")):
        binary = spock / "target/debug/examples" / name
        r.record_tool(binary)
        with (out / dest).open("xb") as stream:
            subprocess.run([binary, arg, *entries], cwd=spock, check=True, stdout=stream)
    lines = (out / "corpus.jsonl").read_bytes().splitlines(keepends=True)
    graphs = [r.load_json(line, "graph")["entry"] for line in lines]
    r.expect(graphs, entries, "corpus graph entries")
    (out / "graphs.jsonl").write_bytes(b"".join(
        line for entry, line in zip(graphs, lines, strict=True) if entry in r.PINS["graphs"]))
    files = [out / "corpus.jsonl", out / "exports.jsonl", *sorted((out / "ir").glob("*.json"))]
    manifest = "".join(f"{r.digest(p)}  {p.relative_to(out)}\n" for p in files)
    (out / "exports.sha256").write_text(manifest)
    r.expect(r.digest(out / "exports.sha256"), r.PINS["exports"], "corpus export manifest SHA-256")
    print(f"exports SHA-256 {r.PINS['exports']}", flush=True)


def check_result(row: r.JsonObject, verdict: r.JsonObject, code: int, improved: bool) -> None:
    """Compare both routes by model, including refusal reasons and ordered differences."""
    name = row["model"]
    spike = row["spike"]
    r.expect(code, {"match": 0, "differ": 1, "lift_refused": 3}[spike], f"{name} exit")
    proof = {"checked": row["proved"] or improved}
    if row["refusedPart"] is not None:
        proof["refused"] = row["refusedPart"]
    else:
        proof["diffs"] = [] if improved else row["differences"]
    wanted = dict(proved=proof, load_ms=r.ELAPSED_MS, elab_ms=r.ELAPSED_MS)
    if spike == "lift_refused":
        wanted["lift"] = row["lift"]
    else:
        if type(verdict["parts"]) is not int or verdict["parts"] <= 0:
            raise ValueError(f"{name}: invalid part count")
        wanted.update(parts=verdict["parts"], ok=spike == "match", check_ms=r.ELAPSED_MS,
                      diffs=[{"part": part, "diagnostic": "structural"}
                             for part in row["spikeDifferences"]])
    # The inventory retains the classification, not the two full printed terms.
    # The eight compared models also get exact diagnostic checks in check_fixtures.
    normalized = deepcopy(verdict)
    for result in (normalized, normalized["proved"]):
        for diff in result.get("diffs", []):
            r.expect(set(diff), {"part", "diff"}, f"{name} difference")
            text = diff.pop("diff")
            if not isinstance(text, str) or not text:
                raise ValueError(f"{name}: empty diagnostic")
            diff["diagnostic"] = "normalisation" if text == "normalisation" else "structural"
    r.match_observation(normalized, wanted, name)


def check_census(census: list[r.JsonObject], names: list[str]) -> None:
    *entries, summary = census
    r.match_observation(summary, dict(models=len(names), accepted=len(names),
                                      spock_refuses=0, accepted_spock_refuses=0), "census")
    observed = []
    for entry in entries:
        if "entry" in entry and "requests" in entry and "model" not in entry:
            continue  # trcensus also prints a declaration inventory for each file.
        r.expect(entry.get("ok"), True, f"unexpected census refusal {entry.get('spec')}")
        observed.append(f"{entry['spec']} {entry['model']}")
    r.expect(sorted(observed), names, "accepted census identities")


def sweep(pipeline: Path, out: Path, rows: list[r.JsonObject], improved: set[str]) -> None:
    graphs = out / "corpus.jsonl"
    census = r.checked(r.run([pipeline, "trcensus", graphs]))
    (out / "census.jsonl").write_bytes(census)
    names = sorted(row["model"] for row in rows)
    check_census(r.decode(census, "census"), names)
    exports = r.decode((out / "exports.jsonl").read_bytes(), "exports")
    r.expect(len(exports), len(names), "IR export count")
    r.expect(sorted(f"{e['spec']} {e['model']}" for e in exports if "error" not in e),
             names, "IR identities")
    r.expect(sorted(p.name for p in (out / "ir").iterdir()),
             sorted(r.ir_name(*name.split()) for name in names), "IR files")
    exits = Counter()
    stale = []
    with (out / "sweep.jsonl").open("xb") as log:
        for row in rows:
            spec, model = row["model"].split()
            ir = out / "ir" / r.ir_name(spec, model)
            result = r.run([pipeline, "lowercheck", graphs, spec, model, ir])
            verdict = r.load_json(result.stdout, row["model"])
            log.write(r.serialize_rows([dict(model=row["model"], exit=result.returncode,
                                             irSha256=r.digest(ir), verdict=verdict)]))
            try:
                check_result(row, verdict, result.returncode, row["model"] in improved)
            except ValueError as error:
                stale.append(error)
            exits[result.returncode] += 1
    if stale:
        raise ExceptionGroup("stale lowering inventory", stale)
    print(f"confirmed {len(rows)} models, exits={dict(exits)}, proved={188 + len(improved)}, "
          f"refused=68, differences={8 - len(improved)}", flush=True)


def regenerate(out: Path, current: bool) -> None:
    """Emit reviewable observations from the actual run, keeping measured times in the raw log."""
    whole = r.decode((out / "whole-models.jsonl").read_bytes(), "whole models")
    fixtures = r.decode((out / "fixtures.jsonl").read_bytes(), "fixtures")
    comparisons = [{key: row[key] for key in ("entry", "model", "exit", "verdict")} for row in whole]
    for row in comparisons:
        for field in ("load_ms", "elab_ms", "check_ms"):
            row["verdict"][field] = "@elapsed-ms"
    observed = dict(comparisons=comparisons, fixtures=fixtures)
    if not current:
        pinned = r.load_json((r.HERE / "expected.json").read_bytes(), "expected.json")
        r.match_observation(observed, pinned, "regenerated expected.json")
    dest = "current.json" if current else "expected.json"
    r.publish(out / dest, (json.dumps(observed, sort_keys=True, indent=2) + "\n").encode())


def current_pairs() -> bytes:
    """Apply the known translator name changes to the baseline only, never to observations."""
    # Cx.temp encodes role, lexical depth (#361) and scope in the hygienic name (#440).
    names = {
        "init.__l998": "$l:0:init", "init.__l996": "$l:1:init",
        "init.__l994": "$l:2:init", "init.__l992": "$l:3:init",
        "init_no_bcast.__l998": "$l:0:init_no_bcast",
        "State::write.__l989": "$l:0:State::write",
        "State::read.__l990": "$l:0:State::read",
        "State::bump.__l989": "$l:0:State::bump",
        "State::bump.__l987": "$l:1:State::bump",
        "State::step.__l989": "$l:0:State::step",
        "State::receive.__s": "$subsetS:0:State::receive",
        "State::receive.__x": "$subsetX:0:State::receive",
        "Cell::add.": "<Cell as Counter>::add.",
        "Mem::": "<Mem as Log>::", "Tail::": "<Tail as Log>::",
    }
    for owner in ("Mem", "Tail"):
        for method in ("append", "last"):
            key = f"<{owner} as Log>::{method}"
            names[f"{key}.self"] = f"$receiver:0:{key}"
    for index in range(10):
        names[f"State::init.pc#{index}"] = f"$pick{index}:0:State::init"
    rows = r.decode((r.HERE / "pairs.jsonl").read_bytes(), "pairs.jsonl")
    for row in rows:
        for old, new in names.items():
            row["right"] = row["right"].replace(old, new)
    return r.serialize_rows(rows)


def current_expected() -> r.Expected:
    """Pin the current nested-let diagnostic without modifying a measured difference."""
    expected = r.load_expected(current_pairs())
    # bindingWrites emits a slot for each subtuple. The first differing
    # projection is now in v5, so both 120-character windows move.
    diagnostic = (
        "lifted: …v3 = <v1, v2>; let v4 = v3.1; let v5 = v4.1; let v6 = v4.2; "
        "let v7 = v3.2; let v8 = v7.1; let v9 = v7.2; let v10 = <(v5 …\n"
        "      elab: …v3 = <v1, v2>; let v4 = v3.1; let v5 = v3.1.1; let v6 = v3.1.2; "
        "let v7 = v3.2; let v8 = v3.2.1; let v9 = v3.2.2; let v10…"
    )
    [verdict] = [row["verdict"] for row in expected.comparisons
                 if (row["entry"], row["model"]) == ("specs/sliding_puzzles.spock", "klotski")]
    for route in (verdict, verdict["proved"]):
        [diff] = route["diffs"]
        r.expect(diff["part"], "next", "klotski nested tuple")
        diff["diff"] = diagnostic
    return expected


def main(current: bool, out: Path) -> None:
    base = r.REPO / "pinned"
    subject = r.REPO if current else base
    package = subject / "formal/Pipeline"
    r.expect(Path.cwd(), package, "lake env checkout")
    pipeline = package / ".lake/build/bin/pipeline"
    prefix = r.checked(r.run(["lean", "--print-prefix"], package)).decode().strip()
    lean = Path(prefix) / "bin/lean"
    out.mkdir()
    print(f"subject={revision(subject)} driver={revision(r.REPO)} exports={r.BASE}", flush=True)
    r.record_environment()
    r.record_tool(lean, "--version")
    r.record_tool(pipeline)
    data = (r.HERE.parent / "translation-gaps/inventory.jsonl").read_bytes()
    models = r.cases(data)
    expected = current_expected() if current else r.load_expected()
    improved = set()
    # 23ea2065 changed only the whole-model comparison on these six entries.
    # Fixtures.lean still probes raw aeqA on the same eight action pairs.
    if current:
        for row in expected.comparisons:
            parts = models[row["entry"], row["model"]]
            if set(parts.values()) == {"normalisation"}:
                r.match_observation(row["verdict"]["proved"], dict(checked=False, diffs=[
                    dict(part=k, diff=v) for k, v in parts.items()]), row["entry"])
                improved.add(f"{row['entry']} {row['model']}")
                row["verdict"]["proved"] = dict(checked=True, diffs=[])
        r.expect(len(improved), 6, "defined right-hand aliases")
    export(base, out)
    # The driver runs outside the Lake package. Resolve relative search paths here.
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(str(Path(p).resolve()) for p in env["LEAN_PATH"].split(os.pathsep))
    try:
        r.check_fixtures(out, pipeline, lean, env, models, expected)
        regenerate(out, current)
    finally:
        # Retain the full sweep even when one of the focused expectations is stale.
        sweep(pipeline, out, r.inventory(data)[1], improved)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--experimental", required=True, choices=("pinned", "current"))
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    main(args.experimental == "current", args.out.resolve())
