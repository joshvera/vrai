"""Experimental corpus accounting. Read only the private base snapshot and captures."""
import argparse
from collections import Counter, defaultdict
import json
from pathlib import Path
import re
import sys

from capture import verify, verify_export

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "ci"))
from props import decode, exact, expectations, indexed, reconcile, require, unique


def directory() -> Path:
    parser = argparse.ArgumentParser()
    parser.add_argument("--experimental", type=Path, required=True)
    return parser.parse_args().experimental


def records(path: Path):
    with path.open() as stream:
        for line in stream:
            if line.startswith("{"):
                yield decode(line)


def by_model(rows, label):
    return unique((((r["spec"], r["model"]), r) for r in rows if "spec" in r), label)


def stem(key):
    path, name = key
    return path.removesuffix(".spock").replace("/", "_") + "__" + name


def text(value):
    return isinstance(value, str) and bool(value.strip())


def validate_census(key, row):
    label = " ".join(key)
    require(type(row.get("ok")) is bool, f"{label}: invalid ok")
    if not row["ok"]:
        require(text(row.get("error")), f"{label}: invalid error")
        return
    for field in ("translated", "ignored"):
        values = row.get(field)
        require(isinstance(values, list) and all(map(text, values)), f"{label}: invalid {field}")
    fairness = row.get("fairness")
    require(type(fairness) is int and fairness >= 0, f"{label}: invalid fairness")
    errors = row.get("unsupported")
    require(isinstance(errors, list) and all(
        isinstance(pair, list) and len(pair) == 2 and all(map(text, pair)) for pair in errors
    ), f"{label}: invalid unsupported")


def joined(d: Path, census, lower, ledger):
    require(census, "empty Lean census")
    root = d / "base/spock"
    graphs = indexed(records(d / "graphs"), "entry", "Rust")
    paths = [str(p.relative_to(root)) for folder in ("examples", "specs")
             for p in (root / folder).rglob("*.spock")]
    exact("Rust entries", paths, graphs)
    entries = indexed((r for r in census if "entry" in r), "entry", "Lean")
    exact("Lean entries", paths, entries)
    lean = by_model(census, "Lean")
    exports = by_model(records(d / "exports"), "exports")
    rust = {}
    for path, graph in graphs.items():
        names = indexed(graph["inventory"], "model", path)
        exact(path, graph["models"], graph["lowered"])
        exact(path, [n for n, error in graph["lowered"].items() if error is None], names)
        exact(path + " Lean requests", names, indexed(entries[path]["requests"], "model", path))
        for name, ir in names.items():
            rust[path, name] = ir
    require(rust, "empty Rust inventory")
    exact("Lean models", rust, lean)
    for key, row in lean.items():
        validate_census(key, row)
    filenames = unique(((stem(k), k) for k in rust), "IR filename")
    exact("IR exports", rust, exports)
    files = {p.stem for p in (d / "ir").glob("*.json")}
    exact("IR files", [stem(k) for k in exports if "error" not in exports[k]], files)
    results = indexed(lower["models"], "model", "lowering")
    expected = {n for n, k in filenames.items() if lean[k]["ok"] and n in files}
    exact("lowering", expected, results)
    ci = d / "base/ci"

    def lines(file):
        return [line for line in (ci / file).read_text().splitlines()
                if line and not line.startswith("#")]

    proved = lines("lowercheck_proved.txt")
    exact("F0020 proved", proved,
          [n for n, r in results.items() if r["proved"]["checked"] is True])
    exceptions = unique((line.split(" | ") for line in lines("lowercheck_expected.txt")), "spike")
    exact("spike exceptions", exceptions, [n for n, r in results.items() if r["class"] != "match"])
    for n, result in results.items():
        require(result["class"] == exceptions.get(n, "match"), f"{n}: spike mismatch")
        require(type(result["proved"]["checked"]) is bool, f"{n}: invalid proved result")
    rows = {}
    requested = set()
    for key, ir in sorted(rust.items()):
        path, name = key
        src = entries[path]
        request = indexed(src["requests"], "model", path)[name]
        require(type(request.get("fairness")) is bool, f"{path} {name}: invalid fairness request")
        model = reconcile(path, d / "graphs", (root / path).read_bytes(), request,
                          lean[key], ir, src["declared"], indexed(src["laws"], "alias", path))
        requested.add((model.key, "model"))
        claims = {}
        for identity, claim in model.claims.items():
            pair = model.key, identity
            requested.add(pair)
            claims[identity] = {}
            if claim["kind"] == "temporal":
                claims[identity] = dict(error=claim.get("error"), cli=ledger.get(pair, ("", ""))[1])
        result = results.get(stem(key), {})
        proof = result.get("proved", {})
        rows[model.key] = dict(settings=model.settings, accepted=lean[key]["ok"],
                               refusal=lean[key].get("error"), ir=stem(key) in files,
                               requests=claims, spike=result.get("class"),
                               lift=result.get("lift"), proved=proof.get("checked"),
                               refusedPart=proof.get("refused"),
                               ignored=lean[key].get("ignored"),
                               spikeDifferences=[item["part"] for item in result.get("diffs", [])],
                               differences=[dict(part=item["part"], diagnostic=(
                                   "normalisation" if item["diff"] == "normalisation" else "structural"))
                                   for item in proof.get("diffs", [])])
    exact("property ledger", requested, ledger)
    for key, row in rows.items():
        require(ledger[key, "model"][0].partition(" ")[2] == row["settings"],
                f"{key}: model settings differ")
    return rows


def inputs(d):
    ledger = expectations(d / "base/ci/props_expected.txt", None)
    return (list(records(d / "census")), decode((d / "lower.json").read_text()),
            {k: v for k, v in ledger.items() if not k[0].startswith("testbed@")})


def summary(rows):
    counts = Counter({"models": len(rows), "translation refused": 0, "missing IR": 0,
                      "ignored fairness": 0})
    kinds = Counter()
    gaps = defaultdict(set)
    for key, row in rows.items():
        counts["accepted" if row["accepted"] else "translation refused"] += 1
        counts["IR" if row["ir"] else "missing IR"] += 1
        if row["spike"]:
            counts[row["spike"]] += 1
        if row["proved"] is not None:
            counts["proved check" if row["proved"] else "unproved"] += 1
        if row["spike"] == "match" and row["proved"] is False:
            counts["match without proved check"] += 1
        if any(q.get("error") for q in row["requests"].values()):
            counts["models with unsupported temporal"] += 1
        if row["lift"]:
            gaps["spike " + row["lift"]].add(key)
        if row["refusedPart"]:
            gaps["proved lift refused: " + row["refusedPart"]].add(key)
        if row["accepted"] and "fairness" in row["ignored"]:
            counts["ignored fairness"] += 1
        for part in row["spikeDifferences"]:
            gaps["spike difference: " + re.sub(r"\[\d+\]", "", part)].add(key)
        for diff in row["differences"]:
            gaps[f"proved {diff['diagnostic']}: {diff['part']}"].add(key)
        if row["differences"]:
            structural = any(diff["diagnostic"] == "structural" for diff in row["differences"])
            counts["structural differences" if structural else "spike normalizer succeeds"] += 1
        for identity, evidence in row["requests"].items():
            kind = identity.split()[0]
            kinds[kind] += 1
            if kind != "temporal":
                continue
            if not row["accepted"]:
                counts["temporal on refused model"] += 1
            elif evidence["error"]:
                counts["temporal unsupported"] += 1
                gaps[evidence["error"]].add(key)
            else:
                counts["temporal translated"] += 1
            cli = evidence["cli"]
            counts["ledger " + cli.split(":")[0]] += 1
            if cli.startswith("unsupported:") and not evidence["error"]:
                gaps["CLI " + cli].add(key)
    require(counts["accepted"] and kinds["temporal"], "empty accepted or temporal population")
    ranking = sorted(((len(keys), reason) for reason, keys in gaps.items()),
                     key=lambda item: (-item[0], item[1]))
    return dict(counts=counts, requested=kinds, affected_models=ranking)


if __name__ == "__main__":
    directory_path = directory()
    verify_export(directory_path)
    inventory = joined(directory_path, *inputs(directory_path))
    totals = summary(inventory)
    if totals["counts"]["ignored fairness"]:
        ignored = [name for name, row in inventory.items() if "fairness" in (row["ignored"] or [])]
        raise ValueError(", ".join(ignored) + ": ignored fairness")
    verify(directory_path)
    print(totals["counts"], totals["requested"], file=sys.stderr)
    print(json.dumps(totals, sort_keys=True))
    for name, row in inventory.items():
        print(json.dumps(dict(model=name, **row), sort_keys=True))
