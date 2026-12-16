"""#273 necessary conditions for the *existing* scalar certificate. No search or proof."""
from collections import Counter
import json
from pathlib import Path
import subprocess
import sys
import tempfile

from demo import GRAPHS, HERE, digest, require, source

ROOT = HERE.parents[2]
AST = Path("target/debug/examples/ast_dump").resolve()
IR = AST.with_name("ir_dump")


def controls(work: Path) -> set[bytes]:
    """Reproduce the pinned parser requests with the census build."""
    entry = work / "capture.spock"
    sources = set()
    for q, pin in GRAPHS.items():
        entry.write_bytes(source(q))
        graph = subprocess.check_output([AST, "--inventory", entry.name], cwd=work)
        require(digest(graph) == pin, f"q={q}: parser inventory changed")
        require(json.loads(graph)["models"] == ["demo"], "control model")
        sources.add(entry.read_bytes())
    require(len(sources) == 2, "collapsed controls")
    return sources


def shape(program: dict, name: str) -> dict:
    """Keep every integer-valued singleton with a selected invariant as an upper bound.

    Even allow a different struct tag, initial value, transition, predicate, constants,
    bounds, constraints and imports. No such generalizations are assumed proved.
    """
    model = program["model"]
    require(model["name"] == name, f"wrong IR model for {name}")
    if model.get("assumptions_only"):
        return dict(screen="no behavior", fields=[], invariants=[])
    state = program["types"][program["state"]]
    fields = state["kind"]["Struct"]
    types = [program["tys"][f["ty"]] for f in fields]
    names = [program["fns"][i]["name"] for i in model["invariants"]]
    if len(fields) != 1:
        reason = "multiple state fields" if fields else "empty state"
    elif types[0] not in ("Int", "Nat") and not (isinstance(types[0], dict) and "Range" in types[0]):
        reason = "non-integer field"
    elif not names:
        reason = "no invariant"
    else:
        reason = "integer row with invariant"
    return dict(screen=reason, fields=types, state=state["name"], tag=program["state"],
                invariants=names, init=program["actions"][model["init"]]["name"],
                next=program["actions"][model["next"]]["name"])


def enumerate_models(out: Path, work: Path) -> list[dict]:
    pinned = controls(work)
    files = sorted(str(p) for d in ("specs", "examples") for p in Path(d).rglob("*.spock"))
    graphs = list(map(json.loads, subprocess.check_output([AST, "--inventory", *files]).splitlines()))
    require([g["entry"] for g in graphs] == files, "entry inventory")
    ledger = [line.split(" | ")[0] for line in (ROOT / "ci/props_expected.txt").read_text().splitlines()
              if not line.startswith("#") and " | model | " in line]
    keys = {}
    for g in graphs:
        path = g["entry"]
        require("error" not in g, f"{path}: {g.get('error')}")
        declared = [i["Model"]["name"]["text"] for i in g["files"][0]["ast"]["items"] if "Model" in i]
        require(sorted(declared) == sorted({m.partition("[")[0] for m in g["models"]}), path)
        require(sorted(g["models"]) == sorted(g["lowered"]), f"{path}: missing lowering")
        raw = Path(path).read_bytes()
        for model in g["models"]:
            key = f"{path} {model}"
            require(key not in keys, f"duplicate {key}")
            # demo.bind checks exact bytes before considering reports. An unexpected
            # hit would require the full capture and proof, never count it on shape.
            require(raw not in pinned, f"{key}: pinned source needs full certification")
            keys[key] = dict(key=key, group="core" if key in ledger else "0.18",
                             source=digest(raw), first="source pin", error=g["lowered"][model])
    require(len(set(ledger)) == len(ledger) == 264 and set(ledger) <= keys.keys(), "core ledger")
    require(len(keys) == 293, "review core inventory changes")

    data = subprocess.check_output([IR, work, *files])
    seen = set()
    for record in map(json.loads, data.splitlines()):
        path, name = record["spec"], record["model"]
        key = f"{path} {name}"
        require(key in keys and key not in seen, f"unexpected IR: {key}")
        seen.add(key)
        row = keys[key]
        require(row["error"] == record.get("error"), f"inconsistent lowering: {key}")
        if row["error"]:
            row.update(screen="lowering refused")
            continue
        filename = path.removesuffix(".spock").replace("/", "_") + "__" + name + ".json"
        raw = (work / filename).read_bytes()
        program = json.loads(raw)
        require(program["files"][0] == path, f"wrong entry: {key}")
        row.update(shape(program, name), ir=digest(raw))
        if len(row["fields"]) == 1:
            (out / "singletons" / filename).write_bytes(raw)
    require(seen == keys.keys(), f"missing exports: {keys.keys() - seen}")
    return list(keys.values())


def main(out: Path) -> None:
    out.mkdir()
    (out / "singletons").mkdir()
    with tempfile.TemporaryDirectory() as tmp:
        rows = enumerate_models(out, Path(tmp))
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    manifest = dict(head=head, controls=GRAPHS, binaries={p.name: digest(p.read_bytes()) for p in (AST, IR)})
    (out / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
    (out / "models.jsonl").write_text("".join(json.dumps(r) + "\n" for r in rows))
    lines = [f"Scalar census at `{head}`", "", f"0/{len(rows)} match the source pins.",
             "Ignoring the fixed request, the first structural filter per model is", "",
             "| Filter | Core | 0.18 | Total |", "|---|---:|---:|---:|"]
    counts = Counter(row["screen"] for row in rows)
    core = Counter(row["screen"] for row in rows if row["group"] == "core")
    for reason, n in counts.most_common():
        lines.append(f"| {reason} | {core[reason]} | {n-core[reason]} | {n} |")
    lines += ["", "Integer rows with an invariant are candidates only, never certificates."]
    (out / "summary.md").write_text("\n".join(lines) + "\n")
    print("\n".join(lines))


if __name__ == "__main__":
    main(Path(sys.argv[1]))
