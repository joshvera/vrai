"""F0023. Match the temporal ledger to a fresh export, without searching any model."""
import argparse
from collections import Counter
from hashlib import sha256
from pathlib import Path
import re
import tempfile

from props import checked, decode, exact, expectations, indexed, model_instance, require, unique

SNAPSHOT = Path("ci/temporal_inventory.txt")


def operators(formula):
    """Keep the operator tree, including branch bounds, but omit predicate IDs and domains."""
    (tag, value), = formula.items()
    if tag in ("State", "Step"):
        return tag
    if tag == "Probability":
        return f"{tag}({value[0]})"
    if tag == "Paths":
        op, child = value
        if isinstance(op, dict):
            (name, bound), = op.items()
            op = name if bound is None else f"{name}[{bound}]"
        return f"{op}({operators(child)})"
    if tag in ("All", "Any"):
        value = value[2]
    children = value if isinstance(value, list) else [value]
    return f"{tag}({','.join(map(operators, children))})"


def generated(refinements):
    """Derive the exact temporal children from each target, independently of properties."""
    for ref in refinements:
        name = ref["name"]
        yield name + ": initial states", name
        n = len(ref["fairness"])
        for i in range(n):
            yield name + ": fairness" + (f" {i+1}" if n > 1 else ""), name


def path_name(path):
    return "::".join(segment["text"] for segment in path["segments"])


def refinement_identity(graph: dict, ref: dict) -> tuple[str, str]:
    """Follow module imports from the entry, independently of ledger paths."""
    target = path_name(ref["spec"])
    name = f"refines {target} via {path_name(ref['map'])}"
    unit = graph["files"][0]
    *aliases, spec = target.split("::")
    for alias in aliases:
        uses = [i["Use"] for i in unit["ast"]["items"] if "Use" in i]
        matches = [u["module"] for u in uses if u["imports"] == "Path"
                   and (u["alias"] or u["module"]["file"])["text"] == alias]
        require(len(matches) == 1, f"{unit['path']}: unresolved module {alias} in {name}")
        module, = matches
        path = "::".join(x["text"] for x in [*module["dirs"], module["file"]])
        files = [f for f in graph["files"] if f["module"] == path]
        require(len(files) == 1, f"{unit['path']}: unresolved graph module {path}")
        unit, = files
    specs = [i["Spec"]["name"]["text"] for i in unit["ast"]["items"] if "Spec" in i]
    require(specs.count(spec) == 1, f"{unit['path']}: unresolved spec {spec}")
    prefix = "" if unit["path"] == graph["entry"] else unit["path"] + "::"
    return name, "refinement " + prefix + name


def source_requests(declared, name, raw, interfaces):
    """Read effective requests before lowering. Child overrides keep the parent's slot."""
    chain = []
    while name:
        require(name not in chain, f"cyclic model inheritance: {name}")
        chain.append(name)
        base = declared[name]["base"]
        name = base and base["text"]
    bindings, pins = {}, {}
    properties, refinements = [], []
    for ancestor in reversed(chain):
        for entry in declared[ancestor]["entries"]:
            (kind, data), = entry.items()
            if kind == "Set" and data["key"]["text"] == "properties":
                value = data["value"]
                properties = value["kind"].get("Seq", [value])
            elif kind == "Refines":
                refinements = data["refinements"]
            elif kind in ("Const", "Type", "Atoms"):
                key = (path_name(data["ty"]) if kind == "Type" else
                       data["ty"]["text"] if kind == "Atoms" else data["name"]["text"])
                # Surface/Effects.lean resolves these before the census hashes
                # the remaining entries. Keep the chosen implementation visible.
                if kind == "Type" and key in interfaces:
                    target, args = data["target"]["kind"]["Path"]
                    require(not args and not data["ty_args"], f"generic pin for {key}")
                    pins[key] = path_name(target)
                    continue
                span = data["span"]
                bindings[kind, key] = raw[span["lo"]:span["hi"]]
    names = [(path_name(e["kind"]["Path"]) if "Path" in e["kind"] else f"property {i}",
              e["span"]["lo"]) for i, e in enumerate(properties, 1)]
    fingerprint = sha256(b"\0".join(bindings.values())).hexdigest() if bindings else None
    return names, refinements, (fingerprint, pins)


def export(root, tools):
    paths = sorted(p.relative_to(root).as_posix() for d in ("specs", "examples")
                   for p in (root / d).rglob("*.spock"))
    require(paths, "empty temporal corpus")
    data = checked([tools / "ast_dump", "--inventory", *paths], root)
    graphs = indexed(map(decode, data.splitlines()), "entry", "Rust graphs")
    exact("Rust graphs", paths, graphs)
    with tempfile.TemporaryDirectory() as tmp:
        checked([tools / "ir_dump", tmp, *paths], root)
        files = {}
        for path, graph in graphs.items():
            require("error" not in graph, f"{path}: {graph.get('error')}")
            models = unique(((m, None) for m in graph["models"]), path)
            exact(path, models, graph["lowered"])
            raw = (root / path).read_bytes()
            items = graph["files"][0]["ast"]["items"]
            declared = unique(((i["Model"]["name"]["text"], i["Model"])
                               for i in items if "Model" in i), path)
            interfaces = {i[k]["name"]["text"] for i in items for k in ("Interface", "Trait")
                          if k in i and not i[k].get("type_params")}
            require(declared.keys() <= models.keys(), f"{path}: missing declared model")
            ir = indexed(graph["inventory"], "model", path)
            exact(path, [m for m, error in graph["lowered"].items() if error is None], ir)
            for name, error in graph["lowered"].items():
                key = f"{path} {name}"
                if error is not None:
                    # A refusal cannot hide a temporal request. As in trcensus, only
                    # simple source-only safety models can be accounted for here.
                    model = declared[name]
                    require(not model["base"] and all(
                        "Set" in e and e["Set"]["key"]["text"] in
                        {"init", "next", "invariants", "step_properties", "constraints",
                         "step_constraints", "deadlock", "expect", "assumptions", "inductive"}
                        for e in model["entries"]), f"{key}: unresolved source requests")
                    yield key, error, None, None
                    continue
                filename = path[:-len(".spock")].replace("/", "_") + f"__{name}.json"
                require(filename not in files, f"{key}: duplicate IR filename {filename}")
                files[filename] = key
                model = decode((Path(tmp) / filename).read_text())["model"]
                require(model["name"] == name, f"{key}: wrong IR model")
                for kind, field in (("temporal", "properties"), ("refinement", "refinements")):
                    names = [p["name"] for p in model.get(field, [])]
                    require(names == ir[name][kind], f"{key}: Rust {kind} exports disagree")
                names, refs, bindings = (source_requests(declared, name, raw, interfaces)
                                         if name in declared else ([], [], None))
                parents = unique((refinement_identity(graph, r) for r in refs), key)
                require(list(parents) == ir[name]["refinement"], f"{key}: source refinements disagree")
                children = dict(generated(model.get("refinements", [])))
                actual = [(p["name"], p["span"]["lo"]) for p in model["properties"]
                          if p["name"] not in children]
                require(names == actual, f"{key}: source requests {names}, lowered {actual}")
                yield key, None, model, (bindings, parents)
        exact("IR files", files, [p.name for p in Path(tmp).glob("*.json")])


def inventory(exports, ledger):
    models = unique(((key, fields) for key, *fields in exports), "Rust models")
    corpus = {}
    for (model, claim), row in ledger.items():
        if not model.startswith("testbed@"):
            corpus.setdefault(model, {})[claim] = row
    exact("corpus models", models, corpus)
    rows = []
    counts = Counter()
    for key, (error, ir, source) in sorted(models.items()):
        claims = corpus[key]
        require("model" in claims, f"{key}: missing model row")
        settings, _, rust = claims["model"]
        policy = settings.split()[0]
        instance = model_instance(key, settings)
        temporal = {k: row for k, row in claims.items() if k.startswith("temporal ")}
        refs = [k for k in claims if k.startswith("refinement ")]
        if error is not None:
            require(error and policy == "unlowered" and rust == "unsupported:" + error
                    and not temporal and not refs, f"{key}: unaccounted Rust refusal")
            counts["unlowered"] += 1
            continue
        bindings, parents = source
        exact(key + " qualified refinements", parents.values(), refs)
        if ir["properties"]:
            fingerprint, pins = bindings
            actual = key + (f" bindings={fingerprint}" if fingerprint else "")
            require(instance == actual, f"{key}: stale model bindings, expected {actual}")
            if pins:
                instance += " pins=" + ",".join(f"{k}={v}" for k, v in sorted(pins.items()))
        refinements = ir.get("refinements", [])
        exact(key + " refinements", indexed(refinements, "name", key), parents)
        children = unique(generated(refinements), key)
        props = indexed(ir["properties"], "name", key)
        direct = {}
        for name, prop in props.items():
            if name not in children:
                offset = f"@{prop['span']['lo']}" if re.fullmatch(r"property [1-9]\d*", name) else ""
                direct["temporal " + name + offset] = name
        exact(key + " temporal requests", direct, temporal)
        exact(key + " synthesized requests", children, set(props) - set(direct.values()))
        for claim, name in direct.items():
            status = temporal[claim]
            require(status[0] == policy and policy in ("run", "slow", "blocked"),
                    f"{key} {claim}: invalid policy {status[0]}")
            rows.append((instance, claim, operators(props[name]["formula"]), *status))
            counts[policy] += 1
        for name, ref in children.items():
            parent = parents[ref]
            # These are sub-obligations of the refinement, not additional C2 verdicts.
            rows.append((instance, parent + name[len(ref):], operators(props[name]["formula"]),
                         *claims[parent]))
            counts["synthesized"] += 1
    require(sum(counts[p] for p in ("run", "slow", "blocked")), "empty temporal inventory")
    print(f"{len(models)} models, {len(rows)} temporal predicates: {dict(counts)}")
    return ("# Generated by just temporal-inventory-write from Rust IR and ci/props_expected.txt\n"
            "# Refinement children carry their parent's disposition in the temporal differential.\n"
            "# entry model [bindings=SHA256] [pins=...] | request | operators | policy | Lean | Rust\n"
            + "".join(" | ".join(row) + "\n" for row in sorted(rows)))


def check_snapshot(saved: str, current: str) -> None:
    if saved != current:
        exact(str(SNAPSHOT), current.splitlines(), saved.splitlines())
        raise ValueError(f"stale {SNAPSHOT}, regenerate with just temporal-inventory-write")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    root = Path("spock").resolve()
    text = inventory(export(root, root / "target/release/examples"),
                     expectations("ci/props_expected.txt", None))
    if args.write:
        SNAPSHOT.write_text(text)
    else:
        check_snapshot(SNAPSHOT.read_text(), text)


if __name__ == "__main__":
    main()
