"""Run python3 -B docs/research/scope_counts.py PATH_TO_surface_ast_dump from the repo.

Use the spock_types example built from the same checkout. Count models once per
syntax feature and requests once per property feature, regardless of multiplicity.
"""
import json
import subprocess
import sys
from collections import Counter
from pathlib import Path


def walk(tree):
    if isinstance(tree, dict):
        yield tree
        for child in tree.values():
            yield from walk(child)
    elif isinstance(tree, list):
        for child in tree:
            yield from walk(child)


def tag(value):
    return next(iter(value)) if isinstance(value, dict) else value


def path(value):
    return "::".join(part["text"] for part in value["segments"])


def literal(arm):
    record = arm["kind"].get("Struct") if isinstance(arm["kind"], dict) else None
    if not record or record["base"] or record["type_args"] or len(record["fields"]) != 1:
        return False
    expr = record["fields"][0][1]
    return expr is not None and tag(expr["kind"]) == "Int"


def features(tree):
    for node in walk(tree):
        kind = node.get("kind")
        form = tag(kind)
        if form:
            yield form
        for key in ("op", "quant", "keyword"):
            if key in node:
                yield node[key]
        if kind in ("Fn", "Action") and node.get("params"):
            yield "params " + kind
        if "pattern" in node:
            yield "pattern " + tag(node["pattern"]["kind"])
        if node.get("filter"):
            yield "filtered"
        if form == "Range":
            yield "inclusive" if kind["Range"]["inclusive"] else "exclusive"
        if "callee" in node and tag(node["callee"]["kind"]) == "Path":
            yield "call " + path(node["callee"]["kind"]["Path"])
        if "method" in node:
            yield "method " + node["method"]["text"]
        if "args" in node and any(arg["name"] for arg in node["args"]):
            yield "named arguments"
        if kind == "Action" and "body" in node:
            if node["self_param"]:
                yield "receiver action"
            body = node["body"]
            if body["stmts"]:
                yield "action prefix"
                if tag(body["tail"]["kind"]) == "Any":
                    yield "prefix any"
            if any("Let" in stmt for stmt in body["stmts"]):
                yield "action let"
        if "Require" in node:
            yield "require"
            cond = node["Require"]["cond"]
            if tag(cond["kind"]) == "Bool":
                yield "guard Bool"
            for part in walk(cond):
                if "op" in part:
                    yield "guard " + part["op"]
                if "Block" in part and part["Block"]["stmts"]:
                    yield "guard scope"
        if "Let" in node:
            yield "annotated let" if node["Let"]["ty"] else "plain let"
        if "RequireLet" in node:
            yield "require let"
        if "stmts" in node:
            names = [path(p["Path"]) for s in node["stmts"] if "Let" in s
                     if tag(p := s["Let"]["pattern"]["kind"]) == "Path"]
            if len(names) != len(set(names)):
                yield "rebinding"
        if form == "Any":
            choice = kind["Any"]
            yield "any " + tag(choice["body"])
            arms = choice["body"].get("Arms", [])
            if choice["binders"]:
                yield "bound any"
            elif arms and all(map(literal, arms)):
                yield "literal any"
            if any(map(literal, arms)):
                yield "literal arm"
            if arms and not all(map(literal, arms)):
                yield "nonliteral any"
        if form == "Struct":
            if kind["Struct"]["base"]:
                yield "spread"
            if any(v is None for _, v in kind["Struct"]["fields"]):
                yield "shorthand"
        if form == "Path" and isinstance(kind["Path"], list):
            yield "type " + path(kind["Path"][0])
        if form == "If" and not kind["If"]["otherwise"]:
            yield "if only"
        for key in ("type_params", "bounds", "derived", "givens", "is_spec", "laws", "trait_path"):
            if node.get(key):
                yield key
        for key in ("mode", "domain", "imports", "def", "payload"):
            if key in node:
                yield key + " " + tag(node[key])


def census(graph, inventory, models, requests):
    entry = next(f for f in graph["files"] if f["path"] == graph["entry"])
    items = entry["ast"]["items"]
    shared = [x for x in items if tag(x) not in ("Model", "Spec")]
    # Exclude settings lists from expression counts and imported definitions from local lookup.
    common = set(features(shared)) | {"item " + tag(x) for x in shared}
    for item in shared:
        if "Use" in item:
            if item["Use"]["alias"]:
                common.add("alias")
            common.update("given " + tag(g) for g in item["Use"]["givens"])
    for collection in ("Set", "Map", "Seq"):
        if common & {collection, collection + "Of", "type " + collection}:
            common.add("uses " + collection)
    methods = {i["ty"]["text"] + "::" + f["name"]["text"]: f
               for x in items if (i := x.get("Impl")) for f in i["items"]}
    methods.update((x["Fn"]["name"]["text"], x["Fn"]) for x in items if "Fn" in x)
    # A syntactic name match does not imply successful resolution or inlining.
    for name, fn in methods.items():
        if "call " + name in common or "method " + fn["name"]["text"] in common:
            common.add("uses " + fn["kind"])
    for x in items:
        if "Struct" in x and x["Struct"]["name"]["text"] == "State":
            fields = x["Struct"]["fields"]
            common.add("state record")
            if len(fields) == 1:
                ty = fields[0]["ty"]["kind"]
                common.add("one field")
                if tag(ty) == "Path" and path(ty["Path"][0]) == "Int":
                    common.add("scalar")
    defs = {(tag(x), x[tag(x)]["name"]["text"]): x[tag(x)] for x in items if tag(x) in ("Model", "Spec")}

    def entries(kind, name):
        obj = defs[kind, name]
        if obj.get("base"):
            yield from entries("Model", obj["base"]["text"])
        for e in obj["entries"]:
            if "Spec" in e:
                yield from entries("Spec", path(e["Spec"]["spec"]))
            yield e

    for row in graph["inventory"]:
        key = graph["entry"] + " " + row["model"]
        expected = inventory.pop(key)
        es = list(entries("Model", row["model"]))
        settings = {e["Set"]["key"]["text"]: e["Set"]["value"] for e in es if "Set" in e}
        used = common | {"setting " + k for k in settings} | {"entry " + tag(e) for e in es}
        if "next" in settings:
            fn = methods[path(settings["next"]["kind"]["Path"])]
            used.update("next " + f for f in features(fn) if f in
                        {"action prefix", "prefix any", "action let", "receiver action", "require"})
        if defs["Model", row["model"]]["base"]:
            used.add("extends")
        if row["fairness"]:
            used.add("fair")
            fair = settings["fairness"]
            if tag(fair["kind"]) == "Path":
                fair = methods[path(fair["kind"]["Path"])]["body"]
            used.update("fair " + k for k in features(fair) if k.startswith("call "))
        actual = set()
        for kind in ("invariant", "step_property", "refinement", "temporal"):
            for name in row[kind]:
                if kind != "refinement" and name.startswith("refines "):
                    continue
                actual.add(kind + " " + name)
                props = {kind}
                if kind in ("invariant", "step_property"):
                    props.add("safety")
                if kind == "temporal":
                    body = methods[name]["body"]
                    props.update("temp " + k for k in features(body))
                    root = body["tail"]["kind"]
                    props.add("root " + tag(root))
                    if tag(root) == "Binary":
                        props.add("outer " + root["Binary"]["op"])
                    if tag(root) == "Call":
                        props.add("outer " + path(root["Call"]["callee"]["kind"]["Path"]))
                    if tag(root) == "Within":
                        inner = root["Within"]["body"]["tail"]["kind"]
                        if tag(inner) == "Call":
                            props.add("bounded " + path(inner["Call"]["callee"]["kind"]["Path"]))
                        else:
                            props.add("bounded " + tag(inner))
                    if any(k.startswith("temp call State::") for k in props):
                        props.add("temporal helper")
                    if row["fairness"]:
                        props.add("under fairness")
                requests.update(props)
                used.update(props)
        wanted = {"refinement refines " + k.split("::refines ", 1)[1] if "::refines " in k else k
                  for k in expected["requests"]}
        assert actual == wanted, (key, actual ^ wanted)
        models.update(used)


if __name__ == "__main__":
    models, requests = Counter(), Counter()
    with open("research/translation-gaps/inventory.jsonl") as source:
        next(source)
        inventory = {row["model"]: row for row in map(json.loads, source)}
    files = sorted(p.relative_to("spock") for sub in ("examples", "specs")
                   for p in (Path("spock") / sub).rglob("*.spock"))
    data = subprocess.check_output([Path(sys.argv[1]).resolve(), "--inventory", *files], cwd="spock")
    print("models", len(inventory), "-")
    for line in data.splitlines():
        census(json.loads(line), inventory, models, requests)
    assert not inventory, list(inventory)
    for name in sorted(models):
        if name.startswith(("method ", "temp method ", "temp type ")):
            continue
        if name.startswith("type ") and name not in ("type Int", "type Bool", "type Option"):
            continue
        if not name.startswith("call ") or name in ("call steps_to", "call enabled", "call one_of"):
            print(name, models[name], requests[name] or "-")
