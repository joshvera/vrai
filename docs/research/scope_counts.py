"""Run just scope-counts PATH_TO_surface_ast_dump from the repo.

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


def census(graph, inventory, requests):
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
        yield key, used


# Map the nonempty, unproved #248 rows to census keys in column order.
# Keep grouped constructs separate. The ledger supplies the statuses.
FEATURES = {
    "Model extension": ("extends",),
    "Shorthand record fields": ("shorthand",),
    "Record update with spread": ("spread",),
    "`use` path, alias, glob, selection list": ("imports Path", "alias", "imports Glob", "imports List"),
    "Import bindings for types, constants": ("given Type", "given Const"),
    "Constant declaration, model constant binding": ("item Const", "entry Const"),
    "Type alias": ("def Alias",),
    "Atom type, model atom assignment": ("def Atoms", "entry Atoms"),
    "Positional, named constructor payloads": ("payload Positional", "payload Named"),
    "Effect declarations, implementations, `any Trait`": ("item Trait", "trait_path", "AnyTrait"),
    "Model type or handler binding": ("entry Type",),
    "Disjunction, implication in guard": ("guard Or", "guard Implies"),
    "`require let`": ("require let",),
    "`any` with a nonliteral arm": ("nonliteral any",),
    "`any` with binders, block body": ("bound any", "any Block"),
    "`one_of` action binding": ("call one_of",),
    "Random selection": ("Random",),
    "Action call by declared name": ("uses Action",),
    "Pure helper or inline call by declared name": ("uses Fn",),
    "`enabled`, `steps_to`": ("call enabled", "call steps_to"),
    "Bit-vector literal": ("BitVec",),
    "Multiplication, division, remainder": ("Mul", "Div", "Rem"),
    "Inequality, ≤, >, ≥": ("Ne", "Le", "Gt", "Ge"),
    "Disjunction, implication": ("Or", "Implies"),
    "Call, method call": ("Call", "Method"),
    "Closure": ("Closure",),
    "`if`, without `else`": ("If", "if only"),
    "`match`": ("Match",),
    "Wildcard pattern": ("pattern Wild",),
    "Integer, Boolean, bit-vector patterns": ("pattern Int", "pattern Bool", "pattern BitVec"),
    "Positional, named, tuple, alternative patterns": (
        "pattern Positional", "pattern Named", "pattern Tuple", "pattern Or"),
    "Tuples, component projection": ("Tuple", "Component"),
    "`Option` type": ("type Option",),
    "Sets, literal, comprehension": ("uses Set", "Set", "SetOf"),
    "Maps, literal, comprehension": ("uses Map", "Map", "MapOf"),
    "Sequences, literal, comprehension": ("uses Seq", "Seq", "SeqOf"),
    "Filtered comprehension": ("filtered",),
    "Indexing, concatenation": ("Index", "Concat"),
    "Membership, union, intersection": ("In", "Union", "Intersect"),
    "Exclusive, inclusive ranges": ("exclusive", "inclusive"),
    "Quantifiers, `all`, `exists`, `choose`, `sum`": ("Quant", "All", "Exists", "Choose", "Sum"),
    "Type, membership binder domains": ("domain Type", "domain In"),
    "**Settings and properties** · assumptions": ("setting assumptions",),
    "Step constraints": ("setting step_constraints",),
    "Terminal predicate": ("setting terminal",),
    "Symmetry, view": ("setting symmetry", "setting view"),
    "Inductive settings, rankings": ("setting inductive", "setting rankings"),
    "Hidden, log settings": ("setting hidden", "setting log"),
    "Expected outcome": ("setting expect",),
    "Step properties": ("step_property",),
    "Refinements": ("refinement",),
    "Fairness assumptions": ("fair",),
    "Weak, strong fairness in settings": ("fair call weakly_fair", "fair call strongly_fair"),
    "**Temporal requests** · all": ("temporal",),
    "Requests under declared fairness": ("under fairness",),
    "Outer call, quantifier, binary connective": ("root Call", "root Quant", "root Binary"),
    "Outer closure, fairness list, `within`": ("root Closure", "root Seq", "root Within"),
    "Outer conjunction, implication": ("outer And", "outer Implies"),
    "Outer `always`, `eventually`, `leads_to`": ("outer always", "outer eventually", "outer leads_to"),
    "Outer `possibly`, `possibly_fair`, `potentially_always`": (
        "outer possibly", "outer possibly_fair", "outer potentially_always"),
    "Outer `always_branch`, `inevitably`": ("outer always_branch", "outer inevitably"),
    "Outer `almost_surely`, `positively_all`, `positively_exists`": (
        "outer almost_surely", "outer positively_all", "outer positively_exists"),
    "`within` (all source bodies, then requested)": ("Within", "temp Within"),
    "Bounded `leads_to`, `possibly`, `possibly_fair`, binary formula": (
        "bounded leads_to", "bounded possibly", "bounded possibly_fair", "bounded Binary"),
    "`enabled`, `steps_to` in requests": ("temp call enabled", "temp call steps_to"),
    "Weak, strong fairness as properties": ("temp call weakly_fair", "temp call strongly_fair"),
    "`all`, `exists` in requests": ("temp All", "temp Exists"),
    "Negation, conjunction in requests": ("temp Not", "temp And"),
    "Disjunction, implication in requests": ("temp Or", "temp Implies"),
    "Closures, qualified temporal helper calls": ("temp Closure", "temporal helper"),
    **{f"`{op}`": ("temp call " + op,) for op in (
        "always", "eventually", "leads_to", "once", "historically", "prev_distinct", "since",
        "possibly", "possibly_fair", "possibly_next", "always_branch", "inevitably",
        "potentially_always", "almost_surely", "positively_all", "positively_exists")},
}


def coverage(ledger: str, by_model: dict[str, set[str]]) -> None:
    """A surviving model still needs the premises of every applicable theorem."""
    unproved, opened = set(), set()
    blockers = Counter()
    table = ledger.split("| Surface construct or property |", 1)[1].split("\n\n", 1)[0]
    for line in table.splitlines()[2:]:
        key, claim, _, _, corpus = (s.strip() for s in line.strip("|").split("|"))
        if claim.startswith("[proved]"):
            continue
        if not claim.startswith(("[open]", "[in progress]")):
            raise ValueError(f"{key}: unknown #248 status {claim}")
        counts = [int(part.split()[0]) for part in corpus.split(",")]
        if not any(counts):
            continue
        for name, expected in zip(FEATURES[key], counts, strict=True):
            users = {model for model, used in by_model.items() if name in used}
            if len(users) != expected:
                raise ValueError(f"{key}: {name} has {len(users)} models, expected {expected}")
            blockers[name] = len(users)
            unproved.update(users)
            if claim.startswith("[open]"):
                opened.update(users)

    for label, excluded in (("proved", unproved), ("proved or in progress", opened)):
        remaining = by_model.keys() - excluded
        print(f"#248 {label} candidates: {len(remaining)}/{len(by_model)}")
        for model in sorted(remaining):
            print("check premises:", model)
    for name, count in blockers.most_common(5):
        print(f"#248 blocker: {name} {count}")


if __name__ == "__main__":
    models, requests = Counter(), Counter()
    with open("research/translation-gaps/inventory.jsonl") as source:
        next(source)
        inventory = {row["model"]: row for row in map(json.loads, source)}
    files = sorted(p.relative_to("spock") for sub in ("examples", "specs")
                   for p in (Path("spock") / sub).rglob("*.spock"))
    data = subprocess.check_output([Path(sys.argv[1]).resolve(), "--inventory", *files], cwd="spock")
    print("models", len(inventory), "-")
    by_model = {}
    for line in data.splitlines():
        for key, used in census(json.loads(line), inventory, requests):
            by_model[key] = used
            models.update(used)
    assert not inventory, list(inventory)
    for name in sorted(models):
        if name.startswith(("method ", "temp method ", "temp type ")):
            continue
        if name.startswith("type ") and name not in ("type Int", "type Bool", "type Option"):
            continue
        if not name.startswith("call ") or name in ("call steps_to", "call enabled", "call one_of"):
            print(name, models[name], requests[name] or "-")
    coverage(Path(__file__).with_name("scope-ledger.md").read_text(), by_model)
