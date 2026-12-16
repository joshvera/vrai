"""Classify required #248 extensions by capability, using the recording
checker's effective entries and source references. Costs count capabilities,
not lines of Lean. This inventory cannot establish proof coverage."""

import json
import sys
from collections import Counter
from pathlib import Path
from scope_counts import path, tag, walk


def name(x: dict) -> str:
    return x["name"]["text"]


def span(x: dict) -> tuple[int, int]:
    return x["span"]["lo"], x["span"]["hi"]


def kind(x: dict) -> str:
    return tag(x["kind"])


def required(g: dict, row: dict, model: dict) -> dict:
    items = g["files"][0]["ast"]["items"]
    missing = set()
    detail = set()
    syntax = set()

    def need(group, why=""):
        missing.add(
            group + "/" + why
            if group
            in {
                "operators",
                "collection expressions",
                "builtin methods",
                "collection fields",
            }
            else group
        )
        if why:
            detail.add(group + "/" + why)

    if len(g["files"]) > 1:
        need("files")
    if len(g["models"]) > 1:
        need("models")
    if model["base"]:
        need("inheritance")
    specs = sum("Spec" in x for x in items)
    if specs > 1:
        need("specs")
    if "spec" not in row["keys"]:
        need("inline" if row["state"] else "stateless")
    if row["effects"]:
        need("effects")
    if row["wants"] or row["opaque"]:
        need("typed context")

    records = [x["Struct"] for x in items if "Struct" in x]
    state = next((r for r in records if name(r) == row["state"]), None)
    if len(records) > 1:
        need("extra records")
    if state:
        variants = {
            name(t)
            for x in items
            if (t := x.get("Type"))
            and "Variant" in t["def"]
            and all(c["payload"] == "None" for c in t["def"]["Variant"])
        }
        for f in state["fields"]:
            ty = f["ty"]
            k = path(ty["kind"]["Path"][0]) if kind(ty) == "Path" else kind(ty)
            if k in {"Int", "Bool"} or k in variants:
                if k != "Int" or name(f) != "n" or len(state["fields"]) != 1:
                    need("mixed layout", k if k in {"Int", "Bool"} else "tag")
            elif k in {"Range", "Nat"}:
                need("bounds", k)
            elif k in {"Set", "Map", "Seq"}:
                need("collection fields", k)
            else:
                need("other field types", k)
    elif row["state"]:
        need("external layout")
    settings = {}
    for entry in row["entries"]:
        if "Set" not in entry:
            need(tag(entry))
        else:
            x = entry["Set"]
            settings[x["key"]["text"]] = x["value"]
    for k in settings.keys() - {
        "init",
        "next",
        "constraints",
        "invariants",
        "deadlock",
    }:
        need(k)
    if state:
        for k in ("constraints", "invariants"):
            v = settings.get(k)
            count = 0 if v is None else len(v["kind"]["Seq"]) if kind(v) == "Seq" else 1
            if count != 1:
                need("predicate lists", f"{k}={count}")
        if "deadlock" in settings and settings["deadlock"]["kind"] != {"Bool": True}:
            need("deadlock off")

    # Traverse the declarations the checker resolved, including calls from
    # effective requests. Avoid counting unused helper bodies or siblings.
    files = {f["path"]: f["ast"]["items"] for f in g["files"]}
    by_span = {}
    for u, p in enumerate(row["units"]):
        for x in files[p]:
            fs = [x["Fn"]] if "Fn" in x else x.get("Impl", {}).get("items", [])
            for fn in fs:
                by_span[u, *span(fn)] = fn
    decls = {key: (u, by_span.get((u, a, b))) for key, (u, (a, b)) in row["decls"]}
    refs = {(u, a, b): key for u, (a, (b, key)) in row["refs"]}
    seen = set()
    active = set()

    def resolve(x, u):
        ref = refs.get((u, *span(x)))
        # Some metadata paths are read by name instead of recorded at a span.
        if not ref and "segments" in x:
            direct = path(x)
            if direct in decls:
                ref = direct
        return ref

    def visit(key, role):
        if key in active:
            need("recursion")
            return
        if (key, role) in seen:
            return
        seen.add((key, role))
        u, fn = decls.get(key, (0, None))
        if not fn:
            raise ValueError(f"{row['key']}: no declaration for {key}")
        if u:
            need("imported call")
        active.add(key)
        body = fn["body"]
        k = kind(body["tail"])
        if role in {"init", "next", "constraints", "invariants"} and (
            fn["params"]
            or (fn["self_param"] or {}).get("mode")
            != (None if role == "init" else "Move")
        ):
            need("entry parameters", role)
        if role in {"init", "next", "constraints", "invariants"} and body["stmts"]:
            need("entry statements", role)
        if role == "init":
            if k != "Struct":
                need("initial actions", k)
            elif any(
                v is None or kind(v) != "Int"
                for _, v in body["tail"]["kind"]["Struct"]["fields"]
            ):
                need("initial values")
        if role == "next" and k == "Struct":
            need("record step")
        if role == "call":
            if fn["kind"] == "Action":
                need("general action calls")
            else:
                need("pure calls")

        def trace(x):
            if isinstance(x, list):
                for y in x:
                    trace(y)
            elif isinstance(x, dict):
                if "span" in x and (ref := resolve(x, u)):
                    visit(ref, "call")
                form = tag(x.get("kind"))
                if isinstance(form, str):
                    syntax.add(form)
                    if form in {
                        "If",
                        "Match",
                        "Quant",
                        "Random",
                        "Closure",
                        "Within",
                        "BitVec",
                        "AnyTrait",
                    }:
                        need(form)
                    elif form in {
                        "Set",
                        "Map",
                        "Seq",
                        "MapOf",
                        "SeqOf",
                        "Index",
                        "Tuple",
                        "Component",
                    }:
                        need("collection expressions", form)
                    elif form == "Struct":
                        t = x["kind"][form]
                        if t["base"]:
                            need("spread")
                        if any(v is None for _, v in t["fields"]):
                            need("shorthand")
                    elif form == "Any":
                        choice = x["kind"]["Any"]
                        binders = choice["binders"]
                        if binders and (
                            len(binders) != 1
                            or "Block" not in choice["body"]
                            or kind(binders[0]["domain"].get("In", {"kind": "other"}))
                            != "Range"
                        ):
                            need("other binders")
                    elif form in {"Method", "Call"}:
                        callee = x["kind"][form]
                        if (
                            form == "Method"
                            and (u, *span(callee["method"])) not in refs
                        ):
                            need("builtin methods", callee["method"]["text"])
                    elif form == "SetOf":
                        need("collection expressions", form)
                if "op" in x and x["op"] not in {
                    "Eq",
                    "Add",
                    "Sub",
                    "Not",
                    "And",
                    "Lt",
                    "Neg",
                }:
                    need("operators", x["op"])
                if "RequireLet" in x:
                    need("require let")
                for y in x.values():
                    trace(y)

        receivers = {id(y.get(z)) for y in walk(body) for z in ("base", "receiver")}
        if fn["kind"] == "Action" and any(
            x.get("kind") == "SelfValue" and id(x) not in receivers for x in walk(body)
        ):
            need("self return")
        trace(body)
        active.remove(key)

    for k, v in settings.items():
        u = row["unit"] if k in {"init", "next", "fairness"} else 0
        for x in walk(v):
            if "span" in x and (ref := resolve(x, u)):
                visit(ref, k)
        # A missing resolution must never shrink an apparent bundle.
        if k in {
            "init",
            "next",
            "constraints",
            "invariants",
            "assumptions",
            "step_properties",
            "step_constraints",
            "properties",
        }:
            for item in v["kind"]["Seq"] if kind(v) == "Seq" else [v]:
                if (
                    kind(item) == "Path"
                    and (resolve(item["kind"]["Path"], u), k) not in seen
                ):
                    raise ValueError(f"{row['key']}: unvisited {k} reference")
    if not seen:
        raise ValueError(f"{row['key']}: no reachable declarations")
    # Conservative filter for the new (two-action) plan. Every survivor
    # needs an independent graph and checker witness in the Lean controls.
    candidate = bool(
        state
        and not model["base"]
        and [tag(e) for e in row["entries"]] == ["Set"] * len(row["entries"])
        and [e["Set"]["key"]["text"] for e in row["entries"]]
        in (["init", "next"], ["init", "next", "deadlock"])
        and not missing.intersection(
            {
                "bounds",
                "other field types",
                "collection fields/Map",
                "collection fields/Seq",
                "collection fields/Set",
            }
        )
    )
    return dict(
        model=row["key"],
        extensions=sorted(missing),
        details=sorted(detail),
        ignored=row["ignored"],
        functions=sorted({k for k, _ in seen}),
        syntax=sorted(syntax),
        keys=row["keys"],
        candidate=candidate,
        structural=row["structural"],
        property_errors=row["propErrs"],
    )


def rank(rows: list[dict], limit: int):
    """An optimal bundle can discard every feature no unlocked model needs.
    Enumerate only unions of whole requirement sets up to the stated cost.
    """
    counts = Counter(frozenset(r["extensions"]) for r in rows if not r["ignored"])
    frontier = {frozenset()}
    for need in sorted(counts, key=lambda c: (len(c), sorted(c))):
        if len(need) <= limit:
            frontier.update(
                [combo | need for combo in frontier if len(combo | need) <= limit]
            )
    best = {}
    for combo in sorted(frontier, key=lambda c: (len(c), sorted(c))):
        n = sum(size for req, size in counts.items() if req <= combo)
        if n > best.get(len(combo), (0,))[0]:
            best[len(combo)] = (n, combo)
    maximum = 0
    for cost, (n, combo) in sorted(best.items()):
        if n > maximum:
            yield (
                cost,
                n,
                sorted(combo),
                [
                    r["model"]
                    for r in rows
                    if not r["ignored"] and combo.issuperset(r["extensions"])
                ],
            )
            maximum = n


def unique(rows, key):
    by_key = {}
    for row in rows:
        name = row[key]
        if name in by_key:
            raise ValueError(f"duplicate {name}")
        by_key[name] = row
    return by_key


def census(graphs: Path, observations: Path, inventory: Path) -> list[dict]:
    expected = set(
        unique(map(json.loads, inventory.read_text().splitlines()[1:]), "model")
    )
    checked = unique(map(json.loads, observations.read_text().splitlines()), "key")
    if len(expected) != 264 or expected != set(checked):
        raise ValueError(
            f"inventory mismatch: {expected.symmetric_difference(checked.keys())}"
        )
    rows = []
    for line in graphs.read_text().splitlines():
        g = json.loads(line)
        for item in g["files"][0]["ast"]["items"]:
            if "Model" in item:
                model = item["Model"]
                key = g["entry"] + " " + name(model)
                rows.append(required(g, checked.pop(key), model))
    if checked:
        raise ValueError(f"missing model declarations: {sorted(checked)}")
    return sorted(rows, key=lambda r: r["model"])


def main(graphs: Path, observations: Path, inventory: Path, output: Path) -> None:
    rows = census(graphs, observations, inventory)
    output.write_text("".join(json.dumps(r, sort_keys=True) + "\n" for r in rows))
    candidates = [r["model"] for r in rows if r["candidate"]]
    if candidates != ["specs/fair_recovery.spock plant"]:
        raise ValueError(f"inspect every two-action candidate: {candidates}")
    print(
        f"{len(rows)} models, {sum(bool(r['ignored']) for r in rows)} with ignored settings"
    )
    print("Structural", Counter(k for r in rows for k in r["structural"]))
    print("Overlapping refusals", Counter(k for r in rows for k in r["extensions"]))
    for cost, count, features, models in rank(rows, 19):
        print(cost, count, features, models)
    print("Smallest stateful bundles")
    stateful = [
        r for r in rows if not r["ignored"] and "stateless" not in r["extensions"]
    ]
    size = min(len(r["extensions"]) for r in stateful)
    for r in stateful:
        if len(r["extensions"]) == size:
            print(size, r["model"], r["extensions"])


if __name__ == "__main__":
    main(*map(Path, sys.argv[1:]))
