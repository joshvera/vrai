"""Experimental failure analysis only. A diagnostic must never become proof evidence."""
import json
import re

import gate
from gate import require

REVISION = "eb6cafb7290e8bd5f2937522d8d804f58f02bafc"
PAIR = {"InteropVeil.toTrans.eq_def", "InteropVeil.ofTrans.eq_def"}
KINDS = {"axiomInfo", "defnInfo", "thmInfo", "opaqueInfo", "quotInfo", "inductInfo",
         "ctorInfo", "recInfo"}
# Only fixed messages can leave the service. No exception text, names or counts from logs.
MESSAGES = {
    "exact": "Exact 63 parent theorems. Inventory only, no adapter verification.",
    "pair": "Expected 63 parent theorems, observed 65 with the predicted equation pair.",
    "absent": "A missing printed root is absent from the imported kernel.",
    "non-theorem": "A missing printed root exists as a non-theorem in the imported kernel.",
    "mixed": "Missing roots include absent and non-theorem declarations.",
    "extra": "Unexpected additional parent theorem inventory.",
    "substitution": "Both missing and additional parent theorem identities.",
    "disagreement": "Imported namespace and original build rows disagree.",
    "argv": "Source-only replay refused. Actual Lake build arguments differ.",
    "invalid": "Inventory replay inconclusive. Check prerequisites and private evidence.",
}


def unique(items):
    require(len(dict(items)) == len(items), "duplicate observation field")
    return dict(items)


def identity(row):
    require(set(row) == {"query", "found", "kind", "present", "internal", "rendered"},
            "declaration fields")
    q = row["query"]
    require(type(q) is list and q and q[0] == "InteropVeil" and
            all(type(x) is str or (type(x) is int and x >= 0) for x in q),
            "structural identity")
    require(type(row["rendered"]) is str and type(row["internal"]) is bool, "name fields")
    if row["present"] is True:
        require(gate.inventory_digest(q) == gate.inventory_digest(row["found"])
                and row["kind"] in KINDS, "lookup mismatch")
    else:
        require(row["present"] is False and row["found"] is None and row["kind"] is None,
                "malformed absence")
    return tuple(q)


def observation(raw, binding):
    doc = json.loads(raw.decode(), object_pairs_hook=unique)
    require(set(doc) == {"case", "version", "revision", "inputs", "literals", "members"}
            and doc["case"] == "parent" and doc["version"] == "4.35.0"
            and doc["revision"] == REVISION and doc["inputs"] == binding,
            "foreign observer")
    literals = doc["literals"]
    require([identity(r) for r in literals] == [tuple(n.split(".")) for n in gate.OLD],
            "literal inventory")
    seen, visible = {}, {}
    for member in doc["members"]:
        require(set(member) == {"kernel", "lookup", "deps"}, "member fields")
        row = member["kernel"]
        key = identity(row)
        require(row["present"] and key not in seen and
                gate.inventory_digest(row) == gate.inventory_digest(member["lookup"]),
                "ambiguous lookup")
        seen[key] = row
        deps = member["deps"]
        require(type(deps) is list and len(set(deps)) == len(deps)
                and set(deps) <= gate.ALLOWED, "unexpected namespace dependencies")
        if row["kind"] == "thmInfo" and not row["internal"]:
            name = row["rendered"]
            require(name not in visible and re.fullmatch(r"[\w.]+", name) and
                    key == tuple(name.split(".")), "ambiguous rendering")
            visible[name] = sorted(deps)
    for row in literals:
        key = tuple(row["query"])
        require(seen.get(key) == row if row["present"] else key not in seen, "literal vs fold")
    require(any(visible.values()), "empty observer dependencies")
    return dict(zip(gate.OLD, literals, strict=True)), gate.inventory_digest(visible)


def compare(build, snapshot, inputs):
    """Check captured arguments, then compare the original parser decision to a fresh import."""
    require(inputs["mode"] == "source-only" and
            inputs["argv"] == ["lake", "--no-cache", "build"], "wrong build argv")
    require(inputs["build"] == gate.digest(build), "build drift")
    binding = gate.inventory_digest(inputs)
    literals, observed = observation(snapshot, binding)
    try:
        parsed = gate.reports(build, 0, "parent")
    except gate.ParentInventoryError as failure:
        if failure.fingerprint != observed:
            return "disagreement"
        if failure.missing and failure.extra:
            return "substitution"
        if failure.extra:
            return "pair" if failure.extra == PAIR else "extra"
        absent = {n for n in failure.missing if not literals[n]["present"]}
        wrong = {n for n in failure.missing if literals[n]["present"]
                 and literals[n]["kind"] != "thmInfo"}
        if absent | wrong != failure.missing:
            return "disagreement"
        if absent and wrong:
            return "mixed"
        return "absent" if absent else "non-theorem"
    return "exact" if gate.inventory_digest(parsed) == observed else "disagreement"
