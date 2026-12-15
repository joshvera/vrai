"""Experimental failure analysis only. A diagnostic must never become proof evidence."""
import io
import json
import re

import gate
from gate import require

REVISION = "eb6cafb7290e8bd5f2937522d8d804f58f02bafc"
SNAPSHOT_BYTES = 1 << 20
PAIR = {"InteropVeil.toTrans.eq_def", "InteropVeil.ofTrans.eq_def"}
KINDS = {"axiomInfo", "defnInfo", "thmInfo", "opaqueInfo", "quotInfo", "inductInfo",
         "ctorInfo", "recInfo"}
# Only fixed messages can leave the service. No exception text, names or counts from logs.
MESSAGES = {
    "exact": "Exact 63 parent theorems. Inventory only, no adapter verification.",
    "pair": "Imported namespace independently confirms all 63 roots and the predicted equation pair.",
    "absent": "A missing printed root is absent from the imported kernel.",
    "non-theorem": "A missing printed root exists as a non-theorem in the imported kernel.",
    "mixed": "Missing roots include absent and non-theorem declarations.",
    "extra": "Unexpected additional parent theorem inventory.",
    "substitution": "Both missing and additional parent theorem identities.",
    "disagreement": "Imported namespace and original build rows disagree.",
    "argv": "Source-only replay refused. Actual Lake build arguments differ.",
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


class FooterError(ValueError):
    """The observer did not finish a complete, bound namespace walk."""


def observation(raw, binding, case="parent", roots=gate.OLD):
    # Keep the bounded original bytes for the evidence digest, decode one member at a time.
    require(len(raw) <= SNAPSHOT_BYTES and raw.endswith(b"\n"), "truncated or oversize stream")
    lines = io.BytesIO(raw)
    doc = json.loads(lines.readline().decode(), object_pairs_hook=unique)
    require(type(doc) is dict and set(doc) == {"case", "version", "revision", "inputs", "literals"}
            and doc["case"] == case and doc["version"] == "4.35.0"
            and doc["revision"] == REVISION and doc["inputs"] == binding,
            "foreign observer")
    literals = doc["literals"]
    require([identity(r) for r in literals] == [tuple(n.split(".")) for n in roots],
            "literal inventory")
    required = {tuple(r["query"]): r for r in literals}
    seen, visible = set(), {}
    for line in lines:
        member = json.loads(line.decode(), object_pairs_hook=unique)
        require(type(member) is dict, "invalid member")
        if "complete" in member:
            if not (set(member) == {"complete", "inputs"} and member["inputs"] == binding
                    and type(member["complete"]) is int and member["complete"] == len(seen)
                    and not lines.read(1)):
                raise FooterError("invalid snapshot end")
            break
        require(set(member) == {"kernel", "lookup", "deps"}, "member fields")
        row = member["kernel"]
        key = identity(row)
        require(row["present"] and key not in seen and
                gate.inventory_digest(row) == gate.inventory_digest(member["lookup"]),
                "ambiguous lookup")
        if key in required:
            require(required[key] == row, "literal vs fold")
        seen.add(key)
        deps = member["deps"]
        require(type(deps) is list and len(set(deps)) == len(deps)
                and set(deps) <= gate.ALLOWED, "unexpected namespace dependencies")
        if row["kind"] == "thmInfo" and not row["internal"]:
            name = row["rendered"]
            require(name not in visible and re.fullmatch(r"[\w.]+", name) and
                    key == tuple(name.split(".")), "ambiguous rendering")
            visible[name] = sorted(deps)
    else:
        raise FooterError("missing snapshot end")
    for key, row in required.items():
        require(row["present"] == (key in seen), "literal vs fold")
    require(any(visible.values()), "empty observer dependencies")
    return dict(zip(roots, literals, strict=True)), visible


def compare(build, snapshot, inputs):
    """Check captured arguments, then compare the original parser decision to a fresh import."""
    require(inputs["mode"] == "source-only" and
            inputs["argv"] == ["lake", "--no-cache", "build"], "wrong build argv")
    require(inputs["build"] == gate.digest(build), "build drift")
    binding = gate.inventory_digest(inputs)
    literals, visible = observation(snapshot, binding)
    observed = gate.inventory_digest(visible)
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


def comparison_roots(case):
    require(case in ("parent", "candidate"), "foreign subject")
    return gate.OLD + tuple(sorted(PAIR)) + (gate.NEW if case == "candidate" else ())


def comparison_fingerprint(build, case):
    """Require the exact diagnostic inventory before attempting the import."""
    roots = comparison_roots(case)
    # The parent parser already checks every row and fingerprints the entire
    # unmodified log inventory, including all rejected extras and their axioms.
    try:
        gate.reports(build, 0, "parent")
    except gate.ParentInventoryError as error:
        require(not error.missing and error.extra == set(roots) - set(gate.OLD),
                "comparison identities")
        return error.fingerprint
    else:
        raise ValueError("comparison identities")


def comparison_rows(build, snapshot, inputs, previous):
    """Corroborate a strict refusal without changing the receipt-producing parser."""
    case = inputs["case"]
    roots = comparison_roots(case)
    require((case == "parent") == (previous is None), "wrong comparison order")
    require(inputs["mode"] == "source-only" and inputs["argv"] == ["lake", "--no-cache", "build"],
            "wrong build argv")
    require(inputs["build"] == gate.digest(build), "build drift")
    require(inputs["baseline"] == gate.inventory_digest(previous), "comparison baseline drift")
    _, rows = observation(snapshot, gate.inventory_digest(inputs), case, roots)
    require(set(rows) == set(roots) and gate.inventory_digest(rows) == inputs["fingerprint"],
            "comparison fingerprint")
    if previous is not None:
        require({n: rows[n] for n in comparison_roots("parent")} == previous,
                "shared dependencies changed")
    return rows
