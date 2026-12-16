#!/usr/bin/env python3
"""spock's two backends, machine code and the VM (`SPOCK_VM=1`), against each other and the
Lean evaluator, on the walk dumps of tools/spock/walk_dump.rs or sym_walk_dump.rs.

usage: backenddiff.py BASE_DIR OTHER_DIR WORK_DIR [--again DIR] [--ir DIR]
                      [--lean EXE [--lean-timeout S]] [--known FILE]
                      [--min-compared N] [--max-refused N] [--expect-constrained MODEL]... [--planted N]

BASE_DIR holds the machine code's walks, which walkdiff.py (or symdiff.py) diffs against Lean;
OTHER_DIR the VM's, from the same seeds. The claim checked is that the two backends write the
same document for every model, so that the VM is diffed against Lean as fully as the machine
code is. Held to Diffo's standard (docs/diffo.md):

  exact      the documents are compared as written, lists and sets in their order; only the
             timing field `ms` is dropped. No tolerance, no normalisation.
  cells      every model is one cell: `same`, `differ`, `missing` (a dump has a model the other
             lacks, or the census --ir has a model neither dump has), or `refused` (the engine
             refused every walk, or the run erred before the first: the documents still must
             be equal, but no state was compared). Only `same` counts as compared; a refused
             model is counted, never agreement.
  floors     fewer than --min-compared compared models, or more than --max-refused refused
             ones, fails: a run that dumped little, or a corpus whose new models are all
             refused, does not pass on what is left.
  constrained  --expect-constrained MODEL requires that exact refusal on both backends.
             These named controls count separately from --max-refused and never as agreement.
  again      --again DIR, the VM's dump repeated in a fresh process: it must equal OTHER_DIR
             exactly (determinism), or the backend diff means nothing.
  known      --known FILE lists `model reason` lines of expected `differ` cells; an entry that
             no longer differs fails too, so the list can't go stale.
  attribute  with --lean EXE (walkdiff.py's spockwalk) and --ir, each `differ` model is diffed
             against Lean on both backends' walks, and the report says which side Lean agrees
             with.
  planted    --planted N: N models get each seeded change in a copy of the VM's document
             (a state value, a set reversed, a step dropped, an offered count, a probe answer,
             the stop reason); every one must be a `differ`. With --lean, the changed state
             value must also be attributed to the VM by Lean on some model.

Writes WORK_DIR/summary.json; exits 1 on any `differ` outside --known, any `missing`, a stale
--known entry, a determinism mismatch, a floor, or a planted change that passes."""
import argparse, collections, copy, json, os, random, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from walkdiff import diff_model  # noqa: E402

def load(path):
    doc = json.load(open(path))
    doc.pop("ms", None)
    return doc

def first_difference(a, b, path="$"):
    """The JSON path of the first place two documents differ, or None."""
    if type(a) is not type(b):
        return path
    if isinstance(a, dict):
        for k in sorted(set(a) | set(b)):
            if k not in a or k not in b:
                return f"{path}.{k}"
            d = first_difference(a[k], b[k], f"{path}.{k}")
            if d:
                return d
        return None
    if isinstance(a, list):
        for i, (x, y) in enumerate(zip(a, b)):
            d = first_difference(x, y, f"{path}[{i}]")
            if d:
                return d
        return f"{path}[{min(len(a), len(b))}]" if len(a) != len(b) else None
    return None if a == b else path

def refused(doc):
    """Why the engine walked nothing: the kind of every walk's refusal, or `run_error` for a run
    that erred before any walk (the error itself is still compared exactly)."""
    walks = doc.get("walks", [])
    if not walks:
        return "run_error" if isinstance(doc.get("run_outcome"), dict) and "Error" in doc["run_outcome"] else "no_walks"
    kinds = {w.get("refused") for w in walks}
    return kinds.pop() if len(kinds) == 1 and None not in kinds else None

def models(d):
    return {f[:-5] for f in os.listdir(d) if f.endswith(".json")}

def compare(base, other):
    """A cell for two documents of one model."""
    d = first_difference(base, other)
    if d:
        return {"class": "differ", "at": d}
    r = refused(base)
    return {"class": "refused", "refused": r} if r else {"class": "same"}

# Seeded changes to a copy of a document: each returns False where the document has no place
# for it. The exact compare must report every one.
def walks_with_states(doc, n):
    return [w for w in doc["walks"] if len(w["states"]) >= n]

def value_nodes(v):
    """Visit tagged Value objects, never the record payload of a scalar."""
    if isinstance(v, list):
        for item in v:
            yield from value_nodes(item)
    elif isinstance(v, dict):
        (k, x), = v.items()
        yield v, k
        if k in ("Struct", "Ctor", "Tuple", "Seq", "Set", "Map"):
            yield from value_nodes(x)
        elif k not in ("Bool", "Int", "Atom", "BitVec", "Float", "Rational", "Char", "String"):
            raise ValueError(f"unknown walk value {k}")

def first_scalar(v):
    """The first Bool or Int inside a value, as (container, key)."""
    return next(((obj, k) for obj, k in value_nodes(v) if k in ("Bool", "Int")), None)

def plant_value(doc):
    for w in walks_with_states(doc, 2):
        r = first_scalar(w["states"][-1]["fields"])
        if r:
            v, k = r
            v[k] = (not v[k]) if k == "Bool" else v[k] + 1
            return True
    return False

def plant_set_order(doc):
    for walk in doc["walks"]:
        for state in walk["states"]:
            for obj, k in value_nodes(state["fields"]):
                if k == "Set" and len(obj[k]) >= 2 and obj[k] != obj[k][::-1]:
                    obj[k].reverse()
                    return True
    return False

def plant_drop_step(doc):
    for w in walks_with_states(doc, 2):
        w["states"].pop()
        return True
    return False

def plant_offered(doc):
    for w in doc["walks"]:
        for o in w.get("offered", []):
            if o:
                o[0][1] += 1
                return True
    return False

def plant_probe(doc):
    for w in doc["walks"]:
        for at in (w.get("probe") or {}).get("at", []):
            for i in at.get("helpers", []):
                if isinstance(i.get("enabled"), bool):
                    i["enabled"] = not i["enabled"]
                    return True
    return False

def plant_stopped(doc):
    for w in doc["walks"]:
        if "stopped" in w:
            w["stopped"] = "planted"
            return True
    return False

PLANTS = {"value": plant_value, "set_order": plant_set_order, "drop_step": plant_drop_step,
          "offered": plant_offered, "probe": plant_probe, "stopped": plant_stopped}

def attribute(a, name, other_file, base_file):
    """Lean's classes for the two backends' walks of one model."""
    ir = os.path.join(a.ir, name + ".json")
    out = {}
    for side, f in (("base", base_file), ("other", other_file)):
        work = os.path.join(a.work, "attribute", side)
        os.makedirs(work, exist_ok=True)
        out[side] = diff_model(a.lean, ir, f, work, a.lean_timeout)["class"]
    return out

def planted(a, names, failures):
    rng = random.Random(0)
    caught, missed, attributed = collections.Counter(), collections.Counter(), 0
    pool = sorted(n for n in names if refused(load(os.path.join(a.base, n + ".json"))) is None)
    for name in rng.sample(pool, min(a.planted, len(pool))):
        doc = load(os.path.join(a.other, name + ".json"))
        base = load(os.path.join(a.base, name + ".json"))
        for kind, plant in PLANTS.items():
            bad = copy.deepcopy(doc)
            if not plant(bad):
                continue
            if compare(base, bad)["class"] == "differ":
                caught[kind] += 1
            else:
                missed[kind] += 1
            if kind == "value" and a.lean and a.ir:
                path = os.path.join(a.work, "planted", name + ".json")
                os.makedirs(os.path.dirname(path), exist_ok=True)
                json.dump(bad, open(path, "w"))
                who = attribute(a, name, path, os.path.join(a.base, name + ".json"))
                attributed += who == {"base": "agree", "other": "disagree"}
    print(f"PLANTED caught {dict(caught)} missed {dict(missed)}"
          + (f"; Lean blamed the VM for {attributed} changed values" if a.lean else ""))
    if missed:
        failures.append(f"planted changes passed: {dict(missed)}")
    if not caught:
        failures.append("no planted change applied")
    if a.lean and a.ir and attributed == 0:
        failures.append("Lean blamed no planted state value on the VM")
    return {"caught": dict(caught), "missed": dict(missed), "attributed": attributed}

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("base"); ap.add_argument("other"); ap.add_argument("work")
    ap.add_argument("--again", help="the OTHER dump repeated in a fresh process")
    ap.add_argument("--ir", help="the census: every model in it must be in both dumps")
    ap.add_argument("--lean", help="spockwalk: attribute each differing model")
    ap.add_argument("--lean-timeout", type=float, default=120)
    ap.add_argument("--known", help="`model reason` lines of expected differences")
    ap.add_argument("--min-compared", type=int, default=1)
    ap.add_argument("--max-refused", type=int, default=None)
    ap.add_argument("--expect-constrained", action="append", default=[], metavar="MODEL")
    ap.add_argument("--planted", type=int, default=0)
    a = ap.parse_args()
    os.makedirs(a.work, exist_ok=True)
    failures = []
    known = {}
    if a.known:
        for line in open(a.known):
            line = line.split("#", 1)[0].strip()
            if line:
                model, _, why = line.partition(" ")
                known[model] = why.strip()

    base, other = models(a.base), models(a.other)
    census = models(a.ir) if a.ir else set()
    every = base | other | census
    cells = {}
    for name in sorted(every):
        if name not in base or name not in other:
            cells[name] = {"class": "missing", "base": name in base, "other": name in other}
            continue
        cells[name] = compare(load(os.path.join(a.base, name + ".json")),
                              load(os.path.join(a.other, name + ".json")))
        if cells[name]["class"] == "differ" and a.lean and a.ir:
            cells[name]["lean"] = attribute(a, name, os.path.join(a.other, name + ".json"),
                                            os.path.join(a.base, name + ".json"))

    again = {}
    if a.again:
        for name in sorted(other | models(a.again)):
            p, q = os.path.join(a.other, name + ".json"), os.path.join(a.again, name + ".json")
            if not (os.path.exists(p) and os.path.exists(q)):
                again[name] = "missing"
            else:
                d = first_difference(load(p), load(q))
                if d:
                    again[name] = d
        for name, at in again.items():
            print(f"NONDETERMINISTIC {name}: the VM's repeated dump differs at {at}")
        if again:
            failures.append(f"{len(again)} models differ between two VM runs")

    classes = collections.Counter(c["class"] for c in cells.values())
    refusals = collections.Counter(c["refused"] for c in cells.values() if c["class"] == "refused")
    for name, c in cells.items():
        if c["class"] in ("same", "refused"):
            continue
        tag = "KNOWN " if name in known and c["class"] == "differ" else ""
        print(f"{tag}{c['class'].upper()} {name} {json.dumps({k: v for k, v in c.items() if k != 'class'})}")
        if c["class"] == "missing":
            failures.append(f"{name} missing from a dump")
        elif name not in known:
            failures.append(f"{name} differs between the backends")
    for name in known:
        if cells.get(name, {}).get("class") != "differ":
            failures.append(f"known entry {name} no longer differs: take it off {a.known}")

    print(f"TOTAL {dict(classes)}; refused by kind {dict(refusals)}")
    if classes["same"] < a.min_compared:
        failures.append(f"{classes['same']} models compared, fewer than the floor {a.min_compared}")
    remaining = classes["refused"]
    for name in sorted(set(a.expect_constrained)):
        if cells.get(name) != {"class": "refused", "refused": "constraints"}:
            failures.append(f"{name} expected matching constraints refusals on both backends")
        else:
            remaining -= 1
    if a.max_refused is not None and remaining > a.max_refused:
        failures.append(f"{remaining} other models refused, more than the ceiling {a.max_refused}")

    plants = planted(a, base & other, failures) if a.planted else None
    json.dump({"cells": cells, "classes": dict(classes), "refused": dict(refusals),
               "again": again, "planted": plants, "failures": failures},
              open(os.path.join(a.work, "summary.json"), "w"), indent=1)
    for f in failures:
        print("FAIL", f)
    sys.exit(1 if failures else 0)

if __name__ == "__main__":
    main()
