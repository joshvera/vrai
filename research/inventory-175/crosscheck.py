"""Experimental #175. Compare two archived Rust observations with the temporal inventory."""
import argparse
from hashlib import sha256
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / "ci"))
from props import decode, exact, expectations, records, require, unique

# Independent request and process record pins from #273 and #177.
PINS = {
    "lost_update": ("d5070db30fe098adfc493418f010610c59371b0b3c3631d2d395707c1cf6521d",
                    "evidence.json", "a3d1532aebfff21ae7b4283f0f1339f8e4f0e7b12a705f631db2d1b6179280ce"),
    "clock": ("eb13b886d09a14930352a726ebd5c9f180fff5c83c8457fb05508e98ed6d4322",
              "manifest.json", "e5bbab94daeece68b9de63d576e8aa1863bc00800d0e6f83627e790bfa45f6b2"),
}


def digest(data: bytes) -> str:
    return sha256(data).hexdigest()


def capture(pilot: str) -> dict[str, bytes]:
    directory = HERE / pilot
    names = {"request.json", "ir.json", "report.json", PINS[pilot][1]}
    exact(pilot, names, [p.name for p in directory.iterdir()])
    return {name: (directory / name).read_bytes() for name in names}


def check_ir(ir: dict, request: dict, claim: dict) -> None:
    model = ir["model"]
    require(ir["files"] == [request["entry"]] and model["name"] == request["model"],
            "IR instance")
    lo, hi = request.get("model_span") or request["declaration_span"]
    require(model["span"] == dict(file=0, lo=lo, hi=hi), "IR declaration")

    # Follow the selected IDs. A function present in the program can be unrequested.
    def function(index: int) -> dict:
        require(type(index) is int and 0 <= index < len(ir["fns"]), "IR function ID")
        fn = ir["fns"][index]
        require(sum(f["name"] == fn["name"] for f in ir["fns"]) == 1,
                f"ambiguous function {fn['name']}")
        return fn

    claims = []
    for field, kind in (("invariants", "invariant"), ("step_properties", "step_property")):
        for index in model[field]:
            fn = function(index)
            claims.append(((kind, fn["name"]), fn["body"]["span"]))
    claims.extend((("temporal", prop["name"]), prop["span"]) for prop in model["properties"])
    selected = unique(claims, "IR claims")
    key = claim["kind"], claim["name"]
    exact("IR claims", [key], selected)
    lo, hi = claim.get("request_span") or claim["body_span"]
    require(selected[key] == dict(file=0, lo=lo, hi=hi), "IR claim span")

    if claim["kind"] == "invariant":
        atoms = unique(((t["name"], t["kind"]["Atoms"]) for t in ir["types"]
                        if "Atoms" in t["kind"]), "IR atoms")
        require(atoms == request["bindings"], "IR bindings")
    else:
        # Only constants with values inside the model declaration are bindings.
        span = model["span"]
        bindings = unique(((c["name"], c["value"]["kind"]) for c in ir["consts"]
                           if span["lo"] <= c["value"]["span"]["lo"] < span["hi"]), "IR constants")
        require(bindings == {k: {"Int": v} for k, v in request["bindings"].items()}, "IR bindings")


def check_source(request: dict, claim: dict) -> str:
    entry = request["entry"]
    source = (ROOT / "spock" / entry).read_bytes()
    if claim["kind"] == "invariant":
        source_hash = request["sources"][entry]
        # Half-open byte ranges in the #273 graph, absent from its request.
        spans = [(1428, 1444)]
        lo, hi = 1511, 1532
    else:
        source_hash = request["source_sha256"]
        spans = request["binding_spans"]
        lo, hi = claim["request_span"]
    require(digest(source) == source_hash, "source drift")
    binding = digest(b"\0".join(source[a:b] for a, b in spans))
    require(binding == request["bindings_sha256"], "source bindings")
    require(claim["module"] == Path(entry).stem and source[lo:hi] == claim["name"].encode(),
            "source request")
    lo, hi = claim["body_span"]
    require(source[lo:hi] == claim["body"].encode(), "source claim")
    return binding


def crosscheck(pilot: str, files: dict[str, bytes], ledger: dict, inventory: str) -> str:
    pin, record, seal = PINS[pilot]
    require(digest(files["request.json"]) == pin, "request drift")
    request = decode(files["request.json"])
    entry, model = request["entry"], request["model"]
    if pilot == "lost_update":
        claim, = request["claims"]
        outcome, code, suffix = {"kind": "ok"}, 0, ""
        policy, aggregate, engine = "no-temporal", "unchecked:no-temporal", "unchecked:no-temporal"
        omission = "unchecked:outside temporal comparison"
        row = ("inventory", omission, omission)
        scopes, headline = "C1,C4,C5", ("omitted", "omitted", "-")
    else:
        claim = request["claim"]
        outcome, code, suffix = {"kind": "property", "name": claim["name"]}, 13, "_sha256"
        policy, aggregate, engine = "run", "open", "property " + claim["name"]
        row = ("run", "unsupported:shape", "unknown:reported violation")
        scopes, headline = "C2,C4", ("refused", "unknown", "antecedent")
    binding = check_source(request, claim)

    # Diagnose identity substitutions before the final byte checks.
    check_ir(decode(files["ir.json"]), request, claim)
    report = decode(files["report.json"])
    require((report["spec"], report["model"]) == (entry, model), "report instance")
    require(report["outcome"] == outcome, "report outcome")
    require(report["unchecked"] == [], "report unchecked")
    process = decode(files[record])
    require(digest(files["ir.json"]) == request["ir_sha256"] == process["ir" + suffix],
            "IR drift")
    require(process["request" + suffix] == pin and process["exit"] == code
            and process["stdout" + suffix] == digest(files["report.json"])
            and digest(files[record]) == seal, "process binding")

    subject = f"{entry} {model}"
    prop = f"{claim['kind']} {claim['name']}"
    selected = [key for key in ledger if key[0].split()[:2] == [entry, model]]
    exact(subject, [(subject, "model"), (subject, prop)], selected)
    settings = f"{policy} fair=0/0/0 bindings={binding}"
    require(ledger[subject, "model"] == (settings, aggregate, engine), f"{subject} model row")
    require(ledger[subject, prop] == row, f"{subject} claim disposition")

    # Select before matching the digest so a second, stale binding cannot hide.
    found = unique((((instance, name), (ids, lean, rust, gaps))
                    for ids, instance, name, lean, rust, gaps in records(inventory)
                    if instance.split()[:2] == [entry, model]), "headline")
    key = f"{subject} bindings={binding}", prop
    exact("headline", [key], found)
    require(found[key] == (scopes, *headline), f"{subject} headline disposition")
    return f"{subject} | {prop} | inventory {headline[0]}/{headline[1]} | archived Rust {outcome['kind']}"


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--experimental", action="store_true", required=True)
    parser.parse_args()
    try:
        ledger = expectations(ROOT / "ci/props_expected.txt", None)
        inventory = (ROOT / "ci/props_inventory.txt").read_text()
        observations = [crosscheck(p, capture(p), ledger, inventory) for p in PINS]
    except (OSError, ValueError, KeyError, TypeError, IndexError, RecursionError) as error:
        parser.exit(1, f"unknown: {error}\n")
    print("Experimental identity comparison only (Lean/Rust), no verdict", *observations, sep="\n")


if __name__ == "__main__":
    main()
