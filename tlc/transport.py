#!/usr/bin/env python3
"""Spock's own ranking on TLC's World (F0016, the Spock/TLC differential).

usage: transport.py TLC_CERT.json SPOCK_CERT.json SPOCK_WORLD.json BIJECTION.json OUT.json

TLC_CERT is emit.py's certificate on TLC's World; SPOCK_CERT is what `spock check
--certificate` wrote (its `q` and `levels`, by `cert.rs`); SPOCK_WORLD is `spockworld`'s
World of it; BIJECTION is `differential.py --bijection` of TLC's World onto Spock's. OUT is
TLC_CERT with every spec instance's `q` and `levels` replaced by Spock's, carried through the
bijection: node n of TLC's World takes the entry of Spock's node C[n], and a level's helper
index k (into Spock's certificate's `helpers`) becomes the TLC helper the bijection matches
with it. `tlccert` must pass OUT: Spock's ranker, not only emit.py's, certifies TLC's World.
"""
import json, sys


def key(inst):
    return inst["fairness"], json.dumps(inst["binders"], sort_keys=True)


def main():
    tlc_cert, spock_cert, spock_world, bij, out = sys.argv[1:6]
    doc = json.load(open(tlc_cert))
    sc = json.load(open(spock_cert))["certificate"]
    sw = json.load(open(spock_world))
    b = json.load(open(bij))
    # The World's instances (in Spock World order) by condition and binders.
    spec_ix = {key(i): k for k, i in enumerate(sw["spec"])}
    helper_ix = {key(h): k for k, h in enumerate(sw["helpers"])}
    if len(spec_ix) != len(sw["spec"]) or len(helper_ix) != len(sw["helpers"]):
        sys.exit("two instances of one condition with the same binders")
    # Spock certificate helper index -> TLC helper index.
    tlc_of_spock_helper = {s: t for t, s in enumerate(b.get("helper", []))}
    helper_map = [tlc_of_spock_helper[helper_ix[key(h)]] for h in sc["helpers"]]
    by_spec = {spec_ix[key(f)]: f for f in sc["fairness"]}
    C = b["C"]
    fairness = doc["certificate"]["fairness"]
    if len(fairness) != len(b.get("spec", [])):
        sys.exit("the two Worlds have different numbers of spec instances")
    for t, fa in enumerate(fairness):
        sf = by_spec.get(b["spec"][t])
        if sf is None:
            sys.exit(f"spec instance {fa['name']}: none in Spock's certificate")
        fa["q"] = [sf["q"][C[n]] for n in range(len(C))]
        fa["levels"] = [[[r, None if h is None else helper_map[h]] for r, h in sf["levels"][C[n]]]
                        for n in range(len(C))]
        fa["strong"] = sf["strong"]
    doc["certificate"]["depth"] = sc["depth"]
    json.dump(doc, open(out, "w"), separators=(",", ":"))
    print(f"{out}: Spock's ranking ({len(fairness)} spec instances, depth {sc['depth']}) on TLC's World")


if __name__ == "__main__":
    main()
