#!/usr/bin/env python3
"""RQ2 of the Vrai paper (F0014): a per-check kill table for mutants of the effects front end.

Mutants are cargo-mutants' (`cargo mutants -p spock_types -f 'crates/spock_types/src/effects/*.rs'`,
test command `cargo test -p spock_types`). This script reads one or more `mutants.out`
directories (one per CI shard), sorts each mutant into the check its source line belongs to
(`CHECKS`, line ranges of the files at the commit the run is for), and writes a table:
mutants, caught, missed, timeout, unviable per check, plus the list of missed mutants.

Usage: rq2_mutants.py OUT_DIR [OUT_DIR ..] [--md FILE] [--json FILE]
       rq2_mutants.py OUT_DIR [..] --alone ALONE_DIR [..] [--md FILE] [--json FILE]

With `--alone`, ALONE_DIRs are runs where one half of the checks is switched off (the
syntactic walk without the typed check, or the typed check without the walk; see
effects-eval.yml). Each mutant the full run missed is then "covered by the other half" if the
run with the other half off caught it, and "missed alone" (a test gap or an equivalent mutant)
if that run missed it too.
"""

import argparse
import json
from collections import Counter, defaultdict
from pathlib import Path

E = "crates/spock_types/src/effects/"

# (file, first line, last line, check). First match wins; ranges follow the functions of
# effects/ at 644a87d (F0014 rev 2.8). Re-check them when those files change.
CHECKS = [
    # walk.rs: the syntactic walk over each action
    (E + "walk.rs", 94, 113, "opacity"),            # pure_block: functions and derived fields
    (E + "walk.rs", 1, 113, "driver"),               # Walk::new, action
    (E + "walk.rs", 114, 173, "linearity"),          # one name for the state: slot_of .. whole
    (E + "walk.rs", 174, 186, "types"),              # a local's type
    (E + "walk.rs", 187, 357, "opacity"),            # opaque, expr, binder_types
    (E + "walk.rs", 358, 369, "linearity"),          # shadow
    (E + "walk.rs", 370, 379, "commit"),             # commit_error
    (E + "walk.rs", 380, 389, "driver"),             # step_block
    (E + "walk.rs", 390, 404, "commit"),             # require, require let
    (E + "walk.rs", 405, 412, "driver"),
    (E + "walk.rs", 413, 440, "constructors"),       # let h = I::new(..)
    (E + "walk.rs", 465, 470, "commit"),             # refutable rest of a state bind
    (E + "walk.rs", 537, 542, "commit"),             # refutable rest of an operation's result
    (E + "walk.rs", 441, 545, "linearity"),          # state binds, operation binds
    (E + "walk.rs", 546, 564, "commit"),             # one_of, refutable let
    (E + "walk.rs", 565, 662, "linearity"),          # step, all_in_fields
    (E + "walk.rs", 663, 685, "commit"),             # binders of `any`
    (E + "walk.rs", 686, 777, "linearity"),          # yields, put_back
    (E + "walk.rs", 778, 791, "commit"),             # nonempty_literal, refutable
    (E + "walk.rs", 792, 99999, "linearity"),        # pattern_names
    # mod.rs: binding, conformance, declarations, types of carriers
    (E + "mod.rs", 269, 408, "types"),               # check_types, check_carriers, signatures
    (E + "mod.rs", 409, 478, "driver"),              # check_file
    (E + "mod.rs", 479, 587, "binding"),             # conforms, op, check_decl
    (E + "mod.rs", 588, 651, "types"),               # iface_of, mention, nested_ifaces, shape
    (E + "mod.rs", 652, 99999, "opacity"),           # calls: what functions actions reach
    (E + "mod.rs", 1, 268, "binding"),               # resolve, bindings, Effects::new
    # visit.rs: visitors and the substitution of handlers for interfaces
    (E + "visit.rs", 1, 127, "driver"),
    (E + "visit.rs", 128, 99999, "binding"),
    # typed.rs: the typed check on the IR (rev 2.7)
    (E + "typed.rs", 1, 331, "typed opacity"),
    (E + "typed.rs", 332, 99999, "typed linearity"),
]

ORDER = ["opacity", "linearity", "commit", "constructors", "types", "binding",
         "typed opacity", "typed linearity", "driver"]


def check_of(file, line):
    for f, a, b, c in CHECKS:
        if file == f and a <= line <= b:
            return c
    return "other"


def mutants(dirs):
    """(key, mutant, summary) of every mutant in the runs in `dirs`, once each."""
    seen = {}
    for d in dirs:
        outcomes = json.loads((Path(d) / "outcomes.json").read_text())
        for o in outcomes["outcomes"]:
            scen = o["scenario"]
            if scen == "Baseline" or not isinstance(scen, dict):
                continue
            m = scen["Mutant"]
            key = (m["file"], m["span"]["start"]["line"], m["span"]["start"].get("column"),
                   m.get("replacement"), m.get("genre"))
            seen.setdefault(key, (m, o["summary"]))
    return seen


def split(full_dirs, alone_dirs, md_path, json_path):
    full, alone = mutants(full_dirs), mutants(alone_dirs)
    table = defaultdict(Counter)
    rows = []
    for key, (m, summary) in full.items():
        if summary != "MissedMutant" or key not in alone:
            continue
        c = check_of(m["file"], key[1])
        verdict = "missed alone" if alone[key][1] == "MissedMutant" else (
            "covered by the other half" if alone[key][1] in ("CaughtMutant", "Timeout") else alone[key][1])
        table[c][verdict] += 1
        rows.append({"check": c, "file": m["file"], "line": key[1],
                     "function": (m.get("function") or {}).get("function_name", "?"),
                     "replacement": m.get("replacement"), "verdict": verdict})
    lines = ["| check | missed in the full run | covered by the other half | missed alone |", "|---|---|---|---|"]
    for c in ORDER + sorted(set(table) - set(ORDER)):
        if c in table:
            t = table[c]
            lines.append(f"| {c} | {sum(t.values())} | {t['covered by the other half']} | {t['missed alone']} |")
    md = "\n".join(lines) + "\n\nMissed alone:\n\n" + "\n".join(
        f"- {r['check']}: {r['file'].split('/')[-1]}:{r['line']} `{r['function']}`: {r['replacement']}"
        for r in sorted(rows, key=lambda r: (r['check'], r['file'], r['line'])) if r["verdict"] == "missed alone")
    print(md)
    if md_path:
        Path(md_path).write_text(md + "\n")
    if json_path:
        Path(json_path).write_text(json.dumps(rows, indent=1))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("dirs", nargs="+")
    ap.add_argument("--alone", nargs="+")
    ap.add_argument("--md")
    ap.add_argument("--json")
    a = ap.parse_args()
    if a.alone:
        return split(a.dirs, a.alone, a.md, a.json)

    table = defaultdict(Counter)
    missed = []
    seen = set()
    for d in a.dirs:
        outcomes = json.loads((Path(d) / "outcomes.json").read_text())
        for o in outcomes["outcomes"]:
            scen = o["scenario"]
            if scen == "Baseline" or not isinstance(scen, dict):
                continue
            m = scen["Mutant"]
            key = (m["file"], m.get("span", {}).get("start", {}).get("line"), m.get("replacement"),
                   m.get("genre"), json.dumps(m.get("function"), sort_keys=True))
            if key in seen:
                continue
            seen.add(key)
            line = m["span"]["start"]["line"]
            c = check_of(m["file"], line)
            summary = o["summary"]  # CaughtMutant, MissedMutant, Timeout, Unviable
            table[c][summary] += 1
            if summary == "MissedMutant":
                fn = (m.get("function") or {}).get("function_name", "?")
                missed.append({"check": c, "file": m["file"], "line": line, "function": fn,
                               "replacement": m.get("replacement"), "genre": m.get("genre")})

    rows = []
    for c in ORDER + sorted(set(table) - set(ORDER)):
        if c not in table:
            continue
        t = table[c]
        viable = t["CaughtMutant"] + t["MissedMutant"] + t["Timeout"]
        rows.append({"check": c, "mutants": sum(t.values()), "caught": t["CaughtMutant"],
                     "missed": t["MissedMutant"], "timeout": t["Timeout"], "unviable": t["Unviable"],
                     "kill_rate": (t["CaughtMutant"] + t["Timeout"]) / viable if viable else None})
    tot = Counter()
    for t in table.values():
        tot.update(t)
    lines = ["| check | mutants | caught | missed | timeout | unviable | killed / viable |",
             "|---|---|---|---|---|---|---|"]
    for r in rows + [{"check": "**all**", "mutants": sum(tot.values()), "caught": tot["CaughtMutant"],
                      "missed": tot["MissedMutant"], "timeout": tot["Timeout"], "unviable": tot["Unviable"],
                      "kill_rate": None}]:
        v = r["caught"] + r["missed"] + r["timeout"]
        rate = f"{(r['caught'] + r['timeout'])}/{v} ({100 * (r['caught'] + r['timeout']) / v:.0f}%)" if v else "-"
        lines.append(f"| {r['check']} | {r['mutants']} | {r['caught']} | {r['missed']} | {r['timeout']} | {r['unviable']} | {rate} |")
    md = "\n".join(lines) + "\n\nMissed mutants:\n\n" + "\n".join(
        f"- {m['check']}: {m['file'].split('/')[-1]}:{m['line']} `{m['function']}`: {m['replacement']}" for m in
        sorted(missed, key=lambda m: (ORDER.index(m['check']) if m['check'] in ORDER else 99, m['file'], m['line'])))
    print(md)
    if a.md:
        Path(a.md).write_text(md + "\n")
    if a.json:
        Path(a.json).write_text(json.dumps({"rows": rows, "missed": missed}, indent=1))


if __name__ == "__main__":
    main()
