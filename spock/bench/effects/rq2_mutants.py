#!/usr/bin/env python3
"""RQ2 of the Vrai paper (F0014): a per-check kill table for mutants of the effects front end.

Mutants are cargo-mutants' (`cargo mutants -p spock_types -f 'crates/spock_types/src/effects/*.rs'`,
test command `cargo test -p spock_types`). This script reads one or more `mutants.out`
directories (one per CI shard), sorts each mutant into the check its source line belongs to
(by its function, found in the effects/ sources, `--src`), and writes a table:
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
import re
from collections import Counter, defaultdict
from pathlib import Path

E = "crates/spock_types/src/effects/"

# The check each function of effects/ belongs to, by file. A mutant's check is its function's,
# found in the source (`--src`), so the map survives edits that move lines. Two refinements in
# walk.rs: `let_stmt`'s sections (by their leading comments), and any line that reads
# `committed` or calls `commit_error` is the commit rule's.
FNS = {
    "mod.rs": {
        **dict.fromkeys(["skip_syntactic", "err", "resolve", "bindings", "new", "conforms", "op",
                         "check_decl"], "binding"),
        **dict.fromkeys(["check_types", "check_carriers", "yields_own", "carrier_message",
                         "check_signature", "field_iface", "iface_of", "mention", "nested_ifaces",
                         "shape"], "types"),
        "check_file": "driver",
        "calls": "opacity",
    },
    "walk.rs": {
        **dict.fromkeys(["new", "action", "step_block", "stmt"], "driver"),
        **dict.fromkeys(["pure_block", "opaque", "expr", "binder_types"], "opacity"),
        **dict.fromkeys(["slot_of", "is_state", "is_current", "method_kind", "stale", "whole",
                         "shadow", "let_stmt", "step", "all_in_fields", "yields", "put_back",
                         "put_back_keyed", "pattern_names"], "linearity"),
        "ty": "types",
        **dict.fromkeys(["commit_error", "binders", "nonempty_literal", "refutable"], "commit"),
    },
    "visit.rs": {
        **dict.fromkeys(["visit_expr", "visit_binders", "visit_block"], "driver"),
        **dict.fromkeys(["file", "func", "ty", "path_head", "block", "expr", "binders"], "binding"),
    },
}
LET_SECTIONS = [("`let h = ", "constructors"), ("`let s2 = ", "linearity"),
                ("`let (h, r) = ", "linearity"), ("`let x = one_of", "commit")]
SRC = {}  # file -> list of (line, check)


def load(src_dir):
    fn_re = re.compile(r"^\s*(?:pub(?:\(\w+\))?\s+)?fn\s+(\w+)")
    for name in ("mod.rs", "walk.rs", "visit.rs", "typed.rs"):
        lines = (Path(src_dir) / name).read_text().splitlines()
        checks, cur, typed_half, in_let = [], "driver", "typed opacity", None
        for i, text in enumerate(lines):
            m = fn_re.match(text)
            if text.startswith("#[cfg(test)]") and i + 1 < len(lines) and "mod tests" in lines[i + 1]:
                cur = "test"
            elif m and cur != "test":
                fn = m.group(1)
                in_let = fn == "let_stmt"
                if name == "typed.rs":
                    if fn == "linear":
                        typed_half = "typed linearity"
                    cur = typed_half
                else:
                    cur = FNS[name].get(fn, "other")
            c = cur
            if name == "walk.rs" and in_let:
                for anchor, sec in LET_SECTIONS:
                    if anchor in text:
                        in_let = sec
                if isinstance(in_let, str):
                    c = in_let
            if name == "walk.rs" and cur != "test" and ("committed" in text or "commit_error(" in text):
                c = "commit"
            checks.append(c)
        SRC[E + name] = checks


def check_of(file, line):
    checks = SRC.get(file)
    return checks[line - 1] if checks and 0 < line <= len(checks) else "other"


ORDER = ["opacity", "linearity", "commit", "constructors", "types", "binding",
         "typed opacity", "typed linearity", "driver"]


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
    ap.add_argument("--src", default=str(Path(__file__).resolve().parents[2] / E),
                    help="the effects/ sources the mutants were made from")
    ap.add_argument("--md")
    ap.add_argument("--json")
    ap.add_argument("--max-missed", type=int,
                    help="exit 1 if more viable mutants survive than this (the count may only fall)")
    ap.add_argument("--min-viable", type=int,
                    help="exit 1 if fewer viable mutants were run than this (a run that mutated nothing passes nothing)")
    a = ap.parse_args()
    load(a.src)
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
    viable = tot["CaughtMutant"] + tot["MissedMutant"] + tot["Timeout"]
    problems = []
    if a.max_missed is not None and tot["MissedMutant"] > a.max_missed:
        problems.append(f"{tot['MissedMutant']} mutants missed, more than --max-missed {a.max_missed}")
    if a.min_viable is not None and viable < a.min_viable:
        problems.append(f"{viable} viable mutants, fewer than --min-viable {a.min_viable}")
    if problems:
        raise SystemExit("; ".join(problems))


if __name__ == "__main__":
    main()
