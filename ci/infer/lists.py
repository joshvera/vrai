#!/usr/bin/env python3
"""L0 of `spock prove --infer`: the lists of `l1-build.md` §8, from the corpus table, list U and the
learner spike's runs.

usage: lists.py SPOCK DIR --baseline SF_BASELINE [--spike RUN.jsonl..]

DIR is `ci/infer`: it reads `corpus.tsv` and `U.tsv` (written by `corpus.py`) and the hand-written
models under `models/`, and writes one file per list: R, E, UA, UB, UR, U_controls, H, DI, PC, V.
R and E keep the rows the plan names (`--baseline`'s `lists/`), each measured on this binary; U is
rebuilt by its rule. `changes.tsv` lists every row where the rule on this binary differs from the
spike's lists: an R or E row that is no longer a prove-candidate or changed its explicit verdict, a
candidate the lists lack, and a variant of U in another list or class.

Every list file has the columns the exits read (`l1-build.md` §8): `inferred.outcome` (what the row
must or is measured to give; `|` separates allowed outcomes), `reason.kind`, `unchecked`, `closes`
and `closes_kinds` (the obligations that fail before inference, and their kinds), `tier` and
`required`, then the row's identity and the source of its baseline. `closes`, `closes_kinds` and
`unchecked` are today's `spock prove` on the source model (`unchecked` is what plain `spock prove`
of a certificate still lists: a certificate closes safety obligations only). `tier` and the
learner's outcome come from the spike runs given with `--spike` (run on the binary under test),
else from `--baseline` (the spike's runs on PR 63, `sf_baseline/res`), and `baseline` says which;
so do `instances` (per bound instance: the constants it binds, its state count and, where the spike
timed it, its check time), `facts` and `terms` (the learner's vocabulary) and `queries` (round
obligations).
"""
import argparse
import csv
import json
import os
import subprocess
from pathlib import Path

import pins

# `l1-build.md` §8 exit 6: the rows the spike infers with four workers and with one
E_REQUIRED = {("acp_nb.spock", "all_commit"), ("acp_nb.spock", "all_abort"), ("acp_nb.spock", "decision_reached_no_fault"),
              ("acp_sb.spock", "three_participants"), ("acp_sb.spock", "decision_reached_no_fault"), ("acp_sb.spock", "ac5"),
              ("coffee_can.spock", "hundred_beans"), ("coffee_can.spock", "thousand_beans"),
              ("history_ghost_map.spock", "clean"), ("history_idioms.spock", "clean"), ("lost_update.spock", "one_proc"),
              ("prisoner.spock", "solo"), ("prisoner.spock", "solo_light_unknown"), ("two_phase_btm.spock", "three_rms")}
# exit 5 and the R row: its fault is a refinement violation, which the instance drops
R_EITHER = {("increment_racy.spock", "two_threads"): "unknown|violated"}

H = [("bare.spock", "live"), ("drain_safe.spock", "live"), ("twophase_safe.spock", "live"),
     ("counters_safe.spock", "live"), ("queue_safe.spock", "live")]
# (file, model, inferred.outcome, reason.kind, note) of the DI and PC tables of `l1-build.md` §8
DI = [("hint_keep.spock", "live", "inferred", "-", "certificate list [State::hint, State::inferred_inv]"),
      ("hint_false.spock", "live", "violated", "-", "by the instance B = 2, naming State::hint"),
      ("hint_init.spock", "live", "init_failed", "-", ""),
      ("hint_deep.spock", "live", "unknown", "fixpoint_too_weak", "--infer-depth 30: violated by the symbolic refuter, naming State::hint"),
      ("inv_deep.spock", "live", "unknown", "fixpoint_too_weak", "--infer-depth 30: violated by the symbolic refuter, naming State::x_ok")]
PC = [("counters_n.spock", "live", "inferred", "-", "class process_count with the note; N and B unbound"),
      ("counters_n.spock", "n3", "inferred", "-", "N = 3, B unbound")]

LIST_COLUMNS = ["file", "model", "inferred.outcome", "reason.kind", "unchecked", "closes", "closes_kinds", "tier",
                "required", "class", "model_hash", "baseline", "instances", "facts", "terms", "queries", "note"]
R_COLUMNS = LIST_COLUMNS + ["outcome.kind", "outcome.name", "trace", "instance"]
V_COLUMNS = ["file", "model", "goals", "fairness", "fair_rule_a", "rankings", "agree", "prove", "unchecked", "model_hash"]


def read_tsv(path):
    with open(path) as f:
        return list(csv.DictReader(f, delimiter="\t"))


def write_tsv(path, columns, rows):
    with open(path, "w") as f:
        f.write("\t".join(columns) + "\n")
        for r in rows:
            f.write("\t".join(str(r.get(c, "-")) for c in columns) + "\n")


def reason_kind(reason):
    """the spike's reason text as a `UnknownReason` kind (`l1-build.md` §2.2)"""
    r = (reason or "").lower()
    if "too weak" in r:
        return "fixpoint_too_weak"
    if "budget" in r or "timeout" in r:
        return "budget"
    return r[:40] or "-"


def spike_rows(paths, tag):
    out = {}
    for p in paths:
        for line in open(p):
            r = json.loads(line)
            out[(r["file"], r["model"])] = dict(r, baseline=tag)
    return out


def learner(row, spikes):
    s = spikes.get((row["file"], row["model"]))
    if not s:
        return dict(tier="-", baseline="none")
    kind = "-" if s["outcome"] in ("inferred", "violated") else reason_kind(s.get("reason"))
    times = s.get("inst_check_s") or []
    inst = [",".join(f"{k}={v}" for k, v in i.get("env", {}).items()) + f":{i['states']}" + (f":{times[n]}s" if n < len(times) else "")
            for n, i in enumerate(s.get("sample") or [])]
    return {"tier": s.get("tier") if s.get("tier") is not None else "-", "baseline": s["baseline"],
            "spike.outcome": s["outcome"], "reason.kind": kind, "instances": " ".join(inst) or "-",
            "facts": s.get("facts", "-"), "terms": s.get("int_terms", "-"), "queries": s.get("queries", "-")}


def source_columns(row):
    return dict(unchecked=row["unchecked"], closes=row["failing"], closes_kinds=row["failing_kinds"],
                class_=row.get("class"), model_hash=row["model_hash"])


def prove_hand(spock, path, model):
    p = subprocess.run([spock, "prove", path, "--model", model, *pins.PROVE, "--ignore-expect"], capture_output=True, text=True, timeout=pins.PROVE_WALL_S)
    j = json.loads(next(l for l in p.stdout.splitlines() if l.startswith("{")))
    fl = j.get("failures", [])
    return dict(unchecked=",".join(j.get("unchecked", [])) or "-", closes=" | ".join(f["label"] for f in fl)[:400] or "-",
                closes_kinds=",".join(sorted({f["kind"] for f in fl})) or "-", prove=j["outcome"]["kind"])


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("spock")
    ap.add_argument("dir")
    ap.add_argument("--spike", nargs="*", default=[])
    ap.add_argument("--spike-tag", default="L0 rerun")
    ap.add_argument("--baseline", required=True)
    a = ap.parse_args()
    pins.verify(a.spock)
    corpus = read_tsv(os.path.join(a.dir, "corpus.tsv"))
    u = read_tsv(os.path.join(a.dir, "U.tsv"))
    spikes = {}
    res = os.path.join(a.baseline, "res")
    spikes.update(spike_rows([os.path.join(res, f) for f in sorted(os.listdir(res)) if f.endswith(".jsonl")],
                             "spike (PR 63, 788249a)"))
    spikes.update(spike_rows(a.spike, a.spike_tag))

    def row(src, **extra):
        r = dict(file=src["file"], model=src["model"], **source_columns(src))
        r["class"] = r.pop("class_")
        r.update(learner(r, spikes))
        r.update(extra)
        return r

    by_key = {(c["file"], c["model"]): c for c in corpus}
    frozen = {name: [tuple(l.rstrip("\n").split("\t")[:2]) for l in open(os.path.join(a.baseline, "lists", f"{name}.tsv")) if l.strip()]
              for name in ("R", "E")}
    violated = ("invariant", "step_property")
    R = []
    for key in frozen["R"]:
        c = by_key[key]
        r = row(c, **{"inferred.outcome": R_EITHER.get(key, "violated"), "required": "never inferred",
                      "outcome.kind": c["explicit"], "outcome.name": c["explicit_name"], "trace": c["trace"],
                      "instance": "every constant bound"})
        r.pop("spike.outcome", None)
        if key in R_EITHER:
            r["reason.kind"] = "fixpoint_too_weak"
        R.append(r)
    E = []
    for key in frozen["E"]:
        c = by_key[key]
        r = row(c, required="yes" if key in E_REQUIRED else "no",
                note="explicit check: " + c["explicit"] + ("" if c["explicit"] == "ok" else " " + c["explicit_name"]))
        r["inferred.outcome"] = r.pop("spike.outcome", "-")
        E.append(r)
    lists = dict(R=(R_COLUMNS, R), E=(LIST_COLUMNS, E))
    # what the lists' rule gives on this binary, beside the lists as the plan names them
    changes = []
    for key in frozen["R"]:
        c = by_key[key]
        if c["explicit"] not in violated or c["candidate"] != "yes":
            changes.append(dict(list="R", file=key[0], model=key[1], change=f"candidate {c['candidate']}, cti {c['cti']}, explicit {c['explicit']}"))
    for key in frozen["E"]:
        c = by_key[key]
        if c["explicit"] in violated or c["candidate"] != "yes":
            changes.append(dict(list="E", file=key[0], model=key[1], change=f"candidate {c['candidate']}, cti {c['cti']}, explicit {c['explicit']}"))
    named = set(frozen["R"]) | set(frozen["E"])
    for c in corpus:
        if c["candidate"] == "yes" and (c["file"], c["model"]) not in named:
            to = "R" if c["explicit"] in violated else "E" if c["explicit"] not in ("timeout", "error") else "-"
            changes.append(dict(list=to, file=c["file"], model=c["model"], change=f"a candidate on this binary, not in the plan's lists: explicit {c['explicit']} {c['explicit_name']}".strip()))

    def urow(v, outcome, required, note=""):
        src = dict(file=v["variant"], model=v["model"], unchecked=v["unchecked"], failing=v["failing"],
                   failing_kinds=v["failing_kinds"], model_hash=v["model_hash"], **{"class": v["class"]})
        r = row(src, required=required, note=(note or f"{v['const']} unbound, cap {v['cap']}; {v['why']}").strip("; "))
        spike_outcome = r.pop("spike.outcome", None)
        r["inferred.outcome"] = outcome if outcome else (spike_outcome or "-")
        return r
    spike_u = {}
    for name, label in (("UA", "U-A"), ("UB", "U-B"), ("UR5", "U-R")):
        for l in open(os.path.join(a.baseline, "lists", f"{name}.tsv")):
            if l.strip():
                spike_u[os.path.basename(l.split("\t")[0])] = label
    for l in open(os.path.join(a.baseline, "lists", "U5.tsv")):
        f = l.split("\t")
        if f[8] == "proved":
            spike_u[f[0]] = "U-control"
    for v in u:
        was = spike_u.pop(v["variant"], "-")
        if was != v["list"]:
            changes.append(dict(list=v["list"], file=v["variant"], model=v["model"], change=f"spike: {was}; this binary: {v['list']} ({v['class']}; prove {v['prove']} {v['prove_detail']})"))
    for f, was in spike_u.items():
        changes.append(dict(list="-", file=f, model="-", change=f"spike: {was}; no such variant on this binary"))
    lists["changes"] = (["list", "file", "model", "change"], changes)
    lists["UA"] = (LIST_COLUMNS, [urow(v, None, "counted by file (exit 7 (b))") for v in u if v["list"] == "U-A"])
    lists["UB"] = (LIST_COLUMNS, [urow(v, None, "reported") for v in u if v["list"] == "U-B"])
    lists["UR"] = (LIST_COLUMNS, [urow(v, "violated|unknown", "never inferred", f"{v['const']} unbound; false at {v['witness']}") for v in u if v["list"] == "U-R"])
    lists["U_controls"] = (LIST_COLUMNS, [urow(v, "already_inductive", "yes", f"{v['const']} unbound, cap {v['cap']}; NV0 {v['nv0']}") for v in u if v["list"] == "U-control"])

    models = Path(__file__).resolve().parent / "models"

    def hand(rows, outcome_of, required):
        out = []
        for f, m, *rest in rows:
            h = prove_hand(a.spock, os.path.join(models, f), m)
            r = dict(file=f, model=m, unchecked=h["unchecked"], closes=h["closes"], closes_kinds=h["closes_kinds"],
                     **{"class": "data-parametric" if f != "counters_n.spock" else "process-count"})
            r.update(learner(r, spikes))
            r.pop("spike.outcome", None)
            o, kind, note = outcome_of(rest)
            r.update({"inferred.outcome": o, "reason.kind": kind, "required": required, "note": note})
            out.append(r)
        return out
    lists["H"] = (LIST_COLUMNS, hand(H, lambda rest: ("inferred", "-", "unchecked == [] and step_inductive in closes_kinds"), "yes"))
    lists["DI"] = (LIST_COLUMNS, hand(DI, lambda rest: tuple(rest), "yes"))
    lists["PC"] = (LIST_COLUMNS, hand(PC, lambda rest: tuple(rest), "reported (exit 8)"))
    lists["V"] = (V_COLUMNS, [c for c in corpus if c["in_v"] == "yes"])
    for name, (cols, rows) in lists.items():
        write_tsv(os.path.join(a.dir, f"{name}.tsv"), cols, rows)
        print(name, len(rows))


if __name__ == "__main__":
    main()
