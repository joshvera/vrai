#!/usr/bin/env python3
"""Join the frozen spike to current measurements and emit the §8 lists.

R and E retain the named fixtures. changes.tsv accounts for differences from
current eligibility, including candidates outside these lists. U is repartitioned
from current evidence. Expected L1 results never supply missing measurements.
"""
import argparse
import csv
import json
import tempfile
from pathlib import Path

import corpus
import pins

HERE = Path(__file__).resolve().parent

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

LEARNER = ["learner_source", "inferred.outcome", "reason.kind", "tier", "instances",
           "instance_values", "instance_states", "instance_check_s", "distinct_spike",
           "facts", "terms", "queries", "learner_reason", "learner_note"]
LIST_COLUMNS = ["file", "model", "source", "prove", "prove_detail", "unchecked", "closes", "closes_kinds",
                "class", "model_hash", *LEARNER, "required", "expected", "expected_reason", "note"]
R_COLUMNS = LIST_COLUMNS + ["outcome.kind", "outcome.name", "trace", "instance"]
V_COLUMNS = LIST_COLUMNS + ["goals", "fairness", "fair_rule_a", "rankings", "agree"]
CHANGE_COLUMNS = ["file", "model", "source", "historical_list", "current_list", "historical_class",
                  "current_class", "historical_cap", "current_cap", "historical_prove", "current_prove", "change"]
U_LISTS = {"U-A": "UA", "U-B": "UB", "U-R": "UR", "U-control": "U_controls"}


def key(row):
    return row.get("variant", row["file"]), row["model"]


def read_tsv(path):
    with path.open() as f:
        return list(csv.DictReader(f, delimiter="\t", quoting=csv.QUOTE_NONE))


def frozen_rows(baseline, name):
    with (baseline / "lists" / f"{name}.tsv").open() as f:
        yield from csv.reader(f, delimiter="\t")


def frozen_keys(baseline, name):
    return [(Path(f).name, model) for f, model in frozen_rows(baseline, name)]


def spike_rows(baseline):
    spikes = {}
    for path in sorted((baseline / "res").glob("*.jsonl")):
        with path.open() as f:
            for record in map(json.loads, f):
                if key(record) in spikes:
                    raise ValueError(f"Duplicate spike result: {key(record)}")
                spikes[key(record)] = record
    return spikes


def reason_kind(reason):
    if "budget" in reason or "timeout" in reason:
        return "budget"
    if "too weak" in reason:
        return "fixpoint_too_weak"
    if "no bound instance" in reason:
        return "no_instance"
    return "-"  # No corresponding §2.2 kind. Keep the spike's own diagnostic.


def learner(row, spikes):
    s = spikes.get(key(row))
    if s is None:
        return {**dict.fromkeys(LEARNER, "-"), "learner_source": "unavailable",
                "learner_note": "no matching row in sf_baseline/res"}
    reason = s.get("reason", "-")
    return {**dict.fromkeys(LEARNER, "-"), "learner_source": "historical", "inferred.outcome": s["outcome"],
            "reason.kind": reason_kind(reason) if s["outcome"] == "unknown" else "-",
            "tier": s.get("tier", "-"), "instances": s.get("instances", "-"),
            "distinct_spike": s.get("distinct", "-"), "facts": s.get("facts", "-"),
            "terms": s.get("int_terms", "-"), "queries": s.get("queries", "-"),
            "learner_reason": reason, "learner_note": "per-instance details and other missing fields absent from sf_baseline/res"}


def list_row(src, required, expected="-", expected_reason="-", note="-"):
    return {**src, "file": key(src)[0], "closes": src["failing"], "closes_kinds": src["failing_kinds"],
            "required": required, "expected": expected, "expected_reason": expected_reason, "note": note or "-"}


def hand_rows(binary, spikes):
    with tempfile.TemporaryDirectory(prefix="l0-hand-") as work:
        models = HERE / "models"
        spock = corpus.Spock(binary, str(models), work)
        for name, fixtures in (("H", H), ("DI", DI), ("PC", PC)):
            for file, model, *plan in fixtures:
                path = models / file
                report = corpus.prove_columns(*spock.prove(str(path), model, graded=False))
                src = dict(file=file, model=model, source="current", **report,
                           model_hash=corpus.norm_hash(path.read_text(), model))
                src["class"] = "process-count" if name == "PC" and model == "live" else "data-parametric"
                src.update(learner(src, spikes))
                yield name, list_row(src, "reported" if name == "PC" else "yes",
                                     *(plan or ("inferred", "-", "unchecked == [] and step_inductive in closes_kinds")))


def current_group(row):
    if row["candidate"] != "yes":
        return "-"
    if row["explicit"] in ("invariant", "step_property"):
        return "R"
    if row["explicit"] in ("ok", "property"):
        return "E"
    return "unresolved"


def proof_result(row):
    detail = row["prove_detail"].split(",")[0]
    return row["prove"] + (f" {detail}" if "/" in detail and detail[0].isdigit() else "")


def changes(baseline, spikes, frozen, models, variants, hand):
    """Compare comparable inputs only. U5 is the historical sweep, res.before a separate run."""
    named = {k: name for name, keys in frozen.items() for k in keys}
    old_u = {(f, m): fields for f, m, *fields in frozen_rows(baseline, "U5")}
    groups = {k: label for name, label in (("UA", "U-A"), ("UB", "U-B"), ("UR5", "U-R"))
              for k in frozen_keys(baseline, name)}
    for row in [*models, *variants, *hand]:
        k = key(row)
        old_class = old_cap = old_proof = "-"
        reasons = []
        if "variant" in row:
            now = row["list"]
            old = old_u.pop(k, None)
            if old is None:
                was = "-"
                reasons.append("binding absent from U5")
            else:
                _, _, _, cls, _, old_cap, kind, detail = old
                old_class = "data-parametric" if cls == "data" else cls
                if kind in ("error", "proved"):
                    was = "U-control" if kind == "proved" else "not encodable"
                else:
                    was = groups.pop(k)
                old_proof = kind + (f" {detail}" if kind in ("failed", "unknown", "proved") else "")
                if old_class != row["class"]:
                    reasons.append("IR classification: " + (row["why"] or "no dependent key or quantifier"))
                if old_cap != row["cap"]:
                    reasons.append("cap selection")
                if was != now:
                    reasons.append(row["witness"] if now == "U-R" else "current U partition")
        else:
            was = named.get(k, row.get("hand", "-"))
            now = row["hand"] if "hand" in row else current_group(row)
            if was != now or now == "unresolved":
                reasons.append(f"candidate {row['candidate']}, CTI {row['cti']}, explicit {row['explicit']}")
            old_proof = spikes.get(k, {}).get("before", "-")
        current = row["prove"] if row["prove"] == "init-fails" else proof_result(row)
        if old_proof != "-" and old_proof != current:
            reasons.append("proof result: " + row["prove_detail"])
        if reasons:
            yield dict(file=k[0], model=k[1], source="historical/current", historical_list=was,
                       current_list=now, historical_class=old_class, current_class=row["class"],
                       historical_cap=old_cap, current_cap=row.get("cap", "-"), historical_prove=old_proof,
                       current_prove=current, change=" | ".join(reasons))
    if old_u or groups:
        raise ValueError(f"Unaccounted historical variants: {sorted(old_u.keys() | groups.keys())}")


def generate(binary, directory, baseline):
    models = read_tsv(directory / "corpus.tsv")
    variants = read_tsv(directory / "U.tsv")
    spikes = spike_rows(baseline)
    frozen = {name: frozen_keys(baseline, name) for name in ("R", "E")}
    by_key = {key(c): c for c in models}
    bindings = {(c["file"], c["model"], b) for c in models for b in c["int_consts"].split() if b != "-"}
    lifted = {(v["file"], v["model"], f"{v['const']}={v['value']}") for v in variants}
    if len(by_key) != len(models) or len(lifted) != len(variants) or lifted != bindings:
        raise ValueError(f"Duplicate models or inconsistent lift coverage: {bindings ^ lifted}")
    for src in [*models, *variants]:
        if src["source"] != "current" or src["prove"] == "script-error":
            raise ValueError(f"Invalid measurement {key(src)}: {src['prove_detail']}")
        src.update(learner(src, spikes))

    lists = {name: [] for name in ("R", "E", *U_LISTS.values(), "H", "DI", "PC", "V")}
    for k in frozen["R"]:
        c = by_key[k]
        r = list_row(c, "never inferred", R_EITHER.get(k, "violated"),
                     "fixpoint_too_weak" if k in R_EITHER else "-")
        r.update({"outcome.kind": c["explicit"], "outcome.name": c["explicit_name"],
                  "instance": "every constant bound"})
        lists["R"].append(r)
    for k in frozen["E"]:
        c = by_key[k]
        explicit = c["explicit"] if c["explicit_name"] == "-" else f"{c['explicit']} {c['explicit_name']}"
        lists["E"].append(list_row(c, "yes" if k in E_REQUIRED else "no",
                                   "inferred" if k in E_REQUIRED else "inferred|unknown",
                                   note="explicit check: " + explicit))
    required = {"UA": "counted by file", "UB": "reported", "UR": "never inferred", "U_controls": "yes"}
    expected = {"UR": "violated|unknown|init_failed", "U_controls": "already_inductive"}
    for v in variants:
        group = v["list"]
        if group in ("not encodable", "unavailable"):
            continue  # retained with diagnostic in U.tsv
        name = U_LISTS[group]
        note = f"{v['const']} unbound, cap {v['cap']}"
        if name == "UR":
            note += ", " + v["witness"]
        elif name == "U_controls":
            note += ", NV0 " + v["nv0"]
        lists[name].append(list_row(v, required[name], expected.get(name, "inferred|violated|unknown"), note=note))
    hand = []
    for name, row in hand_rows(binary, spikes):
        row["hand"] = name
        hand.append(row)
        lists[name].append(row)
    for c in models:
        if c["in_v"] == "yes":
            lists["V"].append(list_row(c, "reported"))
    unmatched = spikes.keys() - {key(r) for r in [*models, *variants, *hand]}
    if unmatched:
        raise ValueError(f"Unaccounted learner records: {sorted(unmatched)}")
    lists["changes"] = list(changes(baseline, spikes, frozen, models, variants, hand))
    # Keep every learner record visible, even if today's partition has no list for it.
    corpus.write_tsv(directory / "corpus.tsv", [*corpus.COLUMNS, *LEARNER], models)
    corpus.write_tsv(directory / "U.tsv", [*corpus.U_COLUMNS, *LEARNER], variants)
    for name, rows in lists.items():
        cols = {"R": R_COLUMNS, "V": V_COLUMNS, "changes": CHANGE_COLUMNS}.get(name, LIST_COLUMNS)
        corpus.write_tsv(directory / f"{name}.tsv", cols, rows)
        print(name, len(rows))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("spock")
    parser.add_argument("dir", type=Path)
    parser.add_argument("--baseline", type=Path, default=HERE / "sf_baseline")
    pins.add_option(parser)
    args = parser.parse_args()
    pins.verify(args.spock, args.pins)
    generate(args.spock, args.dir, args.baseline)
