#!/usr/bin/env python3
"""L0: the learner spike's rows on the binary under test beside its baseline on PR 63.

usage: compare.py RUN.jsonl.. --baseline sf_baseline > compare.tsv

For each row of the runs: the outcome, tier, conjuncts (raw and minimised), round obligations
(`queries`), seconds to the certificate and in all, and the re-check by plain `spock prove`;
beside them the same fields of `sf_baseline/rounds_rev12.jsonl` (rev 12's rules, the 34
certificate rows) or, for a row it lacks, of `sf_baseline/res` (the first spike, `sf.py`).
`same` is `yes` when the outcome, the tier and (against rev 12) the round obligations are equal.
"""
import argparse
import json
import os

FIELDS = ["outcome", "tier", "conjuncts_raw", "conjuncts", "queries", "cert_s", "seconds", "recheck"]


def rows(path):
    with open(path) as f:
        return {(r["file"], r["model"]): r for r in map(json.loads, f)}


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("runs", nargs="+")
    ap.add_argument("--baseline", required=True)
    a = ap.parse_args()
    first = {}
    res = os.path.join(a.baseline, "res")
    for f in sorted(os.listdir(res)):
        first.update({k: dict(v, source="sf.py") for k, v in rows(os.path.join(res, f)).items()})
    rev12 = {k: dict(v, source="rev 12") for k, v in rows(os.path.join(a.baseline, "rounds_rev12.jsonl")).items()}
    print("\t".join(["file", "model"] + [f"l0.{x}" for x in FIELDS] + ["base"] + [f"base.{x}" for x in FIELDS] + ["same"]))
    for run in a.runs:
        for key, r in rows(run).items():
            b = rev12.get(key) or first.get(key) or {}
            keys = ("outcome", "tier", "queries") if b.get("source") == "rev 12" else ("outcome", "tier")
            same = all(str(r.get(x)) == str(b.get(x)) for x in keys)
            print("\t".join([*key] + [str(r.get(x, "-")) for x in FIELDS] + [b.get("source", "none")]
                            + [str(b.get(x, "-")) for x in FIELDS] + ["yes" if same else "no"]))


if __name__ == "__main__":
    main()
