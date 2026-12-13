"""Render the paired observations, keeping smoke and partial runs out of the verdict."""
import json
from math import inf, isfinite
from pathlib import Path
from statistics import geometric_mean, median

from panel import Model, candidates, corpus


def expected_models(data: dict) -> list[Model]:
    # Replay the candidate order against pinned sources, never against row names.
    models = corpus(data["smoke"])
    probes = iter(data["calibration"])
    unscaled = []
    if not data["smoke"]:
        by_name = {m.name: m for m in models}
        for name in ("multi_paxos", "boulanger"):  # Top two in the checked census.
            selected = None
            for candidate in candidates(by_name[name]):
                record = next(probes, None)
                if not record or any(record.get(k) != v for k, v in candidate.identity().items()):
                    raise ValueError(f"missing or wrong calibration for {candidate.name}")
                if record.get("timeout"):
                    if name == "boulanger":
                        break
                    continue
                seconds = record["probe"]["guarded"]["seconds"]
                if not isfinite(seconds) or seconds <= 0:
                    raise ValueError("invalid calibration")
                if 30 <= seconds <= 120:
                    selected = candidate
                    break
                if seconds > 120 and name == "boulanger":
                    break
            if selected is None:
                unscaled.append(name)
            else:
                models.append(selected)
    if next(probes, None) is not None or data["unscaled"] != unscaled:
        raise ValueError("unexpected calibration or missing scale target")
    return models


def validate_panel(data: dict) -> None:
    expected = {(m.name, w): m for m in expected_models(data) for w in (1, 4)}
    results = {}
    for row in data["points"]:
        name, workers = row["name"], row["workers"]
        model = expected.pop((name, workers), None)
        if type(workers) is not int or model is None or any(row.get(k) != v for k, v in model.identity().items()):
            raise ValueError(f"unexpected or duplicate panel row: {name} {workers}w")
        answer, sites, warm = row["answer"], row["sites"], row["warmup"]
        if (answer["verdict"] != "Ok" or not answer["distinct"] or answer["unchecked"]
                or (sum(sites.values()) == 0) != (name == "control") or warm["sites"] != sites
                or warm["plain"]["answer"] != answer or warm["guarded"]["answer"] != answer):
            raise ValueError(f"invalid warm-up: {name} {workers}w")
        reference = warm["native_reference"]
        # These pinned sources have recovered elements() or closed map choices.
        if reference is None and model.path.stem in ("multi_paxos", "sailfish", "cf1s_folklore"):
            raise ValueError(f"missing native reference: {name} {workers}w")
        if reference is not None and reference["answer"] != answer:
            raise ValueError(f"native disagreement: {name} {workers}w")
        result = answer, sites
        if results.setdefault(name, result) != result:
            raise ValueError(f"worker disagreement: {name}")
        if len(row["runs"]) != 14:
            raise ValueError(f"incomplete or extra runs: {name} {workers}w")
    if expected:
        raise ValueError(f"missing panel rows: {list(expected)}")


def summary(row: dict, arm: str) -> tuple[float, float, str]:
    runs = [r for r in row["runs"] if r["arm"] == arm]
    if len(runs) != 7 or any(r["answer"] != row["answer"] or
                             not 0 < r["seconds"] < inf or
                             not 0 < r["rss_mib"] < inf for r in runs):
        raise ValueError(f"invalid runs for {row['name']} {arm}")
    seconds = [r["seconds"] for r in runs]
    return median(seconds), median(r["rss_mib"] for r in runs), ", ".join(f"{t:.6f}" for t in seconds)


def render(data: dict, output: Path) -> None:
    points = data["points"]
    validate_panel(data)
    header = ["# Experimental guard proxy for #40", "",
              f"Base `{data['base']}`, source `{data['head']}`. Binary SHA-256 `{data['binary_sha256']}`.",
              f"{data['runner']}, {data['cpu']}, {data['machine']}.",
              "Both arms share elements, map length and closed map choice expansions and agree with native search.",
              "The guard cost includes exposing fused map writes. Whole-graph Lean lowering remains untested.",
              "Release JIT, no cache. The clock covers engine check including compilation. RSS covers the process.",
              "Each arm had one warm-up and seven timed searches. The starting arm switched each pair.", ""]
    census = ["|Model|Map read|Map write|Seq len|Seq read|Set card|Total|Both arms, 1 + 4 workers|Distinct|Generated|Depth|",
              "|---|---:|---:|---:|---:|---:|---:|---|---:|---:|---:|"]
    times = ["|Model|Workers|Plain s|Guarded s|Change|Median peak MiB P/G|Time bar|",
             "|---|---:|---:|---:|---:|---:|---|"]
    raw = ["<details><summary>All engine times in seconds, in run order per arm</summary>", "",
           "|Model|Workers|Plain|Guarded|", "|---|---:|---|---|"]
    ratios, hits = [], []
    noisy = False
    for row in points:
        name, w, a, sites = row["name"], row["workers"], row["answer"], row["sites"]
        if w == 1:
            census.append(f"|{name}|{sites['map_index']}|{sites['map_update']}|{sites['seq_len']}|"
                          f"{sites['seq_index']}|{sites['set_card']}|{sum(sites.values())}|{a['verdict']}|"
                          f"{a['distinct']}|{a['generated']}|{a['depth']}|")
        plain, rss_p, p_all = summary(row, "plain")
        guarded, rss_g, g_all = summary(row, "guarded")
        ratio = guarded / plain
        hit = ratio > 1.15 and guarded - plain > 0.25
        if name == "control":
            noisy |= hit
        elif hit:
            hits.append(f"{name} {w}w {ratio - 1:+.1%}")
        if name != "control" and plain >= 0.25:
            ratios.append(ratio)
        row["medians"] = dict(plain=plain, guarded=guarded, ratio=ratio,
                              plain_rss_mib=rss_p, guarded_rss_mib=rss_g, over_bar=hit)
        times.append(f"|{name}|{w}|{plain:.6f}|{guarded:.6f}|{ratio-1:+.1%}|{rss_p:.1f}/{rss_g:.1f}|"
                     f"{'over' if hit else 'within'}|")
        raw.append(f"|{name}|{w}|{p_all}|{g_all}|")
    geo = geometric_mean(ratios) if ratios else None
    if data["smoke"]:
        verdict = "Smoke test only. No #40 verdict."
    elif data["unscaled"] or noisy or geo is None:
        verdict = f"Inconclusive. Missing large sizes {data['unscaled']}, noisy control {noisy}, eligible pairs {len(ratios)}."
    elif hits or geo > 1.05:
        verdict = f"Guards cost {geo-1:+.1%} geomean on {len(ratios)} eligible model/worker pairs."
        if hits:
            verdict += " Over the individual bar on " + ", ".join(hits) + "."
    else:
        verdict = "Guards cost nothing measurable."
    data.update(geomean=geo, verdict=verdict)
    output.write_text(json.dumps(data, indent=2) + "\n")
    note = ("Individual bar >15% and >0.25 s slower. Geomean bar >5% over plain medians ≥0.25 s, "
            "excluding the zero-site control.")
    if geo is not None:
        note += f" Observed geomean {geo-1:+.1%} over {len(ratios)} pairs."
    lines = [*header, verdict, "", *census, "", note, "", *times, "", *raw, "", "</details>"]
    output.with_suffix(".md").write_text("\n".join(lines) + "\n")
    print(verdict)
    if not data["smoke"] and not data["unscaled"] and not noisy and geo is not None:
        draft = (f"At `{data['head']}` on {data['runner']} ({data['cpu']}), {verdict[0].lower()}{verdict[1:]} "
                 "Both IRs agreed on verdict, distinct, generated and depth for all 14 perf models, "
                 "two larger configurations and a zero-site control at 1 and 4 workers. "
                 "Both arms share elements, map length and closed map choice expansions and match native search. "
                 "This guard proxy includes exposing fused updates. "
                 "F0019 D1b whole-graph agreement and Lean packaging remain open.\n")
        output.with_name("issue-40.md").write_text(draft)
    if not data["smoke"] and (noisy or geo is None):
        raise ValueError(verdict)
