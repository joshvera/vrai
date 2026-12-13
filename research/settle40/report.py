"""Render the paired observations, keeping smoke and partial runs out of the verdict."""
import json
from pathlib import Path
from statistics import geometric_mean, median


def summary(row: dict, arm: str) -> tuple[float, float, str]:
    runs = [r for r in row["runs"] if r["arm"] == arm]
    if len(runs) != 7 or any(r["answer"] != row["answer"] or r["seconds"] <= 0 or
                             r["rss_mib"] <= 0 for r in runs):
        raise ValueError(f"invalid runs for {row['name']} {arm}")
    seconds = [r["seconds"] for r in runs]
    return median(seconds), median(r["rss_mib"] for r in runs), ", ".join(f"{t:.6f}" for t in seconds)


def render(data: dict, output: Path) -> None:
    points = data["points"]
    expected = 3 if data["smoke"] else 17 - len(data["unscaled"])
    if len(points) != expected * 2 or len({p["name"] for p in points}) != expected:
        raise ValueError("incomplete panel")
    header = ["# Experimental guard proxy for #40", "",
              f"Base `{data['base']}`, source `{data['head']}`. Binary SHA-256 `{data['binary_sha256']}`.",
              f"{data['runner']}, {data['cpu']}, {data['machine']}.",
              "Only guard cost, including recovery of fused map writes. Whole-graph Lean lowering remains untested.",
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
                 "This measures the guard proxy on Rust IR, including breaking fused updates where needed. "
                 "F0019 D1b whole-graph agreement and Lean packaging remain open.\n")
        output.with_name("issue-40.md").write_text(draft)
    if not data["smoke"] and (noisy or geo is None):
        raise ValueError(verdict)
