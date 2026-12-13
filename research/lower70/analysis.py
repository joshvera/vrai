"""Paired percentile bootstrap specified in docs/research/lower70-perf.md."""
import random
from statistics import geometric_mean, median

DRAWS = 10_000
CLEAR = "no detectable regression"
UNCERTAIN = "inconclusive"
REGRESSION = "regression"
METRICS = ("lower s", "wall s", "RSS MiB")


def verdict(statuses):
    return max(statuses, key=(CLEAR, UNCERTAIN, REGRESSION).index)


def gate(*bounds):
    if all(low > limit for low, high, limit in bounds):
        return REGRESSION
    if any(high <= limit for low, high, limit in bounds):
        return CLEAR
    return UNCERTAIN


def interval(values):
    ordered = sorted(values[1:])  # index zero holds the observed statistic
    return ordered[DRAWS // 40 - 1], ordered[39 * DRAWS // 40 - 1]


def display(values, relative=False):
    def fmt(x):
        return f"{100 * (x - 1):+.2f}%" if relative else f"{x:+.5g}"
    low, high = interval(values)
    return f"{fmt(values[0])} [{fmt(low)}, {fmt(high)}]"


def bootstrap(pairs, rng):
    if len(pairs) != 10:
        raise ValueError("incomplete cell")
    samples = [range(10)] + [rng.choices(range(10), k=10) for _ in range(DRAWS)]
    for metric in range(3):
        ratios = [x[metric] / a[metric] for a, x in pairs]
        shifts = [x[metric] - a[metric] for a, x in pairs]
        yield (median(a[metric] for a, x in pairs),
               [median(ratios[i] for i in draw) for draw in samples],
               [median(shifts[i] for i in draw) for draw in samples])


def report(cells):
    rng = random.Random(70)
    lines = []
    outcomes = []
    for candidate in ("B", "M"):
        groups = {name: [] for name in METRICS}
        rows = []
        states = []
        for (arm, model, workers), pairs in cells.items():
            if arm != candidate:
                continue
            for name, (base, ratios, shifts) in zip(METRICS, bootstrap(pairs, rng)):
                groups[name].append((base, ratios))
                rss = name == "RSS MiB"
                state = gate((*interval(ratios), 1.10 if rss else 1.15),
                             (*interval(shifts), 16 if rss else 0.25))
                states.append(state)
                rows.append(f"| {model} {workers}w | {name} | {base:.5g} | "
                            f"{display(ratios, True)} | {display(shifts)} | {state} |")
        summary = []
        for name, group in groups.items():
            if len(group) != 28:
                raise ValueError("incomplete corpus")
            for gated in (False, True):
                if gated and name == "RSS MiB":
                    continue
                series = [values for base, values in group if not gated or base >= 0.25]
                label = "eligible" if gated else "all"
                if not series:
                    summary.append(f"- {name} has no eligible cells.")
                    continue
                means = [geometric_mean(draw) for draw in zip(*series)]
                state = gate((*interval(means), 1.05)) if gated else "descriptive"
                if gated:
                    states.append(state)
                summary.append(f"- {name} ({len(series)} {label}) {display(means, True)}, {state}")
        outcomes.append(verdict(states))
        lines.extend([f"## {candidate}/A, {outcomes[-1]}", "", *summary, "",
                      "| Model | Metric | Median A | Relative change [95% CI] | "
                      "Difference [95% CI] | Gate |", "|---|---|---|---|---|---|", *rows, ""])
    return "\n".join([f"# {verdict(outcomes)}", "", *lines])
