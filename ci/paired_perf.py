"""Pair RQ1 searches and summarize their noise and the interleaved perf.py runs."""
import json
import os
from pathlib import Path
from statistics import median
import sys

import rq1


def spread(values: list[float]) -> dict[str, float]:
    center = median(values)
    return {"min": min(values), "median": center, "max": max(values),
            "mad": median(abs(x - center) for x in values)}


def summarize(name: str, base: list[float], head: list[float], repeats: int) -> dict:
    if len(base) != repeats or len(head) != repeats or min(base + head) <= 0:
        raise ValueError(f"{name}: missing or nonpositive timing")
    delta = [100 * (h / b - 1) for b, h in zip(base, head, strict=True)]
    return {"name": name, "base": spread(base), "head": spread(head),
            "delta_pct": spread(delta), "paired_delta_pct": delta}


def searches(binaries: tuple[str, str], backend: str, repeats: int, out: Path) -> list[dict]:
    rows = []
    for name, effect, model, inline, inline_model, binding in rq1.BENCHES:
        print(name, flush=True)
        source = rq1.ROOT / effect
        wrapped = source.with_name(f"{source.stem}__wrapped_{model}.spock")
        with wrapped.open("x") as f:
            f.write(rq1.unwrap(source.read_text(), binding))
        try:
            for binary in binaries:
                def ir(path):
                    return rq1.strip(rq1.ir(binary, path, model, rq1.ROOT))
                if ir(source) != ir(wrapped):
                    raise ValueError(f"{name}: wrapped IR differs")
            files = {"effect": (source, model), "wrapped": (wrapped, model),
                     "inline": (rq1.ROOT / inline, inline_model)}
            runs = {v: {"base": [], "head": []} for v in rq1.VARIANTS}
            # One warm-up each, then the usual rotating variant order.
            sides = list(zip(("base", "head"), binaries, strict=True))
            for k in range(-1, repeats):
                start = max(k, 0) % len(rq1.VARIANTS)
                for variant in rq1.VARIANTS[start:] + rq1.VARIANTS[:start]:
                    for side, binary in (sides if k < 0 or k % 2 == 0 else reversed(sides)):
                        run = rq1.run(binary, *files[variant], backend, 1, rq1.ROOT)
                        if k >= 0:
                            runs[variant][side].append(run)
        finally:
            wrapped.unlink()
        with (out / "rq1.jsonl").open("a") as f:
            print(json.dumps({"bench": name, "runs": runs}), file=f)
        answers = {(r["verdict"], r["distinct"], r["depth"])
                   for sides in runs.values() for data in sides.values() for r in data}
        if len(answers) != 1:
            raise ValueError(f"{name}: inconsistent RQ1 answers {answers}")
        for v, sides in runs.items():
            if len({r["generated"] for data in sides.values() for r in data}) != 1:
                raise ValueError(f"{name}/{v}: inconsistent generated counts")
            rows.append(summarize(f"{name}/{v}", [r["seconds"] for r in sides["base"]],
                                  [r["seconds"] for r in sides["head"]], repeats))
    return rows


def report(rows: list[dict]) -> list[str]:
    lines = ["| Benchmark | Base s | Head s | Paired change % |",
             "|---|---:|---:|---:|"]
    for row in rows:
        cells = [row["name"]]
        for key in ("base", "head", "delta_pct"):
            stats = row[key]
            digits = 2 if key == "delta_pct" else 6
            cells.append(f'{stats["median"]:.{digits}f} [{stats["min"]:.{digits}f}, '
                         f'{stats["max"]:.{digits}f}] ± {stats["mad"]:.{digits}f}')
        lines.append("| " + " | ".join(cells) + " |")
    return lines


def main(base: str, head: str, out: Path) -> None:
    backend, repeats = os.environ["BACKEND"], int(os.environ["REPEATS"])
    perf = []
    for point in json.loads((out / "perf.json").read_text())["points"]:
        old, new = (point["engines"][side] for side in ("base", "new"))
        if (any(r["failed"] or not r["consistent"] for r in (old, new))
                or not old["answer"] or old["answer"] != new["answer"]):
            raise ValueError(f'{point["model"]}: failed run or inconsistent answers')
        perf.append(summarize(point["model"], [r["wall"] for r in old["runs"]],
                              [r["wall"] for r in new["runs"]], repeats))
    effects = searches((base, head), backend, repeats, out)
    if not perf or not effects:
        raise ValueError("empty benchmark suite")
    metadata = {k: os.environ[k] for k in ("BASE", "HEAD_SHA", "BACKEND", "REPEATS")}
    order = ["base/head" if i % 2 == 0 else "head/base" for i in range(repeats)]
    data = dict(metadata, pair_order=order, perf=perf, rq1=effects)
    (out / "noise.json").write_text(json.dumps(data, indent=2) + "\n")
    lines = [f"## Paired {backend} performance", "",
             f'Base `{metadata["BASE"]}` and head `{metadata["HEAD_SHA"]}`.',
             f"One worker, one warm-up each, {repeats} pairs alternating base/head then head/base.",
             "Cells show median [min, max] ± median absolute deviation.",
             "Changes use 100 × (head / base − 1) per pair. Their MAD is in percentage points.",
             "", "### Perf wall time", "", *report(perf),
             "", "### RQ1 search time", "", *report(effects)]
    (out / "report.md").write_text("\n".join(lines) + "\n")


if __name__ == "__main__":
    main(sys.argv[1], sys.argv[2], Path(sys.argv[3]))
