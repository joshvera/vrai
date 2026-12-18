"""Targeted D3 evidence. Keep incomplete runs distinct from bounded agreement."""
import json
import math
import os
from pathlib import Path
import subprocess
import sys

from determinism import CHECK

# (spec stem, model, distinct-state threshold). The large elevator has 390,625 initials.
BOUNDED = (
    ("dst/spock_cache_dst", "spock_cache_dst", 100_000),
    ("dst/spock_check_dst", "spock_check_dst", 100_000),
    ("ewd998", "four", 100_000),
    ("ewd998", "five", 100_000),
    ("ewd998", "six", 100_000),
    ("elevator", "safety_large", 500_000),
    ("elevator", "safety_medium", 100_000),
    ("key_value_store", "medium", 100_000),
    ("multi_paxos", "mc", 100_000),
    ("ewd998_chan", "trace", 100_000),
    ("mc_reachability", "graph_7", 100_000),
)
FULL = (("jit4", "mc_reachability", "graph_7", None),
        ("vm1", "mc_reachability", "graph_7", None),
        ("jit4", "ewd998_chan", "trace", None))
BOUNDED_PAIRS = tuple((engine, *case) for case in BOUNDED for engine in ("jit4", "vm1"))


def memory() -> dict[str, str]:
    files = [Path("/proc/meminfo")]
    files.extend(Path("/sys/fs/cgroup") / f for f in
                 ("memory.max", "memory.current", "memory.peak", "memory.events"))
    return {p.name: p.read_text() for p in files if p.exists()}


def run(binary: Path, engine: str, spec: str, model: str, bound: int | None, out: Path) -> None:
    out.mkdir(parents=True)
    env = os.environ.copy()
    env.pop("SPOCK_VM", None)
    if engine == "vm1":
        env["SPOCK_VM"] = "1"
    command = [str(binary), *CHECK, "--workers", "1" if engine == "vm1" else "4",
               spec, "--model", model]
    if bound is not None:
        command.extend(["--max-distinct", str(bound)])
    # GNU time collects the process tree's peak RSS (KiB) even on SIGKILL.
    args = ["/usr/bin/time", "-q", "-f", "%M", "-o", str(out / "rss_kib"),
            "timeout", "-k", "2", "120" if bound is None else "32", *command]
    before = memory()
    with (out / "report.json").open("w") as stdout, (out / "stderr").open("w") as stderr:
        proc = subprocess.run(args, env=env, stdout=stdout, stderr=stderr)
    record = {"command": args, "exit": proc.returncode, "before": before, "after": memory()}
    (out / "run.json").write_text(json.dumps(record, indent=2) + "\n")


def read_side(out: Path, spec: str, model: str, bound: int | None) -> tuple[int, dict]:
    code = json.loads((out / "run.json").read_text())["exit"]
    if type(code) is not int or int((out / "rss_kib").read_text()) <= 0:
        raise ValueError("invalid exit or missing peak RSS")
    row = json.loads((out / "report.json").read_text())
    if row["spec"] != spec or row["model"] != model or row["version"] != 1:
        raise ValueError("unexpected model report")
    if (not isinstance(row["trace"], list) or not math.isfinite(row.pop("seconds"))
            or any(type(row[k]) is not int or row[k] < 0 for k in ("distinct", "generated", "depth"))
            or not row["distinct"] or not row["depth"]):
        raise ValueError("invalid counts, trace or timing")
    verdict = row["outcome"]
    if code == 20:
        distinct = row["distinct"]
        if (bound is None or distinct <= bound or verdict["kind"] != "error"
                or verdict["cause"] != "budget"
                or verdict["message"] != f"stopped after {distinct} distinct states (limit {bound})"):
            raise ValueError("unexpected budget stop")
    elif code != {"ok": 0, "assumption": 10, "deadlock": 11, "invariant": 12,
                  "step_property": 13, "property": 13}.get(verdict["kind"]):
        raise ValueError(f"unexpected exit {code} or verdict {verdict}")
    return code, row


def compare(folder: Path, spec: str, model: str, bound: int | None) -> str:
    reports = [read_side(folder / side, spec, model, bound) for side in ("base", "head")]
    if json.dumps(reports[0], sort_keys=True) != json.dumps(reports[1], sort_keys=True):
        return "mismatch"
    return "bounded match" if bound is not None else "full match"


def main(binaries: Path, out: Path, mode: str) -> int:
    if mode not in ("bounded", "diagnostic"):
        raise ValueError("expected bounded or diagnostic")
    if len(set(BOUNDED_PAIRS)) != 22 or len(set(FULL)) != 3:
        raise ValueError("expected three full and twenty-two bounded pairs")
    cases = BOUNDED_PAIRS if mode == "bounded" else FULL + BOUNDED_PAIRS
    expected = 22 if mode == "bounded" else 25
    results = []
    for engine, stem, model, bound in cases:
        spec = f"specs/{stem}.spock"
        folder = out / engine / stem / model / str(bound or "full")
        print(engine, spec, model, bound, flush=True)
        for side in ("base", "head"):
            run(binaries / side, engine, spec, model, bound, folder / side)
        try:
            result = compare(folder, spec, model, bound)
        except (OSError, ValueError, KeyError, TypeError) as error:
            print(f"incomplete: {error}", flush=True)
            result = "incomplete"
        results.append(dict(engine=engine, spec=spec, model=model, bound=bound, result=result))
        (out / "comparisons.json").write_text(json.dumps(results, indent=2) + "\n")
        print(result, flush=True)
    return int(len(results) != expected or any(r["result"] not in ("bounded match", "full match")
                                         for r in results))


if __name__ == "__main__":
    sys.exit(main(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve(), sys.argv[3]))
