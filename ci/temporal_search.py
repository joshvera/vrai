"""Experimental F0023 searches on intact models excluded from the default differential."""
import argparse
from collections import Counter, defaultdict
from hashlib import sha256
import json
from pathlib import Path
import subprocess

from props import decode, exact, expectations, require
from temporal_cases import aba_terminals, graph_seven, replay_log
from temporal_inventory import SNAPSHOT, check_snapshot, export, inventory

ROOT = Path("spock")
# three_thousand_beans alone admits 4,504,500 initial (black, white) pairs.
LIMIT = 5_000_000
SECONDS = 120
OPTIONS = ["--json", "--ignore-expect", "--no-cache", "--workers", "2",
           "--max-memory", "5G", "--max-distinct", str(LIMIT)]


def requests() -> tuple[dict, dict]:
    # Derive the cohort only after checking the inventory against today's Rust.
    root = ROOT.resolve()
    ledger = expectations("ci/props_expected.txt", None)
    models = list(export(root, root / "target/release/examples"))
    current = inventory(models, ledger)
    properties = {key: {p["name"] for p in ir["properties"]}
                  for key, _, ir, _ in models if ir is not None}
    check_snapshot(SNAPSHOT.read_text(), current)
    groups = defaultdict(list)
    for line in current.splitlines():
        if line.startswith("#"):
            continue
        instance, claim, _, policy, _, rust = line.split(" | ")
        if policy in ("slow", "blocked"):
            require(claim.startswith("temporal ") and rust == "unchecked:" + policy,
                    f"{instance}: unexpected disposition for {claim}")
            groups[instance, policy].append(claim.removeprefix("temporal "))
    require(groups, "empty temporal search")
    available = {instance: properties[" ".join(instance.split()[:2])] for instance, _ in groups}
    return groups, available


# F0017 ML-S covers these instances without building their entire state graphs.
RANKED = {"four": "State::state_constraint", "five": "State::ring_constraint",
          "six": "State::ring_constraint"}


def ranked(spec: str, model: str) -> bool:
    return spec == "specs/ewd998.spock" and model in RANKED


def invocation(instance: str, policy: str, names: list[str]) -> dict:
    spec, model = instance.split()[:2]
    if ranked(spec, model):
        cmd = ["target/release/spock", "prove", spec, "--model", model, "--json", "--ignore-expect",
               "--no-cache", "--workers", "4", "--timeout", "10", "--solver", "z3"]
    else:
        cmd = ["target/release/spock", "check", spec, "--model", model, *OPTIONS]
    return dict(instance=instance, policy=policy, names=names, command=cmd, timeout=SECONDS)


def capture(instance: str, policy: str, names: list[str]) -> dict:
    record = invocation(instance, policy, names)
    try:
        run = subprocess.run(record["command"], cwd=ROOT, capture_output=True, timeout=SECONDS)
    except subprocess.TimeoutExpired:
        return dict(record, timed_out=True)
    return dict(record, exit=run.returncode, report=decode(run.stdout))


def outcomes(record: dict, names: list[str], available: set[str]) -> dict[str, str]:
    """Engine observations only. Never promote a partial traversal to success."""
    spec, model = record["instance"].split()[:2]
    require(names and len(names) == len(set(names)) and set(names) <= available,
            f"{spec} {model}: missing or duplicate requests")
    if record.get("timed_out") is True:
        require("report" not in record and "exit" not in record, "ambiguous timeout")
        return dict.fromkeys(names, f"unsupported: wall budget {SECONDS}s exhausted")
    report = record["report"]
    require((report["version"], report["spec"], report["model"]) == (1, spec, model),
            f"{spec} {model}: wrong report identity")
    unchecked = report["unchecked"]
    require(isinstance(unchecked, list) and len(set(unchecked)) == len(unchecked)
            and set(unchecked) <= available, f"invalid unchecked names {unchecked}")
    outcome = report["outcome"]
    kind = outcome["kind"]
    if ranked(spec, model):
        total = report["obligations"]
        require(names == ["State::liveness"] and kind == "proved" and record["exit"] == 0
                and report["passed"] is True and report.get("nonvacuity_checked", True) is True
                and type(total) is int and total > 0 and report["proved"] == total
                and report["failed"] == report["unknown"] == 0
                and not report.get("failures") and not report.get("unknowns") and not unchecked
                and report["assumed"] == [RANKED[model]]
                and report["liveness"]["agree"] == "yes"
                and report["liveness"]["certified"].count("State::liveness") == 1,
                f"{model}: incomplete constrained liveness proof")
        return {"State::liveness": "holds"}
    count = report["distinct"]
    require(type(count) is int and count >= 0, "invalid state count")
    require(report["passed"] is (kind == "ok"), "inconsistent grading")
    if kind == "error":
        cause, message = outcome["cause"], outcome["message"]
        require(cause in {"budget", "limit", "fairness", "empty_init", "undefined"}
                and message.strip() and record["exit"] == (20 if cause == "budget" else 150),
                f"unexpected engine failure: {outcome}")
        if cause == "budget":
            require(count > LIMIT, "premature state budget")
            message = f"{LIMIT} distinct states"
        return dict.fromkeys(names, f"unsupported: {cause} ({message})")
    require(count > 0 and report.get("seen_set") in {"plain", "packed", "keyed"},
            "no search evidence")
    if kind == "ok":
        require(record["exit"] == 0 and not unchecked and not report["trace"]
                and "name" not in outcome and count <= LIMIT, "incomplete success")
        return dict.fromkeys(names, "holds")
    require(kind == "property" and record["exit"] == 13, f"unexpected stop: {outcome}")
    name = outcome["name"]
    require(name in available and name not in unchecked, "wrong or unchecked violation")
    trace, loop = report["trace"], report.get("back_to")
    require(isinstance(trace, list) and trace and all("state" in step for step in trace)
            and type(loop) is int and 0 <= loop < len(trace), "missing temporal lasso")
    if spec == "specs/replicated_log.spock":
        require(name == "State::convergence", "unexpected log claim")
        replay_log(report)
    return {n: "violated" if n == name else f"unsupported: search stopped at {name}"
            for n in names}


def summarize(groups: dict, available: dict, directory: Path) -> str:
    files = [f"{i:02}.json" for i in range(1, len(groups) + 1)]
    exact("model reports", files, [p.name for p in directory.glob("*.json")])
    rows = ["# Experimental observations and source arguments (F0023 section 6).",
            "# report | policy | model instance | property | result | evidence"]
    counts = Counter()
    for filename, ((instance, policy), names) in zip(files, groups.items(), strict=True):
        record = decode((directory / filename).read_text())
        for key, value in invocation(instance, policy, names).items():
            require(record[key] == value, f"{filename}: wrong {key}")
        results = outcomes(record, names, available[instance])
        exact(instance, names, results)
        report = record.get("report", {})
        evidence = (f"ranking {report['proved']}/{report['obligations']} under {report['assumed'][0]}"
                    if "obligations" in report else f"distinct {report.get('distinct', '-')}")
        case = {("specs/aba_asyn_byz.spock", "four"): aba_terminals,
                ("specs/mc_reachability.spock", "graph_7"): graph_seven}.get(
                    tuple(instance.split()[:2]))
        if case:
            checked = case()
            exact(instance, names, checked)
            for name, result in results.items():
                require(result.startswith("unsupported:") or checked[name] == result,
                        f"{instance}: conflicting result for {name}")
            bfs = report.get("outcome", {"kind": "timeout"})
            reason = bfs.get("cause", bfs["kind"])
            require(reason in {"budget", "limit", "timeout", "ok", "property"},
                    f"{instance}: unexpected search error {bfs}")
            evidence = f"source argument {case.__name__}, BFS {reason}, {evidence}"
            results = checked
        elif "violated" in results.values():
            require(report["spec"] == "specs/replicated_log.spock", "unreplayed violation")
            evidence += ", fair cycle replayed"
        for name, result in results.items():
            counts[policy, result.partition(":")[0]] += 1
            rows.append(f"{filename} | {policy} | {instance} | {name} | {result} | {evidence}")
    print(f"{len(rows)-2} temporal requests: {dict(counts)}")
    return "\n".join(rows) + "\n"


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--experimental", action="store_true", required=True)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    groups, available = requests()
    args.output.mkdir(parents=True, exist_ok=False)
    revision = subprocess.check_output(["git", "rev-parse", "HEAD", "HEAD:spock"], text=True)
    head, tree = revision.splitlines()
    binary = ROOT / "target/release/spock"
    solver = subprocess.check_output(["z3", "--version"], text=True).strip()
    provenance = [solver, f"commit {head}", f"spock tree {tree}",
                  f"spock sha256 {sha256(binary.read_bytes()).hexdigest()}",
                  f"inventory sha256 {sha256(SNAPSHOT.read_bytes()).hexdigest()}"]
    (args.output / "provenance.txt").write_text("\n".join(provenance) + "\n")
    failures = []
    for index, ((instance, policy), names) in enumerate(groups.items(), 1):
        print(f"{index}/{len(groups)} {instance} {names}", flush=True)
        try:
            record = capture(instance, policy, names)
            (args.output / f"{index:02}.json").write_text(json.dumps(record) + "\n")
            report = record.get("report", {})
            print(report.get("outcome", "timeout"), report.get("distinct"), report.get("unchecked"),
                  flush=True)
        except (OSError, ValueError) as error:
            failures.append(f"{instance}: {error}")
    require(not failures, "\n".join(failures))
    summary = summarize(groups, available, args.output)
    (args.output / "results.txt").write_text(summary)


if __name__ == "__main__":
    main()
