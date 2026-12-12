"""Experimental F0004 observations for the four_accounts bank_cap8 model."""

import argparse
import json
import subprocess
from dataclasses import dataclass
from itertools import permutations
from pathlib import Path

PIN = "3c672a881c9f5ded920aeb90b56f5dba8e2634f0"
LANES = ("prefix", "left", "right", "final")


@dataclass(frozen=True)
class Deposit:
    account: str
    amount: int
    returned: int | None  # None is an observed cap refusal


@dataclass(frozen=True)
class Snapshot:
    a: int
    b: int
    audit: bool = False  # Otherwise the join stutter.

    def balances(self) -> dict[str, int]:
        return {"A": self.a, "B": self.b, "C": 0, "D": 0}


@dataclass(frozen=True)
class Call:
    id: str
    lane: str
    start: int
    end: int
    observation: Deposit | Snapshot


History = tuple[Call, ...]


def mask(result: int | None) -> History:
    return (
        Call("S", "prefix", 1, 2, Deposit("A", 2, 2)),
        Call("T", "prefix", 3, 4, Deposit("A", 2, 4)),
        Call("X", "left", 5, 10, Deposit("B", 1, 1)),
        Call("Y", "right", 6, 7, Deposit("A", 1, 5)),
        Call("Z", "right", 8, 9, Deposit("A", 2, 7)),
        Call("J", "final", 11, 12, Snapshot(7, 1)),
        Call("P", "final", 13, 14, Deposit("A", 2, result)),
    )


def collision(lost: bool) -> History:
    balance = 1 if lost else 2
    return (
        Call("U", "left", 1, 3 if lost else 4, Deposit("A", 1, 1)),
        Call("V", "right", 2, 4 if lost else 3, Deposit("A", 1, balance)),
        Call("J", "final", 5, 6, Snapshot(balance, 0)),
    )


def read(overlap: bool) -> History:
    return (
        Call("R", "left", 1, 3 if overlap else 2, Snapshot(1, 0, audit=True)),
        Call("W", "right", 2 if overlap else 3, 4, Deposit("A", 1, 1)),
        Call("J", "final", 5, 6, Snapshot(1, 0)),
    )


# F is wrongly refused even at zero. L tests the gap in the left clock.
REFUSAL = (
    Call("F", "left", 1, 3, Deposit("A", 1, None)),
    Call("B", "right", 2, 5, Deposit("B", 1, 1)),
    Call("L", "left", 4, 6, Deposit("A", 1, 1)),
    Call("J", "final", 7, 8, Snapshot(1, 1)),
)


def conflict(order: History) -> str | None:
    """First incompatible result in one serial execution of the pinned actions."""
    balances = Snapshot(0, 0).balances()
    for call in order:
        obs = call.observation
        if isinstance(obs, Snapshot):
            if obs.balances() != balances:
                return call.id
        else:
            new = balances[obs.account] + obs.amount
            if new <= 8:
                balances[obs.account] = new
            if obs.returned != (new if new <= 8 else None):
                return call.id
    return None


def enumerate_orders(history: History) -> dict[str, str | None]:
    # Independent of the emitted logs. These lanes have no overlapping local calls.
    edges = [
        (a, b)
        for a in history
        for b in history
        if a.end < b.start or (a.lane == b.lane and a.start < b.start)
    ]
    return {
        "".join(c.id for c in order): conflict(order)
        for order in permutations(history)
        if all(order.index(a) < order.index(b) for a, b in edges)
    }


def emit(history: History, folder: Path) -> list[str]:
    folder.mkdir(exist_ok=True)
    logs = {
        lane: [
            {"state": {"bal": Snapshot(0, 0).balances()} if lane == "prefix" else {}}
        ]
        for lane in LANES
    }
    lines = {}
    for call in sorted(history, key=lambda c: c.end):
        obs = call.observation
        clock = {
            lane: sum(c.lane == lane and c.end < call.start for c in history)
            for lane in LANES
        }
        clock[call.lane] += 1
        if isinstance(obs, Snapshot):
            event = (
                {"action": "State::audit", "args": []}
                if obs.audit
                else {"stutter": True}
            )
            event.update(state={"bal": obs.balances()}, clock=clock)
        else:
            event = {"action": "State::deposit", "args": [obs.account, obs.amount]}
            if obs.returned is None:
                if call.lane != "final":
                    lines[call.id] = "omitted"
                    continue
                event.update(refused=True)
            else:
                event.update(state={f"bal[{obs.account}]": obs.returned}, clock=clock)
        logs[call.lane].append(event)
        lines[call.id] = [call.lane, len(logs[call.lane])]
    (folder / "lines.json").write_text(json.dumps(lines, indent=2) + "\n")
    args = []
    for lane, rows in logs.items():
        path = folder / f"{lane}.jsonl"
        path.write_text("".join(json.dumps(row) + "\n" for row in rows))
        args.extend(["--log", f"{lane}={path}"])
    return args


def compare(
    name: str, history: History, expected: tuple[int, int], folder: Path, cmd: list[str]
) -> bool:
    orders = enumerate_orders(history)
    legal = sum(reason is None for reason in orders.values())
    run = subprocess.run(cmd + emit(history, folder), capture_output=True, text=True)
    (folder / "report.json").write_text(run.stdout)
    if run.stderr:
        print(run.stderr)
    report = json.loads(run.stdout)
    outcome = report["outcome"]
    probes = [(p["log"], p["line"], p["verdict"]) for p in report["strict"]["probes"]]
    lines = json.loads((folder / "lines.json").read_text())
    observed = (run.returncode, outcome["kind"])
    valid = (legal, len(orders)) == expected and report["search"] == "breadth_first"
    valid &= probes == ([("final", 3, "passed")] if name == "mask-control" else [])
    valid &= [key for key, line in lines.items() if line == "omitted"] == (
        ["F"] if name == "unjudged" else []
    )
    if name == "limit":
        valid &= observed == (150, "error") and "more than 1 states" in outcome.get(
            "message", ""
        )
        verdict = "inconclusive (search limit)"
    elif name == "unjudged":
        projected = enumerate_orders(tuple(c for c in history if c.id != "F"))
        valid &= observed == (0, "matches") and None in projected.values()
        verdict = "inconclusive (F omitted, projection only)"
    elif legal:
        valid &= observed == (0, "matches")
        verdict = "accept"
    else:
        valid &= observed == (14, "diverges")
        valid &= any(
            lines[key] == [outcome.get("log"), outcome.get("line")]
            for key in orders.values()
            if key is not None
        )
        verdict = "reject"
    detail = " ".join(f"{order}={reason or 'ok'}" for order, reason in orders.items())
    print(
        f"{name}: {legal}/{len(orders)} legal ({detail}) | {run.returncode} "
        f"{outcome['kind']} states={report['states']} probes={probes} | "
        f"{verdict if valid else 'DISCREPANCY'}"
    )
    if not valid:
        print(f"Expected {expected[0]}/{expected[1]} legal and {verdict}. See {folder}")
    return valid


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--experimental",
        action="store_true",
        required=True,
        help="enable experimental fixture comparison",
    )
    parser.add_argument("spock")
    parser.add_argument("testbed")
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    model = args.output / "bank_cap8.spock"
    model.write_bytes(
        subprocess.check_output(
            ["git", "-C", args.testbed, "show", PIN + ":specs/bank/bank_cap8.spock"]
        )
    )
    subprocess.run([args.spock, "--version"], check=True)
    passed = True
    # Hand counts (matching, interval-compatible), independent of both searches.
    for name, history, expected in [
        ("mask", mask(9), (0, 3)),
        ("mask-control", mask(None), (3, 3)),
        ("lost", collision(True), (0, 2)),
        ("lost-control", collision(False), (1, 2)),
        ("future", read(False), (0, 1)),
        ("overlap", read(True), (1, 2)),
        ("unjudged", REFUSAL, (0, 3)),
        ("limit", mask(None), (3, 3)),
    ]:
        cmd = [
            args.spock,
            "trace",
            str(model),
            "--model",
            "four_accounts",
            "--strict",
            "--json",
        ]
        if name == "limit":
            cmd.extend(["--max-states", "1"])
        passed &= compare(name, history, expected, args.output / name, cmd)
    if not passed:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
