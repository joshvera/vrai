"""Experimental F0004 observations for the four_accounts bank_cap8 model."""

# Call representation, serial evaluator and log encoding adapted from #199
# (research/concurrent-observations/observations.py at 667edcb).
import argparse
import json
import subprocess
from collections import Counter
from collections.abc import Iterator
from dataclasses import asdict, dataclass
from itertools import combinations, permutations, product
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
    folder.mkdir(parents=True, exist_ok=True)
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
                lines[call.id] = "omitted"
                continue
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


def schedules(left: str, right: str) -> Iterator[str]:
    """Shuffle two fixed sequences. Uppercase invokes, lowercase returns."""
    size = 2 * (len(left) + len(right))
    for positions in combinations(range(size), 2 * len(left)):
        a, b = (iter("".join(k + k.lower() for k in side)) for side in (left, right))
        yield "".join(next(a) if i in positions else next(b) for i in range(size))


def history(events: str, u: int, v: int, audit: int, join: int) -> History:
    results = {
        "U": Deposit("A", 1, u),
        "V": Deposit("A", 1, v),
        "R": Snapshot(audit, 0, audit=True),
        "B": Deposit("B", 1, 1),
        "F": Deposit("A", 1, None),
    }
    calls = tuple(
        Call(
            k, "left" if k in "URF" else "right", i, events.index(k.lower()), results[k]
        )
        for i, k in enumerate(events)
        if k.isupper()
    )
    return calls + (
        Call(
            "J",
            "final",
            len(events),
            len(events) + 1,
            Snapshot(join, int("B" in events)),
        ),
    )


def cases() -> Iterator[tuple[str, History]]:
    for events in schedules("R", "V"):
        for read, join in product(range(2), repeat=2):
            yield f"{events}-{read}-{join}", history(events, 1, 1, read, join)
    for left, right in [("U", "V"), ("UR", "V"), ("UR", "VB")]:
        for events in schedules(left, right):
            for u, v, read, join in product(
                (1, 2), (1, 2), (1, 2) if "R" in left else (0,), (1, 2)
            ):
                yield (
                    f"{events}-{u}{v}-{read}-{join}",
                    history(events, u, v, read, join),
                )


@dataclass(frozen=True)
class Replay:
    command: list[str]
    root: Path

    def run(self, name: str, calls: History, *, limited: bool = False) -> str:
        folder = self.root / name
        logs = emit(calls, folder)
        orders = enumerate_orders(calls)
        (folder / "history.json").write_text(
            json.dumps(
                {"calls": [asdict(c) for c in calls], "orders": orders}, indent=2
            )
            + "\n"
        )
        flags = ["--max-states", "1"] if limited else []
        run = subprocess.run(
            self.command + flags + logs, capture_output=True, text=True
        )
        (folder / "report.json").write_text(run.stdout)
        if run.stderr:
            print(run.stderr)
        report = json.loads(run.stdout)
        outcome = report["outcome"]
        result = run.returncode, outcome["kind"]
        if report["search"] != "breadth_first" or report["strict"]["probes"]:
            raise ValueError(f"{name}: unexpected search or probes")
        if (
            limited
            and result == (150, "error")
            and "more than 1 states" in outcome.get("message", "")
        ):
            return "limit"
        if result not in [(0, "matches"), (14, "diverges")]:
            raise ValueError(f"{name}: unexpected {result} {outcome}")
        expected = "matches" if None in orders.values() else "diverges"
        return "agreement" if result[1] == expected else result[1]


def minimize(replay: Replay, name: str, calls: History, difference: str) -> History:
    # Preserve the observed join, times, results and direction of disagreement.
    for size in range(len(calls) - 1):
        for subset in combinations(calls[:-1], size):
            trial = subset + calls[-1:]
            path = name + "/" + "".join(c.id for c in trial)
            if replay.run(path, trial) == difference:
                return trial
    return calls


def controls(replay: Replay) -> None:
    # Hand-derived orders guard against common errors in both encodings.
    examples = [
        (history("RrVv", 1, 1, 1, 1), {"RVJ": "R"}),
        (history("RVrv", 1, 1, 1, 1), {"RVJ": "R", "VRJ": None}),
        (history("UVvu", 1, 2, 0, 2), {"UVJ": None, "VUJ": "V"}),
        (history("UVvu", 1, 1, 0, 2), {"UVJ": "V", "VUJ": "U"}),
        (history("UVvu", 1, 2, 0, 1), {"UVJ": "J", "VUJ": "V"}),
    ]
    for calls, expected in examples:
        if enumerate_orders(calls) != expected:
            raise ValueError(f"wrong orders for {calls}")

    # Keep the omitted ordinal before U, even though F has no log row.
    refusal = history("FBfUbu", 1, 1, 0, 1)
    projected = refusal[1:]
    if (
        None in enumerate_orders(refusal).values()
        or None not in enumerate_orders(projected).values()
        or replay.run("projection", refusal) != "matches"
    ):
        raise ValueError("expected only the projection to match")
    # Drop the other calls and observe their absence at the barrier.
    minimal = history("Ff", 1, 1, 0, 0)
    if replay.run("projection-minimal", minimal) != "matches":
        raise ValueError("expected a match after omitting the only refusal")
    print("projection: full illegal, projected legal, strict 0 matches (inconclusive)")
    overlap = history("UBbu", 1, 1, 0, 1)
    if (
        list(enumerate_orders(overlap).values()) != [None, None]
        or replay.run("unlimited", overlap) != "agreement"
        or replay.run("limit", overlap, limited=True) != "limit"
    ):
        raise ValueError("expected unlimited match and one-state exhaustion")
    print("limit: 2/2 legal, unlimited 0 matches, bounded 150 error (inconclusive)")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--experimental",
        required=True,
        action="store_true",
        help="enable experimental bounded differential",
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
    replay = Replay(
        [
            args.spock,
            "trace",
            str(model),
            "--model",
            "four_accounts",
            "--strict",
            "--json",
        ],
        args.output,
    )
    controls(replay)
    counts: Counter[tuple[int, bool]] = Counter()
    differences = 0
    for index, (label, calls) in enumerate(cases()):
        # Event strings differing only in case collide on macOS.
        name = f"{index:04}-{label}"
        result = replay.run(name, calls)
        legal = None in enumerate_orders(calls).values()
        counts[len(calls) - 1, legal] += 1
        if result != "agreement":
            differences += 1
            smallest = minimize(replay, name, calls, result)
            print(f"{name}: unexpected {result}, minimal {smallest}")
    for size in (2, 3, 4):
        print(f"{size} calls: legal={counts[size, True]} illegal={counts[size, False]}")
    print(f"ordinary={counts.total()} disagreements={differences}")
    if differences or counts.total() != 1432:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
