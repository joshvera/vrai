"""Drive a system from its spock spec, a step at a time, with nothing logged inside it (F0022).

An adapter is the system under test as the spec sees it: ``apply(action, args)`` calls the
system's own API for one input and returns ``TOOK``, ``Refused(why)`` or
``Unsupported(why)``, and ``observe()`` reads its state into the model's ``State`` shape (a
dict; a field left out is unknown). ``drive`` runs one fresh system per seed. Each step it
asks the model which inputs are enabled in the states the run could be in, picks one, applies
it, observes, and pushes the step to ``spock trace --session``. The oracle is spock trace's:
some behavior of the model matches every observation.

The picks match ``spock_trace::drive`` in Rust for the same seed: the same inputs, in the
same order, from the same SplitMix64 draws.
"""

from __future__ import annotations

import json
import os
import subprocess
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Callable, Protocol

SEED_ENV = "SPOCK_DRIVE_SEED"
DUMP_ENV = "SPOCK_DRIVE_DUMP"


@dataclass(frozen=True)
class Refused:
    """The system refused the input and changed nothing, as a guard of its own."""

    why: str = ""


@dataclass(frozen=True)
class Unsupported:
    """The adapter can't give this input; the run goes on without it."""

    why: str = ""


TOOK = "took"
Applied = Any  # TOOK | Refused | Unsupported


class Adapter(Protocol):
    def apply(self, action: str, args: list) -> Applied: ...

    def observe(self) -> dict: ...


class DriveFailure(AssertionError):
    """A failed run: its seed (``SPOCK_DRIVE_SEED`` replays it), the inputs, the trace as
    JSON lines for ``spock trace SPEC -``, and spock's report when it has one."""

    def __init__(self, seed, step, why, inputs, trace, report=None, message=""):
        self.seed, self.step, self.why = seed, step, why
        self.inputs, self.trace, self.report = inputs, trace, report
        shown = ", ".join(f"{i['action']}{json.dumps(i['args'])}" for i in inputs)
        detail = message or json.dumps(report)
        super().__init__(
            f"seed {seed} (replay with {SEED_ENV}={seed}) failed at step {step}: {why}\n"
            f"inputs: {shown}\n{detail}"
        )


@dataclass
class Driven:
    seeds_run: int = 0
    steps: int = 0
    refused: int = 0
    unsupported: int = 0
    taken: dict = field(default_factory=dict)


class SplitMix64:
    MASK = (1 << 64) - 1

    def __init__(self, seed: int):
        self.state = seed & self.MASK

    def next(self) -> int:
        self.state = (self.state + 0x9E3779B97F4A7C15) & self.MASK
        z = self.state
        z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & self.MASK
        z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & self.MASK
        return z ^ (z >> 31)

    def below(self, n: int) -> int:
        zone = self.MASK - self.MASK % n
        while True:
            x = self.next()
            if x < zone:
                return x % n


def find_spock() -> str:
    return os.environ.get("SPOCK_BIN", "spock")


class Session:
    """``spock trace SPEC --model MODEL --session``: one request per line, one answer each."""

    def __init__(self, spec: str | Path, model: str | None, spock: str | None = None):
        args = [spock or find_spock(), "trace", str(spec), "--session"]
        if model:
            args[3:3] = ["--model", model]
        self.proc = subprocess.Popen(
            args, stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, bufsize=1
        )

    def ask(self, request: dict) -> dict:
        self.proc.stdin.write(json.dumps(request) + "\n")
        self.proc.stdin.flush()
        answer = self.proc.stdout.readline()
        if not answer:
            raise RuntimeError(f"spock --session exited ({self.proc.wait()})")
        return json.loads(answer)

    def close(self) -> None:
        self.proc.stdin.close()
        self.proc.wait()


def drive(
    spec: str | Path,
    model: str | None,
    start: Callable[[], Adapter],
    seeds: range = range(20),
    steps: int = 20,
    disabled_every: int | None = None,
    spock: str | None = None,
) -> Driven:
    if os.environ.get(SEED_ENV):
        seed = int(os.environ[SEED_ENV])
        seeds = range(seed, seed + 1)
    session = Session(spec, model, spock)
    try:
        listed = session.ask({"inputs": True})
        if listed.get("outcome", {}).get("kind") != "inputs":
            raise DriveFailure(seeds.start, 0, "spec", [], "", listed)
        inputs = listed["inputs"]
        roles = session.ask({"roles": True})["outcome"]["roles"]
        strict = all(r["seen"] != "hidden" for r in roles.values())
        driven = Driven()
        for seed in seeds:
            _run(session, inputs, strict, start(), seed, steps, disabled_every, driven)
            session.ask({"reset": True})
            driven.seeds_run += 1
        return driven
    finally:
        session.close()


def _run(session, inputs, strict, system, seed, steps, disabled_every, driven):
    rng = SplitMix64(seed)
    lines: list[dict] = []
    given: list[dict] = []

    def fail(step, why, report=None, message=""):
        trace = "\n".join(json.dumps(line) for line in lines)
        return DriveFailure(seed, step, why, given, trace, report, message)

    def push(step, line):
        lines.append(line)
        answer = session.ask({"push": line})
        if answer["outcome"]["kind"] != "took":
            raise fail(step, "diverged", answer)

    push(0, {"state": system.observe()})
    live = [True] * len(inputs)
    probes = [{"action": i["action"], "args": i["args"]} for i in inputs]
    for step in range(1, steps + 1):
        answers = session.ask({"enableds": probes})
        if answers["outcome"]["kind"] != "answers":
            raise fail(step, "diverged", answers)
        holds = [a["outcome"].get("holds") for a in answers["answers"]]
        on = [i for i in range(len(inputs)) if live[i] and holds[i] != "none"]
        off = [i for i in range(len(inputs)) if live[i] and holds[i] == "none"]
        probe_off = bool(off) and disabled_every is not None and rng.below(disabled_every) == 0
        pool = off if probe_off or not on else on
        if not pool:
            break
        i = pool[rng.below(len(pool))]
        given.append(inputs[i])
        action, args = inputs[i]["action"], inputs[i]["args"]
        applied = system.apply(action, args)
        if applied == TOOK:
            push(step, {"action": action, "args": args, "state": system.observe()})
            driven.steps += 1
            driven.taken[action] = driven.taken.get(action, 0) + 1
        elif isinstance(applied, Refused):
            if strict and holds[i] == "all":
                raise fail(
                    step,
                    "refused_enabled",
                    message=f"the system refused {action}{json.dumps(args)} ({applied.why}), "
                    "which the model enables in every state the run could be in",
                )
            # A refusal changes nothing: the state after is the state before.
            push(step, {"stutter": True, "state": system.observe()})
            driven.refused += 1
        elif isinstance(applied, Unsupported):
            live[i] = False
            driven.unsupported += 1
        else:
            raise TypeError(f"apply returned {applied!r}, not TOOK, Refused or Unsupported")
    finish = session.ask({"finish": True})
    _dump(seed, lines)
    if finish["outcome"]["kind"] != "matches":
        raise fail(steps, "diverged", finish)


def _dump(seed, lines):
    folder = os.environ.get(DUMP_ENV)
    if folder:
        Path(folder).mkdir(parents=True, exist_ok=True)
        text = "".join(json.dumps(line) + "\n" for line in lines)
        (Path(folder) / f"{seed}.jsonl").write_text(text)
