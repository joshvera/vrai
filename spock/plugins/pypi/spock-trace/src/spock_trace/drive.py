"""Drive a system from its spec through an adapter, with nothing logged inside it (F0022).

The recorder checks a run the system logged. ``drive`` makes the run instead: the model picks
each input, an adapter gives it to the system through its own API, and the adapter reads the
state back through getters. The oracle is the same as ``check_trace``'s: some behavior of the
model matches every observation.

An adapter has two methods, and an optional third:

- ``apply(action, args)`` calls the system for one input and returns ``TOOK``,
  ``Refused(why)`` (the system's own guard; nothing changed) or ``Unsupported(why)`` (this
  adapter can't give that input; the run goes on without it).
- ``observe()`` reads the state, in the shape of the model's ``State``.
- ``saw()``, if present, returns states the adapter saw during the last ``apply`` (from a
  listener, say). States the system reports with ``emit_observe``/``emit_step`` during
  ``apply`` are collected too. Each must be a state some behavior passes through between the
  state before the call and the state after it.

One run per seed, each on a fresh system from ``start()``. A failure raises
:class:`DriveFailure`, a :class:`SpockConformanceError`, with the seed
(``SPOCK_DRIVE_SEED=<seed>`` replays it alone), the inputs given, and the run as JSON lines.
``SPOCK_DRIVE_DUMP=<dir>`` writes each run's lines to ``<dir>/<seed>.jsonl``.

The picks match ``spock_trace::drive`` in Rust for the same seed: the same inputs, in the same
order, from the same SplitMix64 draws.

The session it speaks to (``spock trace SPEC --session``) is plumbing for this module, with a
version of its own (:data:`PROTOCOL`); tests use ``drive``.
"""

from __future__ import annotations

import dataclasses
import json
import os
import subprocess
from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Protocol

from .coverage import CoverageTracker
from .recorder import Recorder
from .runner import (
    EXIT_FOR_KIND,
    SpockConformanceError,
    SpockProtocolError,
    TraceReport,
    _extract_ndjson_line,
    _parse_coverage,
    find_spock_binary,
    normalize_outcome,
)
from .trace import sanitize_state

SEED_ENV = "SPOCK_DRIVE_SEED"
DUMP_ENV = "SPOCK_DRIVE_DUMP"
PROTOCOL = 1
"""The version of ``spock trace --session`` this module speaks."""


@dataclass(frozen=True)
class Refused:
    """The system refused the input and changed nothing, as a guard of its own."""

    why: str = ""


@dataclass(frozen=True)
class Unsupported:
    """The adapter can't give this input; the run goes on without it."""

    why: str = ""


TOOK = "took"


class Adapter(Protocol):
    def apply(self, action: str, args: list[Any]) -> Any: ...

    def observe(self) -> Any: ...


class DriveFailure(SpockConformanceError):
    """A failed run. ``failure`` is ``"spec"``, ``"runtime"`` (the adapter raised),
    ``"conformance"``, ``"refused_enabled"`` or ``"coverage"``. ``report`` is spock's verdict
    when there is one."""

    def __init__(
        self,
        *,
        seed: int,
        step: int,
        failure: str,
        inputs: Sequence[Mapping[str, Any]],
        trace: str,
        report: TraceReport | None = None,
        message: str = "",
    ) -> None:
        self.seed, self.step, self.failure = seed, step, failure
        self.inputs, self.trace, self.report = list(inputs), trace, report
        shown = ", ".join(f"{i['action']}{json.dumps(i['args'])}" for i in inputs)
        detail = message or (report.summary() if report is not None else "")
        AssertionError.__init__(
            self,
            f"seed {seed} (replay with {SEED_ENV}={seed}) failed at step {step}: {failure}\n"
            f"inputs: {shown}\n{detail}",
        )


@dataclass
class DriveReport:
    """What the runs did: ``seeds_run`` and ``coverage`` as the turmoil runner reports them,
    and the inputs taken, refused and unsupported."""

    seeds_run: int = 0
    coverage: CoverageTracker = field(default_factory=CoverageTracker)
    steps: int = 0
    refused: int = 0
    unsupported: int = 0
    taken: dict[str, int] = field(default_factory=dict)


@dataclass(frozen=True)
class Gates:
    """Coverage gates over all runs, as ``CoverageTracker.check`` takes them. Stutters count
    the model's, not refusals, which the drive gives as stutter lines."""

    require_all_actions: bool = False
    require_actions: Sequence[str] = ()
    require_all_fields: bool = False
    require_fields: Sequence[str] = ()
    max_stutters: int | None = None

    def any(self) -> bool:
        return (
            self.require_all_actions
            or bool(self.require_actions)
            or self.require_all_fields
            or bool(self.require_fields)
            or self.max_stutters is not None
        )


class SplitMix64:
    """The walk's generator (``spock_engine::walk::Rng``), the same in every language."""

    MASK = (1 << 64) - 1

    def __init__(self, seed: int) -> None:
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


def _report(doc: Mapping[str, Any], ndjson: str = "") -> TraceReport:
    """A session's report as a ``TraceReport``. The session gives the fork's report version,
    not the v1 that ``check_trace`` reads, with the same fields."""
    outcome = normalize_outcome(doc["outcome"])
    kind = outcome["kind"]
    line = outcome.get("line")
    return TraceReport(
        version=int(doc.get("version", 0)),
        spec=str(doc.get("spec", "")),
        model=doc.get("model") if isinstance(doc.get("model"), str) else None,
        trace=str(doc.get("trace", "")),
        outcome=outcome,
        states=int(doc.get("states", 0)),
        matched=int(doc.get("matched", 0)),
        most=int(doc.get("most", 0)),
        generated=int(doc.get("generated", 0)),
        seconds=float(doc.get("seconds", 0.0)),
        behavior=tuple(doc.get("behavior", ())),
        coverage=_parse_coverage(doc.get("coverage")),
        exit_code=EXIT_FOR_KIND.get(kind, 150),
        observed_fail_step=_extract_ndjson_line(ndjson, line) if kind == "diverges" else None,
    )


class _Session:
    """``spock trace SPEC --model MODEL --session``: one request per line, one answer each."""

    def __init__(self, spec: Path, model: str | None, spock_bin: str | Path | None) -> None:
        args = [str(find_spock_binary(spock_bin)), "trace", str(spec), "--session"]
        if model:
            args += ["--model", model]
        self.proc = subprocess.Popen(
            args, stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, bufsize=1
        )

    def ask(self, request: Mapping[str, Any]) -> dict[str, Any]:
        assert self.proc.stdin is not None and self.proc.stdout is not None
        self.proc.stdin.write(json.dumps(request, separators=(",", ":")) + "\n")
        self.proc.stdin.flush()
        answer = self.proc.stdout.readline()
        if not answer:
            raise SpockProtocolError("spock trace --session exited", self.proc.wait())
        return json.loads(answer)

    def exited(self) -> bool:
        return self.proc.poll() is not None

    def close(self) -> None:
        assert self.proc.stdin is not None
        self.proc.stdin.close()
        self.proc.wait()


def drive(
    spec: str | Path,
    start: Callable[[], Adapter],
    *,
    model: str | None = None,
    seeds: range = range(20),
    steps: int = 20,
    disabled_every: int | None = None,
    gates: Gates = Gates(),
    spock_bin: str | Path | None = None,
) -> DriveReport:
    """Run one fresh system per seed and check each run against the model as it goes."""
    if os.environ.get(SEED_ENV):
        seed = int(os.environ[SEED_ENV])
        seeds = range(seed, seed + 1)
    session = _Session(Path(spec), model, spock_bin)
    try:
        version = session.ask({"protocol": True})["outcome"].get("version")
        if session.exited():
            raise SpockProtocolError(f"spock trace --session could not load {spec}", session.proc.returncode)
        if version != PROTOCOL:
            raise SpockProtocolError(
                f"spock trace --session speaks protocol {version!r}; this spock-trace speaks {PROTOCOL}"
            )
        listed = session.ask({"inputs": True})
        if listed["outcome"]["kind"] != "inputs":
            raise DriveFailure(
                seed=seeds.start, step=0, failure="spec", inputs=[], trace="",
                report=_report(listed),
            )
        roles = session.ask({"roles": True})["outcome"]["roles"]
        run = _Run(session, listed["inputs"], all(r["seen"] != "hidden" for r in roles.values()))
        report = DriveReport()
        for seed in seeds:
            run.one(start(), seed, steps, disabled_every, report)
            session.ask({"reset": True})
            report.seeds_run += 1
        if gates.any():
            result = report.coverage.check(**dataclasses.asdict(gates))
            if not result.ok:
                raise DriveFailure(
                    seed=seeds.start, step=0, failure="coverage", inputs=[], trace="",
                    message=result.message,
                )
        return report
    finally:
        session.close()


class _Run:
    def __init__(self, session: _Session, inputs: list[dict[str, Any]], strict: bool) -> None:
        self.session, self.inputs, self.strict = session, inputs, strict
        self.probes = [{"action": i["action"], "args": i["args"]} for i in inputs]

    def one(
        self,
        system: Adapter,
        seed: int,
        steps: int,
        disabled_every: int | None,
        report: DriveReport,
    ) -> None:
        rng = SplitMix64(seed)
        lines: list[dict[str, Any]] = []
        given: list[dict[str, Any]] = []
        refusals = 0

        def fail(step: int, failure: str, doc: Mapping[str, Any] | None = None, message: str = ""):
            trace = "".join(json.dumps(line) + "\n" for line in lines)
            return DriveFailure(
                seed=seed, step=step, failure=failure, inputs=given, trace=trace,
                report=_report(doc, trace) if doc is not None else None, message=message,
            )

        def call(step: int, method: Callable[..., Any], *args: Any) -> Any:
            try:
                return method(*args)
            except Exception as err:
                raise fail(step, "runtime", message=f"{type(err).__name__}: {err}") from err

        def push(step: int, line: dict[str, Any]) -> None:
            lines.append(line)
            answer = self.session.ask({"push": line})
            if answer["outcome"]["kind"] != "took":
                raise fail(step, "conformance", answer)

        push(0, {"state": sanitize_state(call(0, system.observe))})
        live = [True] * len(self.inputs)
        for step in range(1, steps + 1):
            answers = self.session.ask({"enableds": self.probes})
            if answers["outcome"]["kind"] != "answers":
                raise fail(step, "conformance", answers)
            holds = [a["outcome"].get("holds") for a in answers["answers"]]
            on = [i for i, h in enumerate(holds) if live[i] and h != "none"]
            off = [i for i, h in enumerate(holds) if live[i] and h == "none"]
            probe_off = bool(off) and disabled_every is not None and rng.below(disabled_every) == 0
            pool = off if probe_off or not on else on
            if not pool:
                break
            i = pool[rng.below(len(pool))]
            given.append(self.inputs[i])
            action, args = self.inputs[i]["action"], self.inputs[i]["args"]
            hooks = Recorder(sanitize=True).start()
            try:
                applied = call(step, system.apply, action, args)
            finally:
                hooks.close()
            seen = [line["state"] for line in hooks.trace.lines()]
            if hasattr(system, "saw"):
                seen += [sanitize_state(s) for s in call(step, system.saw)]
            end = None
            if seen or not isinstance(applied, Unsupported):
                end = sanitize_state(call(step, system.observe))
            if seen:
                self._inside(step, seen, end, lines, fail, action)
            if applied == TOOK:
                push(step, {"action": action, "args": args, "state": end})
                report.steps += 1
                report.taken[action] = report.taken.get(action, 0) + 1
            elif isinstance(applied, Refused):
                if self.strict and holds[i] == "all":
                    raise fail(
                        step,
                        "refused_enabled",
                        message=f"the system refused {action}{json.dumps(args)} ({applied.why}), "
                        "which the model enables in every state the run could be in",
                    )
                # A refusal changes nothing: the state after is the state before.
                push(step, {"stutter": True, "state": end})
                report.refused += 1
                refusals += 1
            elif isinstance(applied, Unsupported):
                live[i] = False
                report.unsupported += 1
            else:
                raise TypeError(f"apply returned {applied!r}, not TOOK, Refused or Unsupported")
        finish = self.session.ask({"finish": True})
        _dump(seed, lines)
        if finish["outcome"]["kind"] != "matches":
            raise fail(steps, "conformance", finish)
        done = _report(finish)
        if done.coverage is not None:
            stutters = max(0, done.coverage.stutters - refusals)
            done = dataclasses.replace(
                done, coverage=dataclasses.replace(done.coverage, stutters=stutters)
            )
        report.coverage.record(done)

    def _inside(self, step, seen, end, lines, fail, action) -> None:
        """Check the states seen during a call, in order, and then the state after it: some
        behavior goes through each, from the state before the call, and ends where the call
        left the system. They are checked on a branch and forgotten, so the call's own line
        follows the state before it: the model takes the input to the state after."""
        self.session.ask({"mark": True})
        try:
            for k, state in enumerate([*seen, end]):
                line = {"state": state}
                answer = self.session.ask({"push": line})
                if answer["outcome"]["kind"] != "took":
                    lines.append(line)
                    what = (
                        f"a state seen during {action} is in no behavior of the model"
                        if k < len(seen)
                        else f"the state after {action} doesn't follow from those seen during it"
                    )
                    raise fail(step, "conformance", answer, message=f"{what}:\n" + _report(answer).summary())
        finally:
            self.session.ask({"rewind": True})


def _dump(seed: int, lines: list[dict[str, Any]]) -> None:
    folder = os.environ.get(DUMP_ENV)
    if folder:
        Path(folder).mkdir(parents=True, exist_ok=True)
        text = "".join(json.dumps(line) + "\n" for line in lines)
        (Path(folder) / f"{seed}.jsonl").write_text(text)
