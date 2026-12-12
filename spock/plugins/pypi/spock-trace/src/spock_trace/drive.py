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
  ``apply`` are collected too. Some behavior must go through each, in order, and end at the
  state after the call.

One run per seed, each on a fresh system from ``start()``. A failure raises
:class:`DriveFailure`, a :class:`SpockConformanceError`, with the seed
(``SPOCK_DRIVE_SEED=<seed>`` replays it alone), the inputs given, and the run as JSON lines.
``SPOCK_DRIVE_DUMP=<dir>`` writes each run's lines to ``<dir>/<seed>.jsonl``.

``spock trace drive`` runs the loop: it picks the inputs, checks each step and keeps the
coverage. This module only runs the system for it, over the protocol documented in
``crates/spock/src/trace/drive.rs`` (version :data:`PROTOCOL`). The picks are the same as
``spock_trace::drive``'s in Rust for the same seed.
"""

from __future__ import annotations

import json
import os
import subprocess
from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Protocol

from .recorder import Recorder
from .runner import (
    SpockConformanceError,
    SpockProtocolError,
    TraceReport,
    check_trace,
    find_spock_binary,
)
from .trace import sanitize_state

SEED_ENV = "SPOCK_DRIVE_SEED"
DUMP_ENV = "SPOCK_DRIVE_DUMP"
PROTOCOL = 1
"""The version of ``spock trace drive``'s protocol this module speaks."""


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
    ``"conformance"``, ``"refused_enabled"`` or ``"coverage"``. For ``"conformance"``,
    ``report`` is ``check_trace``'s report on ``trace``."""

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
        AssertionError.__init__(
            self,
            f"seed {seed} (replay with {SEED_ENV}={seed}) failed at step {step}: {failure}\n"
            f"inputs: {shown}\n{message}",
        )


@dataclass
class DriveReport:
    """What the runs did: ``seeds_run`` and ``coverage`` as the turmoil runner reports them,
    and the inputs taken, refused and unsupported."""

    seeds_run: int = 0
    coverage: Mapping[str, Any] = field(default_factory=dict)
    steps: int = 0
    refused: int = 0
    unsupported: int = 0
    taken: dict[str, int] = field(default_factory=dict)


@dataclass(frozen=True)
class Gates:
    """Coverage gates over all runs. Stutters count the model's, not refusals."""

    require_all_actions: bool = False
    require_actions: Sequence[str] = ()
    require_all_fields: bool = False
    require_fields: Sequence[str] = ()
    max_stutters: int | None = None

    def flags(self) -> list[str]:
        out = []
        if self.require_all_actions:
            out.append("--require-all-actions")
        if self.require_actions:
            out += ["--require-actions", ",".join(self.require_actions)]
        if self.require_all_fields:
            out.append("--require-all-fields")
        if self.require_fields:
            out += ["--require-fields", ",".join(self.require_fields)]
        if self.max_stutters is not None:
            out += ["--max-stutters", str(self.max_stutters)]
        return out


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
    """Run one fresh system per seed, as ``spock trace drive`` asks, and check each run."""
    args = [str(find_spock_binary(spock_bin)), "trace", "drive", str(spec)]
    args += ["--seeds", f"{seeds.start}..{seeds.stop}", "--steps", str(steps)]
    if model:
        args += ["--model", model]
    if disabled_every:
        args += ["--disabled-every", str(disabled_every)]
    args += gates.flags()
    proc = subprocess.Popen(args, stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, bufsize=1)
    assert proc.stdin is not None
    try:
        return _Serve(proc, start).run()
    except DriveFailure as failed:
        if failed.failure == "conformance" and failed.trace:
            failed.report = check_trace(failed.trace, spec, model=model, spock_bin=spock_bin)
        raise
    finally:
        proc.stdin.close()
        proc.wait()


class _Serve:
    """Answers ``spock trace drive``'s requests until it is done."""

    def __init__(self, proc: subprocess.Popen[str], start: Callable[[], Adapter]) -> None:
        self.proc, self.start = proc, start
        self.system: Adapter | None = None
        self.seed = 0
        self.lines: list[dict[str, Any]] = []

    def run(self) -> DriveReport:
        assert self.proc.stdout is not None
        for raw in self.proc.stdout:
            request = json.loads(raw)
            if "protocol" in request:
                if request["protocol"] != PROTOCOL:
                    raise SpockProtocolError(
                        f"spock trace drive speaks protocol {request['protocol']!r}; "
                        f"this spock-trace speaks {PROTOCOL}"
                    )
            elif "start" in request:
                self._dump()
                self.seed, self.lines = request["start"]["seed"], []
                reply = self._guarded(self._started)
                if "state" in reply:
                    self.lines.append({"state": reply["state"]})
                self._answer(reply)
            elif "apply" in request:
                action, args = request["apply"]["action"], request["apply"]["args"]
                reply = self._guarded(lambda: _apply(self.system, action, args))
                if reply.get("applied") == "took":
                    self.lines.append({"action": action, "args": args, "state": reply["state"]})
                elif reply.get("applied") == "refused":
                    self.lines.append({"stutter": True, "state": reply["state"]})
                self._answer(reply)
            elif "done" in request:
                self._dump()
                return _done(request["done"])
        raise SpockProtocolError("spock trace drive exited before it was done", self.proc.wait())

    def _started(self) -> Mapping[str, Any]:
        self.system = self.start()
        return {"state": sanitize_state(self.system.observe())}

    def _answer(self, message: Mapping[str, Any]) -> None:
        assert self.proc.stdin is not None
        self.proc.stdin.write(json.dumps(message, separators=(",", ":")) + "\n")
        self.proc.stdin.flush()

    @staticmethod
    def _guarded(f: Callable[[], Mapping[str, Any]]) -> Mapping[str, Any]:
        try:
            return f()
        except Exception as err:  # the system failed: spock reports it as a runtime failure
            return {"error": f"{type(err).__name__}: {err}"}

    def _dump(self) -> None:
        folder = os.environ.get(DUMP_ENV)
        if folder and self.lines:
            Path(folder).mkdir(parents=True, exist_ok=True)
            text = "".join(json.dumps(line) + "\n" for line in self.lines)
            (Path(folder) / f"{self.seed}.jsonl").write_text(text)


def _apply(system: Adapter | None, action: str, args: list[Any]) -> Mapping[str, Any]:
    if system is None:
        raise RuntimeError("spock trace drive asked to apply before start")
    hooks = Recorder(sanitize=True).start()
    try:
        applied = system.apply(action, args)
    finally:
        hooks.close()
    saw = [line["state"] for line in hooks.trace.lines()]
    if hasattr(system, "saw"):
        saw += [sanitize_state(s) for s in system.saw()]
    if applied == TOOK:
        reply: dict[str, Any] = {"applied": "took"}
    elif isinstance(applied, Refused):
        reply = {"applied": "refused", "why": applied.why}
    elif isinstance(applied, Unsupported):
        return {"applied": "unsupported", "why": applied.why, "saw": saw}
    else:
        raise TypeError(f"apply returned {applied!r}, not TOOK, Refused or Unsupported")
    reply["state"] = sanitize_state(system.observe())
    reply["saw"] = saw
    return reply


def _done(done: Mapping[str, Any]) -> DriveReport:
    if "failure" in done:
        raise DriveFailure(
            seed=done.get("seed", 0),
            step=done.get("step", 0),
            failure=done["failure"],
            inputs=done.get("inputs", []),
            trace=done.get("trace", ""),
            message=done.get("message", ""),
        )
    return DriveReport(
        seeds_run=done["seeds_run"],
        coverage=done["coverage"],
        steps=done["steps"],
        refused=done["refused"],
        unsupported=done["unsupported"],
        taken=dict(done["taken"]),
    )
