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

import dataclasses
import inspect
import json
import os
import subprocess
import sys
from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Protocol, TextIO

from .recorder import Recorder
from .runner import (
    SpockConformanceError,
    SpockProtocolError,
    TraceReport,
    check_trace,
    find_spock_binary,
)
from .trace import _is_dataclass_instance, _is_namedtuple, _snapshot_state, sanitize_state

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
    state = system.observe()
    # A scalar would sanitize to {} and become a valid-looking refusal stutter.
    if isinstance(applied, Refused) and isinstance(state, (bool, int, float, str)):
        raise TypeError("observe must return a state object after refusal")
    reply["state"] = sanitize_state(state)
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


# Stdio workers for spock test and spock trace drive.
@dataclass(frozen=True)
class DriveContext:
    """Per-run metadata supplied by `spock test` / `spock trace drive` on `reset`."""

    run: int = 0
    seed: int = 0
    faults: Mapping[str, Any] = dataclasses.field(default_factory=dict)


ResetFn = Callable[..., Any]
StepFn = Callable[[str, list[Any]], Any]
StateExtractor = Callable[[Any], Any]


def strip_action_prefix(action: str) -> str:
    """Strip any `State::` / module qualifier from a Spock action name."""
    return action.rsplit("::", 1)[-1]


def _accepts_argument(fn: Callable[..., Any]) -> bool:
    try:
        sig = inspect.signature(fn)
    except (TypeError, ValueError):
        return True
    for param in sig.parameters.values():
        if param.kind in (
            inspect.Parameter.POSITIONAL_ONLY,
            inspect.Parameter.POSITIONAL_OR_KEYWORD,
            inspect.Parameter.VAR_POSITIONAL,
        ):
            return True
    return False


def _call_reset(fn: ResetFn, ctx: DriveContext) -> Any:
    if _accepts_argument(fn):
        return fn(ctx)
    return fn()


def _extract_object_state(obj: Any, state: StateExtractor | None) -> Any:
    if state is not None:
        return state(obj)
    snap_fn = getattr(obj, "snapshot", None)
    if callable(snap_fn):
        return snap_fn()
    if isinstance(obj, Mapping) or _is_dataclass_instance(obj) or _is_namedtuple(obj):
        return obj
    raise TypeError(
        f"spock-trace drive: cannot extract state from {type(obj).__name__}; "
        "define a .snapshot() method or pass state=..."
    )


def drive_stdio(
    reset: ResetFn,
    step: StepFn,
    *,
    stdin: TextIO | None = None,
    stdout: TextIO | None = None,
    sanitize: bool = True,
    strip_prefix: bool = True,
) -> int:
    """Run the `spock test` (`mode = drive`) line-delimited JSON stdio loop.

    Protocol (one JSON object per line):
      -> {"op":"reset","run":0,"seed":0,"faults":{}}   <- {"state":{...}}
      -> {"op":"step","action":"State::foo","args":[]} <- {"state":{...}}
      -> {"op":"quit"}                                  (exits 0)

    Exceptions raised by `reset` or `step` are caught and returned as
    `{"error": "..."}` so the persistent worker stays alive across runs and
    shrinking probes.
    """
    in_stream = sys.stdin if stdin is None else stdin
    out_stream = sys.stdout if stdout is None else stdout
    has_reset = False

    def _write(payload: Mapping[str, Any]) -> None:
        out_stream.write(json.dumps(payload, allow_nan=False, separators=(",", ":")) + "\n")
        out_stream.flush()

    for raw in in_stream:
        line = raw.strip()
        if not line:
            continue
        try:
            req = json.loads(line)
        except json.JSONDecodeError as exc:
            _write({"error": f"invalid JSON request: {exc}"})
            continue
        if not isinstance(req, Mapping):
            _write({"error": "request must be a JSON object"})
            continue

        op = req.get("op")
        if op == "quit":
            return 0
        if op == "reset":
            raw_faults = req.get("faults")
            faults: Mapping[str, Any] = dict(raw_faults) if isinstance(raw_faults, Mapping) else {}
            ctx = DriveContext(
                run=int(req.get("run", 0)),
                seed=int(req.get("seed", 0)),
                faults=faults,
            )
            try:
                raw_state = _call_reset(reset, ctx)
                snap = _snapshot_state(raw_state, "drive.reset", sanitize=sanitize)
                has_reset = True
            except Exception as exc:
                _write({"error": str(exc)})
                continue
            _write({"state": snap})
        elif op == "step":
            if not has_reset:
                _write({"error": "step received before reset"})
                continue
            raw_action = req.get("action")
            if not isinstance(raw_action, str) or not raw_action:
                _write({"error": f"invalid action: {raw_action!r}"})
                continue
            action = strip_action_prefix(raw_action) if strip_prefix else raw_action
            raw_args = req.get("args", [])
            if not isinstance(raw_args, Sequence) or isinstance(raw_args, (str, bytes, bytearray)):
                _write({"error": f"args must be a list, got {type(raw_args).__name__}"})
                continue
            args = list(raw_args)
            try:
                raw_state = step(action, args)
                snap = _snapshot_state(raw_state, f"drive.step({action})", sanitize=sanitize)
            except Exception as exc:
                _write({"error": str(exc)})
                continue
            _write({"state": snap})
        else:
            _write({"error": f"unknown op: {op!r}"})

    return 0


def drive_object(
    factory: Callable[..., Any],
    *,
    state: StateExtractor | None = None,
    actions: Mapping[str, Callable[..., Any]] | None = None,
    stdin: TextIO | None = None,
    stdout: TextIO | None = None,
    sanitize: bool = True,
    strip_prefix: bool = True,
) -> int:
    """Drive a stateful Python object class over the `mode = drive` JSON stdio protocol.

    On each `reset`, calls `factory(ctx)` (or `factory()` if it takes no arguments)
    to construct a fresh system instance, then returns `state(instance)` (defaulting
    to `instance.snapshot()`).

    On each `step`, dispatches `action` (with `State::` stripped by default) via
    `actions[action](instance, *args)` if provided, otherwise `getattr(instance, action)(*args)`,
    and returns the post-step state snapshot.
    """
    current: list[Any] = [None]
    action_map = dict(actions) if actions is not None else None

    def _reset(ctx: DriveContext) -> Any:
        instance = _call_reset(factory, ctx)
        current[0] = instance
        return _extract_object_state(instance, state)

    def _step(action: str, args: list[Any]) -> Any:
        instance = current[0]
        if action_map is not None:
            handler = action_map.get(action)
            if handler is None:
                raise KeyError(f"unknown action: {action}")
            result = handler(instance, *args)
        else:
            if action.startswith("_"):
                raise ValueError(f"disallowed private action: {action}")
            method = getattr(instance, action, None)
            if not callable(method):
                raise AttributeError(f"unknown action {action!r} on {type(instance).__name__}")
            result = method(*args)
        if state is None and result is not None and (
            isinstance(result, Mapping) or _is_dataclass_instance(result) or _is_namedtuple(result)
        ):
            return result
        return _extract_object_state(instance, state)

    return drive_stdio(
        _reset,
        _step,
        stdin=stdin,
        stdout=stdout,
        sanitize=sanitize,
        strip_prefix=strip_prefix,
    )
