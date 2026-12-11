from __future__ import annotations

import asyncio
import datetime
import logging
import threading
import uuid
from dataclasses import dataclass
from enum import Enum, IntEnum
from pathlib import Path
from typing import NamedTuple

import pytest

import spock_trace
from spock_trace import (
    CoverageTracker,
    SpockConformanceError,
    SpockProtocolError,
    Trace,
    TraceEvent,
    assert_conforms,
    check_trace,
    emit_init,
    emit_step,
    expect,
    sanitize_state,
)

SPEC = Path(__file__).resolve().parents[4] / "examples" / "stock_ledger.spock"


@dataclass
class Snap:
    free: int
    held: int


class SnapTuple(NamedTuple):
    free: int
    held: int


class LedgerWithLogging:
    """Zero Spock imports: uses only stdlib logging."""

    def __init__(self, free: int, logger: logging.Logger, *, drop_credit: bool = False) -> None:
        self.free = free
        self.held = 0
        self.logger = logger
        self.drop_credit = drop_credit
        self.logger.info("init", extra={"free": self.free, "held": self.held, "lock": threading.Lock()})

    def reserve(self) -> None:
        self.free -= 1
        self.held += 1
        self.logger.info("reserve", extra={"free": self.free, "held": self.held})

    def cancel(self) -> None:
        self.held -= 1
        if not self.drop_credit:
            self.free += 1
        self.logger.info("cancel", extra={"free": self.free, "held": self.held})


def test_expect_with_stdlib_logging_and_strict_defaults() -> None:
    with expect(SPEC, model="conserved") as rec:
        ledger = LedgerWithLogging(2, rec.logger())
        ledger.reserve()
        ledger.cancel()


def test_strict_defaults_fail_on_partial_and_show_hint() -> None:
    with pytest.raises(SpockConformanceError) as exc:
        with expect(SPEC, model="conserved") as rec:
            ledger = LedgerWithLogging(2, rec.logger())
            ledger.reserve()

    msg = str(exc.value)
    assert exc.value.report.exit_code == 16
    assert exc.value.report.kind == "coverage"
    assert "coverage errors:" in msg
    assert "State::cancel" in msg
    assert "hint: pass partial=True or fields=False" in msg


def test_partial_opt_out_and_fields_false_and_init_preseed() -> None:
    # partial=True allows missing actions
    with expect(SPEC, model="conserved", partial=True) as rec:
        ledger = LedgerWithLogging(2, rec.logger())
        ledger.reserve()

    # fields=False (action-only mode) + init pre-seed
    with expect(SPEC, model="conserved", fields=False, init={"free": 2, "held": 0}) as rec:
        rec.step("reserve", {"ignored": "field"})
        rec.step("cancel")
        assert rec.trace.lines()[0] == {"state": {}}
        assert rec.trace.lines()[1] == {"action": "reserve", "state": {}}


def test_divergence_rich_diagnostics() -> None:
    with pytest.raises(SpockConformanceError) as exc:
        with expect(SPEC, model="conserved") as rec:
            ledger = LedgerWithLogging(2, rec.logger(), drop_credit=True)
            ledger.reserve()
            ledger.cancel()

    msg = str(exc.value)
    assert exc.value.report.exit_code == 14
    assert exc.value.report.kind == "diverges"
    assert exc.value.report.line == 3
    assert "why:" in msg
    assert "spec expects 2, observed 1" in msg
    assert "trace:" in msg
    assert "3  x cancel" in msg
    assert "<-- diverges here" in msg


def test_invariant_violation_rich_diagnostics() -> None:
    with pytest.raises(SpockConformanceError) as exc:
        with expect(SPEC, model="lost_unit") as rec:
            ledger = LedgerWithLogging(2, rec.logger(), drop_credit=True)
            ledger.reserve()
            ledger.cancel()

    msg = str(exc.value)
    assert exc.value.report.exit_code == 12
    assert exc.value.report.kind == "invariant"
    assert exc.value.report.line == 3
    assert "State::conservation" in msg
    assert "trace:" in msg
    assert "<-- invariant violated" in msg


def test_attach_named_logger_restores_level_and_mapper() -> None:
    log_name = f"spock_trace.test_prose.{uuid.uuid4().hex}"
    logger = logging.getLogger(log_name)
    logger.setLevel(logging.WARNING)
    logger.propagate = False

    def map_prose(record: logging.LogRecord):
        msg = record.getMessage()
        if msg.startswith("started "):
            return ("init", {"free": 2, "held": 0})
        if msg == "reserved one unit":
            return ("step", "reserve", {"free": 1, "held": 1})
        if msg == "canceled one unit":
            return TraceEvent(kind="step", action="cancel", state={"free": 2, "held": 0})
        return None

    with expect(SPEC, model="conserved", loggers=[log_name], log_mapper=map_prose):
        assert logger.level == logging.DEBUG
        logger.debug("unrelated debug noise")
        logger.debug("started warehouse")
        logger.debug("reserved one unit")
        logger.debug("canceled one unit")

    assert logger.level == logging.WARNING
    assert len(logger.handlers) == 0


def test_exception_inside_expect_skips_spock_check() -> None:
    with pytest.raises(RuntimeError, match="boom"):
        with expect(SPEC, model="conserved") as rec:
            rec.init({"free": 2, "held": 0})
            raise RuntimeError("boom")


def test_dataclasses_namedtuples_and_immutability() -> None:
    t = Trace(Snap(2, 0))
    t.step("reserve", SnapTuple(1, 1), [])
    t.step("cancel", {"free": 2, "held": 0}, [])
    report = assert_conforms(t, SPEC, model="conserved")
    assert report.matches

    mutable = {"free": 2, "held": 0}
    t2 = Trace(mutable)
    mutable["free"] = 999
    assert t2.lines()[0]["state"]["free"] == 2

    with pytest.raises(ValueError):
        Trace({"free": float("nan")})
    with pytest.raises(ValueError):
        Trace({"free": float("inf")})
    with pytest.raises(ValueError):
        Trace({"bad": threading.Lock()})


def test_sanitize_state_drops_non_json_and_handles_cycles() -> None:
    class Mode(Enum):
        READY = "ready"

    class Level(IntEnum):
        HIGH = 3

    @dataclass
    class ComplexState:
        mode: Mode
        level: Level
        lock: object
        when: datetime.date
        path: Path

    cyclic: dict[str, object] = {"ok": 1}
    cyclic["self"] = cyclic

    cleaned = sanitize_state(
        {
            "snap": ComplexState(Mode.READY, Level.HIGH, threading.Lock(), datetime.date(2026, 1, 2), Path("/tmp/a")),
            "nan": float("nan"),
            "fn": lambda x: x,
            "exc": RuntimeError("x"),
            "cyclic": cyclic,
            "uid": uuid.UUID("12345678-1234-5678-1234-567812345678"),
            "tags": ["a", threading.Lock(), "b"],
        }
    )
    assert cleaned["snap"] == {"mode": "ready", "level": 3, "when": "2026-01-02", "path": "/tmp/a"}
    assert "nan" not in cleaned
    assert "fn" not in cleaned
    assert "exc" not in cleaned
    assert cleaned["cyclic"] == {"ok": 1}
    assert cleaned["uid"] == "12345678-1234-5678-1234-567812345678"
    assert cleaned["tags"] == ["a", "b"]


def test_async_contextvars_isolation_and_callbacks() -> None:
    async def run_one(bad: bool) -> None:
        async with expect(SPEC, model="conserved") as rec:
            cb = rec.async_callback(lambda name, st: ("step", name, st))
            emit_init({"free": 2, "held": 0})
            await asyncio.sleep(0)
            await cb("reserve", {"free": 1, "held": 1})
            await asyncio.sleep(0)
            if bad:
                emit_step("cancel", {"free": 1, "held": 0})
            else:
                emit_step("cancel", {"free": 2, "held": 0})

    async def main() -> None:
        results = await asyncio.gather(run_one(False), run_one(True), return_exceptions=True)
        assert results[0] is None
        assert isinstance(results[1], SpockConformanceError)
        assert results[1].report.line == 3

    asyncio.run(main())


def test_thread_safe_trace_and_coverage_tracker() -> None:
    tracker = CoverageTracker()

    def worker() -> None:
        t = Trace({"free": 2, "held": 0})
        t.step("reserve", {"free": 1, "held": 1}, [])
        t.step("cancel", {"free": 2, "held": 0}, [])
        assert_conforms(t, SPEC, model="conserved", coverage=tracker)

    threads = [threading.Thread(target=worker) for _ in range(4)]
    for th in threads:
        th.start()
    for th in threads:
        th.join()

    assert tracker.traces == 4
    res = tracker.check(require_all_actions=True, require_all_fields=True, max_stutters=0)
    assert res.ok


def test_missing_binary_and_empty_trace_raise_protocol_error() -> None:
    with pytest.raises(SpockProtocolError):
        check_trace(Trace({"free": 2, "held": 0}), SPEC, model="conserved", spock_bin="/nonexistent/spock")
    with pytest.raises(SpockProtocolError):
        check_trace(Trace(), SPEC, model="conserved")
