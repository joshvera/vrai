"""``drive``: the write-behind cache in ``drive_cache.py`` against the models of
``crates/spock_trace/tests/drive/cache.spock`` (F0022). Needs ``SPOCK_BIN`` or ``spock`` on the
PATH."""

from pathlib import Path

import pytest

from drive_cache import FLUSH_SKIPS_LAST, WRITE_BACK_LOSES, Cache
from spock_trace import TOOK, Unsupported, emit_observe, DriveFailure, Gates, SpockConformanceError, drive

SPEC = Path(__file__).resolve().parents[4] / "crates/spock_trace/tests/drive/cache.spock"
KEYS = ["a", "b", "c"]


class CacheAdapter:
    """One method per input the model gives, and an observation: no log in the cache."""

    def __init__(self, cache):
        self.cache = cache

    def apply(self, action, args):
        if action == "State::put":
            self.cache.put(*args)
        elif action == "State::flush":
            self.cache.flush()
        return TOOK

    def observe(self):
        return {
            "durable": {k: self.cache.disk.get(k) for k in KEYS},
            "pending": {k: self.cache.held.get(k) for k in KEYS},
        }


def background(fault=None):
    return drive(SPEC, lambda: CacheAdapter(Cache(2, fault)), model="background", seeds=range(100))


def hook(fault=None):
    return drive(SPEC, lambda: CacheAdapter(Cache(None, fault)), model="hook", seeds=range(100))


def test_write_backs_on_its_own_match_hidden_steps():
    driven = background()
    assert driven.seeds_run == 100 and driven.taken["State::put"] == 2000


def test_a_write_back_that_loses_the_value_diverges():
    with pytest.raises(DriveFailure) as failed:
        background(WRITE_BACK_LOSES)
    assert failed.value.failure == "conformance"


def test_write_backs_on_flush_match_the_hook():
    assert hook().taken["State::flush"] > 0


def test_a_flush_that_skips_a_key_diverges():
    with pytest.raises(DriveFailure) as failed:
        hook(FLUSH_SKIPS_LAST)
    assert failed.value.failure == "conformance"
    assert failed.value.inputs[-1]["action"] == "State::flush"


def test_a_failure_is_a_conformance_error_with_the_report():
    with pytest.raises(SpockConformanceError) as failed:
        hook(FLUSH_SKIPS_LAST)
    assert failed.value.report.kind == "diverges"
    assert len(failed.value.trace.splitlines()) == failed.value.report.states


def test_coverage_gates_cover_every_action_and_field():
    gates = Gates(require_all_actions=True, require_all_fields=True, max_stutters=0)
    drive(SPEC, lambda: CacheAdapter(Cache(None)), model="hook", seeds=range(20), gates=gates)


def test_a_missing_action_fails_the_coverage_gate():
    class PutsOnly(CacheAdapter):
        def apply(self, action, args):
            return Unsupported("no flush") if action == "State::flush" else super().apply(action, args)

    with pytest.raises(DriveFailure) as failed:
        drive(SPEC, lambda: PutsOnly(Cache(None)), model="hook", seeds=range(5),
              gates=Gates(require_all_actions=True))
    assert failed.value.failure == "coverage" and "State::flush" in str(failed.value)


class Reporting(CacheAdapter):
    """Reports each write-back it makes during a call with ``emit_observe``, as a listener
    in the system would."""

    def apply(self, action, args):
        writes = self.cache._write_back_oldest

        def reported():
            writes()
            emit_observe(self.observe())

        self.cache._write_back_oldest = reported
        try:
            return super().apply(action, args)
        finally:
            del self.cache._write_back_oldest


def test_a_hidden_step_seen_during_a_call_conforms():
    """In ``background`` a put of a new key when full writes the oldest back first: the state
    between is a hidden step's, which some behavior passes through."""
    drive(SPEC, lambda: Reporting(Cache(2)), model="background", seeds=range(50))


def test_a_state_seen_during_a_call_that_no_behavior_passes_through_fails():
    """In ``hook`` a flush writes every key back in one step, so a flush half done is in no
    behavior: the check fails at the call, though the state after it is right."""
    with pytest.raises(DriveFailure) as failed:
        drive(SPEC, lambda: Reporting(Cache(None)), model="hook", seeds=range(20))
    assert failed.value.failure == "conformance"
    assert failed.value.inputs[-1]["action"] == "State::flush"
    assert "seen during State::flush" in str(failed.value)


class Retracts(CacheAdapter):
    """Its listeners see a put publish every held-back write to disk, which the put then
    takes back: each state is the model's (a flush, then the put from before it), but the
    second doesn't follow from the first, as durable writes stay durable."""

    def __init__(self, cache):
        super().__init__(cache)
        self.seen = []

    def apply(self, action, args):
        if action == "State::put":
            now = self.observe()
            durable = {k: now["pending"][k] or now["durable"][k] for k in KEYS}
            emit_observe({"durable": durable, "pending": dict.fromkeys(KEYS)})
        return super().apply(action, args)


def test_a_state_after_the_call_that_does_not_follow_from_those_seen_during_it_fails():
    with pytest.raises(DriveFailure) as failed:
        drive(SPEC, lambda: Retracts(Cache(None)), model="hook", seeds=range(100))
    assert failed.value.failure == "conformance"
    assert "doesn't follow from those seen during" in str(failed.value)
