"""Drives the write-behind cache from tests/drive/cache.spock in spock_trace (F0022).
Needs ``SPOCK_BIN`` or ``spock`` on the PATH."""

from pathlib import Path

import pytest

from cache import FLUSH_SKIPS_LAST, WRITE_BACK_LOSES, Cache
from spock_drive import TOOK, DriveFailure, drive

SPEC = Path(__file__).resolve().parents[3] / "crates/spock_trace/tests/drive/cache.spock"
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
    return drive(SPEC, "background", lambda: CacheAdapter(Cache(2, fault)), range(100), 20)


def hook(fault=None):
    return drive(SPEC, "hook", lambda: CacheAdapter(Cache(None, fault)), range(100), 20)


def test_write_backs_on_its_own_match_hidden_steps():
    driven = background()
    assert driven.seeds_run == 100 and driven.taken["State::put"] == 2000


def test_a_write_back_that_loses_the_value_diverges():
    with pytest.raises(DriveFailure) as failed:
        background(WRITE_BACK_LOSES)
    assert failed.value.why == "diverged"


def test_write_backs_on_flush_match_the_hook():
    assert hook().taken["State::flush"] > 0


def test_a_flush_that_skips_a_key_diverges():
    with pytest.raises(DriveFailure) as failed:
        hook(FLUSH_SKIPS_LAST)
    assert failed.value.why == "diverged"
    assert failed.value.inputs[-1]["action"] == "State::flush"
