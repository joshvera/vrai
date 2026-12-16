from __future__ import annotations

import json
import subprocess
import sys
from collections.abc import Callable
from dataclasses import asdict
from functools import partial
from unittest.mock import patch

import pytest

from spock_trace import (
    CoverageTracker,
    SpockProtocolError,
    Trace,
    TraceCoverage,
    TraceReport,
    assert_conforms,
    check_trace,
)

GIVE = TraceCoverage(
    actions=("S::give",),
    leaf_actions=("S::take", "S::give"),
    missing_actions=("S::take",),
    observed_fields=("acct.y",),
    spec_fields=("acct.x", "acct.y"),
    missing_fields=("acct.x",),
    stutters=1,
)
TAKE = TraceCoverage(
    actions=("S::take",),
    leaf_actions=("S::take", "S::give"),
    missing_actions=("S::give",),
    observed_fields=("acct.x",),
    spec_fields=("acct.x", "acct.y"),
    missing_fields=("acct.y",),
    stutters=0,
)

RunReport = Callable[[CoverageTracker | None, str, dict[str, object] | None], TraceReport]


@pytest.fixture(params=[1, 3], ids=["v1", "v3"])
def version(request: pytest.FixtureRequest) -> int:
    return request.param


@pytest.fixture(
    params=[check_trace, partial(assert_conforms, partial=True)],
    ids=["check_trace", "assert_conforms"],
)
def run_report(request: pytest.FixtureRequest, version: int) -> RunReport:
    validate = request.param

    def run(
        tracker: CoverageTracker | None, action: str, coverage: dict[str, object] | None
    ) -> TraceReport:
        trace = Trace({"n": 0}).step(action, {"n": 1}, [1])
        doc: dict[str, object] = {
            "version": version,
            "spec": "probe",
            "model": "M",
            "trace": "-",
            "outcome": {"kind": "matches"},
            "states": 2,
            "matched": 2,
            "most": 1,
            "generated": 4,
            "seconds": 0.1,
            "behavior": [],
        }
        if coverage is not None:
            doc["coverage"] = coverage
        reply = subprocess.CompletedProcess([], 0, json.dumps(doc).encode(), b"")
        with patch.object(subprocess, "run", return_value=reply):
            return validate(
                trace, "probe.spock", model="M", spock_bin=sys.executable, coverage=tracker
            )

    return run


def _assert_give_only(tracker: CoverageTracker) -> None:
    assert (tracker.traces, tracker.lines, tracker.stutters) == (1, 2, 1)
    assert tracker.actions == {"S::give"}
    assert tracker.leaf_actions == {"S::take", "S::give"}
    assert tracker.fields == {"acct.y"}
    assert tracker.spec_fields == {"acct.x", "acct.y"}

    required = tracker.check(require_all_actions=True, require_all_fields=True)
    named = tracker.check(require_actions=["take"], require_fields=["acct.x"])
    assert not required.ok and required.missing_actions == ("S::take",)
    assert not named.ok and named.missing_actions == ("take",)
    assert required.missing_fields == named.missing_fields == ("acct.x",)


def test_incomplete_matching_report_cannot_close_gaps(run_report: RunReport) -> None:
    tracker = CoverageTracker()
    assert run_report(tracker, "give", asdict(GIVE)).matches
    _assert_give_only(tracker)

    incomplete = asdict(TAKE)
    del incomplete["spec_fields"]
    with pytest.raises(SpockProtocolError, match=r"coverage\.spec_fields\b"):
        run_report(tracker, "take", incomplete)
    _assert_give_only(tracker)


@pytest.mark.parametrize("tracked", [True, False])
def test_additive_coverage_field_is_ignored(run_report: RunReport, tracked: bool) -> None:
    tracker = CoverageTracker() if tracked else None
    if tracker is not None:
        assert run_report(tracker, "give", asdict(GIVE)).matches
    report = run_report(tracker, "take", {**asdict(TAKE), "diagnostic": False})
    assert report.matches and report.coverage == TAKE
    if tracker is not None:
        assert (tracker.traces, tracker.lines, tracker.stutters) == (2, 4, 1)
        tracker.assert_coverage(
            require_all_actions=True,
            require_all_fields=True,
            require_actions=["take"],
            require_fields=["acct.x"],
            max_stutters=1,
        )


def test_omitted_coverage_counts_trace_without_credit(run_report: RunReport) -> None:
    tracker = CoverageTracker()
    report = run_report(tracker, "take", None)
    assert report.matches and report.coverage is None
    assert (tracker.traces, tracker.lines, tracker.stutters) == (1, 2, 0)
    assert not tracker.actions and not tracker.leaf_actions
    assert not tracker.fields and not tracker.spec_fields
    assert not tracker.check(require_actions=["take"], require_fields=["acct.x"]).ok
