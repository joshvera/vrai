"""Experimental #177. One archived clock witness, no ledger verdict."""

import argparse
import hashlib
import json
from dataclasses import dataclass
from pathlib import Path

HERE = Path(__file__).resolve().parent
REQUEST = "eb13b886d09a14930352a726ebd5c9f180fff5c83c8457fb05508e98ed6d4322"
# This pin belongs to the checker, outside the evidence being replayed.
ARCHIVE = "e5bbab94daeece68b9de63d576e8aa1863bc00800d0e6f83627e790bfa45f6b2"


def require(ok: bool, reason: str) -> None:
    if not ok:
        raise ValueError(reason)


def sha(raw: bytes) -> str:
    return hashlib.sha256(raw).hexdigest()


def read(path: Path) -> bytes:
    require(not path.is_symlink() and path.is_file(), f"missing or indirect {path.name}")
    return path.read_bytes()


def decode(raw: bytes) -> dict:
    def unique(pairs: list[tuple]) -> dict:
        result = dict(pairs)
        require(len(result) == len(pairs), "duplicate JSON key")
        return result

    obj = json.loads(raw.decode("utf-8"), object_pairs_hook=unique)
    require(type(obj) is dict, "expected one JSON object")
    return obj


def inputs() -> tuple[dict, bytes]:
    raw = read(HERE / "request.json")
    require(sha(raw) == REQUEST, "unsupported request")
    request = decode(raw)
    source = read(HERE.parents[1] / "spock" / request["entry"])
    require(sha(source) == request["source_sha256"], "source drift")
    bindings = b"\0".join(source[a:b] for a, b in request["binding_spans"])
    require(sha(bindings) == request["bindings_sha256"], "binding identity")
    claim = request["claim"]
    for field, span in (("name", "request_span"), ("body", "body_span")):
        a, b = claim[span]
        require(source[a:b] == claim[field].encode(), f"claim {field}")
    return request, source


def encode(value: object) -> str:
    # JSON equality must distinguish true, 1 and 1.0.
    return json.dumps(value, sort_keys=True, allow_nan=False)


@dataclass(frozen=True)
class Clock:
    hr: int
    now: int
    t: int


def state(row: object, max_real: int) -> Clock:
    require(type(row) is dict and row.keys() == {"action", "args", "state"}, "trace row")
    fields = row["state"]
    require(type(fields) is dict and fields.keys() == {"hr", "now", "t"} and
            all(type(x) is int and -(2**63) <= x < 2**63 for x in fields.values()),
            "state layout")
    clock = Clock(**fields)
    require(1 <= clock.hr <= 12 and 0 <= clock.now <= max_real, "state domain")
    return clock


def advance(before: Clock, after: Clock, limit: int) -> bool:
    elapsed = after.now - before.now
    return (elapsed >= 0 and after.hr == before.hr and
            after.t == before.t + elapsed and after.t <= limit)


def check_report(raw: bytes, request: dict) -> dict:
    """Check the two-state advance / stutter case. Return all fields except timing."""
    report = decode(raw)
    seconds = report.pop("seconds", None)
    require(type(seconds) in (float, int) and 0 <= seconds <= 10, "elapsed time")
    require(report.get("outcome") == {"kind": "property", "name": request["claim"]["name"]},
            "property identity")
    trace = report.get("trace")
    require(type(trace) is list and len(trace) == 2, "two-state trace")
    loop = report.get("back_to")
    require(type(loop) is int and loop == len(trace) - 1 and "back_step" not in report,
            "final stutter")
    # Strict drift check for this one observed profile. Counts never prove a violation.
    metadata = {k: v for k, v in report.items() if k not in {"outcome", "trace", "back_to"}}
    expected = dict(version=1, spec=request["entry"], model=request["model"],
                    distinct=216, generated=696, depth=2, distinct_by_depth=[72, 216],
                    seen_set="plain", unchecked=[], warnings=[], expected="ok",
                    expectation_matched=False, passed=False)
    require(encode(metadata) == encode(expected), "unsupported or incomplete report")

    bindings = request["bindings"]
    require(bindings["RHO"] > 0, "rho_is_positive")
    limit = bindings["SECONDS_PER_HOUR"] + bindings["RHO"]
    initial, final = (state(row, bindings["MAX_REAL"]) for row in trace)
    require(trace[0]["action"] is None and trace[0]["args"] == [] and initial.t == 0,
            "initial state")
    require(trace[1]["action"] == "State::advance" and
            encode(trace[1]["args"]) == encode([final.now]), "advance label")
    require(advance(initial, final, limit), "advance transition")
    # Even without implicit stuttering, advance(now) witnesses the closing edge.
    require(advance(final, final, limit), "loop transition")
    # G(p -> F G p), p = now != 4. Only the final state recurs.
    require(initial.now != 4 and final.now == 4, "no violation")
    return report


def verify(directory: Path) -> dict:
    request, _ = inputs()
    require(not directory.is_symlink() and directory.is_dir() and
            {p.name for p in directory.iterdir()} == {"manifest.json", "report.json"},
            "evidence inventory")
    for name in ("manifest.json", "report.json"):
        require((directory / name).lstat().st_size <= 16384, "oversized evidence")
    raw = read(directory / "report.json")
    manifest = read(directory / "manifest.json")
    expected = dict(request_sha256=REQUEST, source_sha256=request["source_sha256"],
                    graph_sha256=request["graph_sha256"], ir_sha256=request["ir_sha256"],
                    stdout_sha256=sha(raw), stderr="", exit=13)
    require(encode(decode(manifest)) == encode(expected), "capture binding")
    report = check_report(raw, request)
    require(sha(manifest) == ARCHIVE, "archive receipt")
    return report


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--experimental", action="store_true", required=True)
    parser.add_argument("directory", type=Path)
    args = parser.parse_args()
    try:
        verify(args.directory)
    except (ValueError, OSError, RecursionError) as error:
        print(f"unknown: {error}")
        return 1
    print("experimental witness checked: real_time_hour_clock.mc State::error_temporal")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
