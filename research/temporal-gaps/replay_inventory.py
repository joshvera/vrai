"""Match the experimental replay to the committed tool observations."""

import hashlib
import json
from pathlib import Path

from report_schema import CheckError, read_json, require

DIRECTORY = Path(__file__).resolve().parent / "expected"
STREAMS = (
    "corpus-export", "corpus-census", "fixtures-export", "fixtures-census",
    "fixtures-props", "random-neighbors",
)


def exporter_row(row: dict) -> dict:
    # Keep all fields. The compiler's AST payload is large, so pin its canonical
    # JSON bytes by digest while keeping the model inventories directly inspectable.
    result = dict(row)
    if "files" in result:
        payload = json.dumps(result["files"], sort_keys=True, separators=(",", ":")).encode()
        result["files"] = {"sha256": hashlib.sha256(payload).hexdigest()}
    return result


def expected_rows(stream: str) -> list[dict]:
    require(stream in STREAMS, stream, "unknown expected inventory stream")
    path = DIRECTORY / f"{stream}.jsonl"
    rows = [read_json(line, (stream, f"expected row {index}"))
            for index, line in enumerate(path.read_text().splitlines(), 1)]
    require(bool(rows) and all(type(row) is dict for row in rows), stream, "expected nonempty object rows")
    return rows


def first_difference(actual, expected, field=()):
    if actual is expected:
        return None
    if type(actual) is not type(expected):
        return field, f"expected {type(expected).__name__}, got {type(actual).__name__}"
    if type(expected) is dict:
        missing = sorted(expected.keys() - actual.keys())
        extra = sorted(actual.keys() - expected.keys())
        if missing or extra:
            return field, f"missing keys {missing!r}, unexpected keys {extra!r}"
        for key, value in expected.items():
            difference = first_difference(actual[key], value, (*field, key))
            if difference is not None:
                return difference
    elif type(expected) is list:
        if len(actual) != len(expected):
            return field, f"expected {len(expected)} entries, got {len(actual)}"
        for index, (observed, pinned) in enumerate(zip(actual, expected)):
            difference = first_difference(observed, pinned, (*field, index))
            if difference is not None:
                return difference
    elif actual != expected:
        return field, f"expected {expected!r}, got {actual!r}"
    return None


def match_rows(stream: str, actual: list[dict], expected: list[dict]) -> None:
    require(bool(expected), (stream, "expected inventory"), "zero expected rows")
    require(len(actual) == len(expected), (stream, "expected inventory"),
            f"expected {len(expected)} rows, got {len(actual)}")
    for index, (observed, pinned) in enumerate(zip(actual, expected), 1):
        difference = first_difference(observed, pinned)
        if difference is not None:
            field, explanation = difference
            identity = pinned.get("entry") or pinned.get("spec") or pinned.get("file") or f"row {index}"
            subject = (stream, identity, "expected inventory")
            location = ".".join(map(str, field)) or "row"
            raise CheckError(subject, f"{subject}: {location}: {explanation}", field=field)


def verify_rows(stream: str, rows: list[dict]) -> None:
    match_rows(stream, rows, expected_rows(stream))
