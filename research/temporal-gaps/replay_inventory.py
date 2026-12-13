"""Match the experimental replay to the committed tool observations."""

import hashlib
import json
from pathlib import Path

from report_schema import CheckError, read_json, require

DIRECTORY = Path(__file__).resolve().parent
# SHA-256 of the registered data files at 62efaba6110aa38e57cfa75515de5f1dd3203b90.
PINS = {
    "cases.json": "a2910a69eb293afe413f5ee0cd51f9ad5089aaddfa04aa2f3a0ef8f60c4381e3",
    "expected/corpus-census.jsonl": "70db78f870d658614a3a165a51015c731953e5dcf444c1f9474fa513b5a404f5",
    "expected/corpus-export.jsonl": "7ecba6d5b3127472cf5cc7710e3b8bcf7de0f2865325e7f5fdad78c10cd6e78b",
    "expected/fixtures-census.jsonl": "7d241810e4494cd8569edfbcef15a76eb75c0b86dd6c81d3e90f4e83194f00c3",
    "expected/fixtures-export.jsonl": "c0573500706b206f8dc067161db0c15c85a5597e355fff1aff5fe23e07d2cb7d",
    "expected/fixtures-props.jsonl": "983458de53831b46b030d3e1d1afa5a7a901faf61cc3d3d903ad7e7d24b18777",
    "expected/random-neighbors.jsonl": "2d4376f531d4e58fcfa448466f9a3352e93891ba184121d3f0f40fca441cbcfd",
    "requests.tsv": "4daa3015d32008f9025944fe1404bbcf5a62758ef2434eef089d141d175afcad",
    "sources.sha256": "dddc042f746edaf9f615052660418d779406e049afcf6b19453636386448c49c",
    "templates/branches.spock.in": "603f3b203b35f9ce9c2f90fd07f57838d7b0efb15b12aac6d3fe9254cee001f0",
    "templates/fair-recovery.spock.in": "0766143bc4ac5fba5abcfda03d3ec825b7b39f3930c7e0b2d6631732f0fc9d17",
    "templates/fairness-value.spock.in": "87fcc549bc86ab96ba83aade319a5b5d8e1e93a25c5c344214f7e7d0345b7f11",
    "templates/history.spock.in": "570f89e90cd609ee66121772a561a6c62aca19bf67ce77c7820dfed1e92dc2d5",
    "templates/log-call.spock.in": "575811a338293c13010612081eff94a629de795d5d9aba2ed9f07bd9814c8419",
    "templates/probability.spock.in": "0233a104043b89aaa96b7f78886b8b3ed90808a6c8e90ce099762be44f06bf0c",
    "templates/progress.spock.in": "9a039bef3c2cafab6b502b25a4f9fce772d3ab3b222dfef21366c0374d59ee4d",
    "templates/temporal-call.spock.in": "8d8e5be1daa42418d40434ee6cd7ab2cb7a67534eb99b9cb2bef9d13e08409c9",
}
STREAMS = (
    "corpus-export", "corpus-census", "fixtures-export", "fixtures-census",
    "fixtures-props", "random-neighbors",
)


def pinned_text(name: str) -> str:
    subject = ("replay input SHA-256", name)
    require(name in PINS, subject, "unregistered path")
    try:
        content = (DIRECTORY / name).read_bytes()
    except OSError as error:
        raise CheckError(subject, f"{subject}: {error}") from error
    actual = hashlib.sha256(content).hexdigest()
    require(actual == PINS[name], subject, f"expected {PINS[name]}, got {actual}")
    return content.decode()


def replay_inputs() -> dict[str, str]:
    return {name: pinned_text(name) for name in PINS if not name.startswith("expected/")}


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
    content = pinned_text(f"expected/{stream}.jsonl")
    rows = [read_json(line, (stream, f"expected row {index}"))
            for index, line in enumerate(content.splitlines(), 1)]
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

