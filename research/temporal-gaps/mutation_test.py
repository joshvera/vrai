"""Exercise the replay allow-list against one-change mutations of every row."""

import json

from replay_inventory import STREAMS, expected_rows, match_rows
from report_schema import CHECK_BLOCKERS, CHECK_VERDICTS, IGNORED, NAMED_CLAIMS, CheckError, require

ENUMS = {
    "kind": NAMED_CLAIMS | {"refinement"},
    "ignored": IGNORED,
    "verdict": CHECK_VERDICTS | {"not modelled: mutation"},
    "why": CHECK_BLOCKERS,
}


def replacements(value, field):
    if type(value) is bool:
        yield not value
        yield int(value)
    elif type(value) is int:
        yield value + 1
        yield float(value)
    elif type(value) is str:
        yield value + " (mutation)"
        for option in sorted(ENUMS.get(field, ())):
            if option != value:
                yield option
    elif value is None:
        yield False
    else:
        yield None


def changes(value, field=""):
    yield from replacements(value, field)
    if type(value) is dict:
        unknown = "__mutation__"
        while unknown in value:
            unknown += "_"
        yield {**value, unknown: True}
        for key, item in value.items():
            without = dict(value)
            del without[key]
            yield without
            for mutant in changes(item, key):
                yield {**value, key: mutant}
    elif type(value) is list:
        for index, item in enumerate(value):
            yield value[:index] + value[index + 1:]
            yield value[:index] + [item] + value[index:]
            for mutant in changes(item, field):
                yield value[:index] + [mutant] + value[index + 1:]


def mutations(expected):
    for index, row in enumerate(expected):
        before, after = expected[:index], expected[index + 1:]
        yield f"drop row {index + 1}", before + after
        yield f"duplicate row {index + 1}", before + [row, row] + after
        for change, replacement in enumerate(changes(row), 1):
            yield f"row {index + 1}, mutation {change}", before + [replacement] + after


def main():
    tested = 0
    for stream in STREAMS:
        expected = expected_rows(stream)
        match_rows(stream, json.loads(json.dumps(expected)), expected)
        rejected = 0
        for description, mutant in mutations(expected):
            try:
                match_rows(stream, mutant, expected)
            except CheckError:
                rejected += 1
            else:
                raise CheckError(stream, f"{stream}: accepted {description}")
        require(rejected > len(expected) * 2, stream, "no field mutations tested")
        tested += rejected
        print(f"{stream}: {len(expected)} expected rows, {rejected} mutants rejected")
    require(tested > 0, "expected inventory", "zero mutants tested")
    print(f"expected inventory: {tested} of {tested} mutants rejected")


if __name__ == "__main__":
    main()
