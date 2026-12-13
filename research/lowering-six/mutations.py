"""Mutate every field and row of the committed replay inventories."""
import argparse
from collections import Counter
from collections.abc import Iterator
import json
import sys

from replay import ELAPSED_MS, Expected, decode, load_expected, record_environment, validate_rows


def encoded(value: object) -> str:
    return json.dumps(value, ensure_ascii=True, allow_nan=False)


def example(value: object) -> object:
    if value is ELAPSED_MS:
        return 0
    if isinstance(value, dict):
        return {key: example(field) for key, field in value.items()}
    if isinstance(value, list):
        return [example(item) for item in value]
    return value


def replacement(value: object) -> object:
    if value is ELAPSED_MS:
        return -1
    if type(value) is bool:
        return not value
    if type(value) is int:
        return value + 1
    if type(value) is str:
        return value + " (mutant)"
    if isinstance(value, list):
        return value[:-1] if value else [None]
    if isinstance(value, dict):
        return {} if value else {"mutation": None}
    raise ValueError(f"no mutation for {value!r}")


def object_text(pairs: list[tuple[str, str]]) -> str:
    # The serialized pairs preserve repetitions that a dict would collapse.
    return "{" + ",".join(f"{encoded(key)}:{field}" for key, field in pairs) + "}"


def field_mutants(value: object, path: str) -> Iterator[tuple[str, str, str]]:
    if isinstance(value, dict):
        pairs = [(key, encoded(example(field))) for key, field in value.items()]
        unknown = "__unknown_mutant__"
        if unknown in value:
            raise ValueError(f"mutation key already exists at {path}")
        yield "add_key", path, object_text(pairs + [(unknown, "null")])
        for index, (key, field) in enumerate(value.items()):
            location = f"{path}.{key}"
            before, after = pairs[:index], pairs[index + 1:]
            changed = encoded(replacement(field))
            yield "delete_key", location, object_text(before + after)
            yield "duplicate_key", location, object_text(before + [(key, changed)] + pairs[index:])
            kind = "flip_boolean" if type(field) is bool else "change_value"
            yield kind, location, object_text(before + [(key, changed)] + after)
            wrong_kind = None
            if type(field) is bool:
                wrong_kind = 0
            elif type(field) is int or field is ELAPSED_MS:
                wrong_kind = False
            yield "wrong_kind", location, object_text(before + [(key, encoded(wrong_kind))] + after)
            if key == "part":
                alternative = {"init": "next", "next": "init"}[field]
                yield "swap_enum", location, object_text(before + [(key, encoded(alternative))] + after)
            for kind, nested_path, mutant in field_mutants(field, location):
                yield kind, nested_path, object_text(before + [(key, mutant)] + after)
    elif isinstance(value, list):
        items = [encoded(example(item)) for item in value]
        for index, item in enumerate(value):
            for kind, nested_path, mutant in field_mutants(item, f"{path}[{index}]"):
                yield kind, nested_path, "[" + ",".join(items[:index] + [mutant] + items[index + 1:]) + "]"


def row_mutants(rows: list[dict[str, object]]) -> Iterator[tuple[str, str, list[str]]]:
    originals = [encoded(example(row)) for row in rows]
    for index, row in enumerate(rows):
        path = f"row[{index}]"
        before, after = originals[:index], originals[index + 1:]
        yield "drop_row", path, before + after
        yield "duplicate_row", path, before + [originals[index], originals[index]] + after
        for kind, location, mutant in field_mutants(row, path):
            yield kind, location, before + [mutant] + after


def check(expected: Expected) -> None:
    groups = [("comparisons", expected.comparisons), ("fixtures", expected.fixtures),
              *((f"extraction {spec} {model}", rows)
                for (spec, model), rows in expected.extracts.items())]
    totals: Counter[str] = Counter()
    for label, rows in groups:
        baseline = [encoded(example(row)) for row in rows]
        validate_rows(decode("\n".join(baseline).encode("utf-8"), label), rows, label)
        counts: Counter[str] = Counter()
        for kind, location, mutant in row_mutants(rows):
            try:
                observations = decode("\n".join(mutant).encode("utf-8"), label)
                validate_rows(observations, rows, label)
            except ValueError:
                counts[kind] += 1
            else:
                raise ValueError(f"{label} accepted {kind} at {location}")
        if not counts:
            raise ValueError(f"{label}: zero mutants")
        totals.update(counts)
        print(f"mutation inventory={label} rows={len(rows)} rejected={counts.total()}", flush=True)
    print(f"mutants={totals.total()} rejected={totals.total()} " +
          " ".join(f"{kind}={count}" for kind, count in sorted(totals.items())), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--experimental", required=True, action="store_true")
    parser.parse_args()
    try:
        record_environment()
        check(load_expected())
    except (ValueError, OSError) as error:
        sys.exit(str(error))
