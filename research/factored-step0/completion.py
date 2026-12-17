"""Completion and typed value checks for recorded results."""

import json


def same_json(actual: object, expected: object) -> bool:
    # Python equates False, 0 and 0.0, including inside lists and dictionaries.
    return json.dumps(actual, sort_keys=True) == json.dumps(expected, sort_keys=True)


def completed(record: dict, expected: int) -> bool:
    # A timeout never has an exit code. Python equates False and 0 (also 0.0).
    code = record.get("code")
    return type(code) is int and code == expected and record.get("timeout", False) is False
