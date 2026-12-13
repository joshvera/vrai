"""Completion contract for the two possible results of perf.run."""


def completed(record: dict, expected: int) -> bool:
    # A timeout never has an exit code. Python equates False and 0 (also 0.0).
    code = record.get("code")
    return type(code) is int and code == expected and record.get("timeout", False) is False
