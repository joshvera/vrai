"""Hand-derived observations. Integers are yields, strings are reached faults."""

from typing import NamedTuple

MAX = 2**63 - 1
MIN = -(2**63)
OVER = "integer overflow"
ZERO = "division by zero"
Event = int | str


class Case(NamedTuple):
    init: Event
    first_step: list[Event]
    verdict: str


CASES = {
    "xz": Case(MAX, [OVER, 0], "next overflow"),
    "zx": Case(MAX, [0, OVER], "next overflow"),
    "xx": Case(MAX, [OVER, OVER], "next overflow"),
    "zz": Case(MAX, [0, 0], "ok"),
    "off": Case(MAX, [], "ok"),
    "nested": Case(MAX, [0, OVER, 0, 0], "next overflow"),
    "nestedok": Case(MAX - 1, [0, MAX, 0, 0], "ok"),
    "posxz": Case(MAX, [OVER, 0], "next overflow"),
    "poszx": Case(MAX, [0, OVER], "invariant"),
    "excluded": Case(MAX, [0, OVER], "invariant"),
    "constraint": Case(MAX, [0, 0], "constraint division by zero"),
    "init": Case(ZERO, [], "init division by zero"),
    "mixed": Case(MAX, [2, OVER, 3], "next overflow"),
    "excluded_clean": Case(MAX, [0, 0], "ok"),
    "binder_first": Case(MAX, [OVER, MAX], "next overflow"),
    "binder_last": Case(MAX, [MAX, OVER], "next overflow"),
    "binder_fit": Case(MAX - 1, [MAX - 1, MAX], "ok"),
    "binder_min": Case(-MAX, [MIN, OVER], "next overflow"),
    "binder_empty": Case(MAX, [], "ok"),
    "binder_disabled": Case(MAX, [MAX], "ok"),
}
