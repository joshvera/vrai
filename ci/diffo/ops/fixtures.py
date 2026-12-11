#!/usr/bin/env python3
"""Writes adapter-fixtures.json for `diffo check-adapter`: the echo battery and the run
probes of checks 1, 2 and 4, drawn from the generator's boundary seeds (every unit, the
operands from a fixed stride of the seeds) so that nobody picks them by hand, and check 3's
examples cited from spock's own engine tests."""
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import generator  # noqa: E402

# Check 3: spock's tests (under TEST_ROOT of the checkout) that assert an operator's answer.
TEST_ROOT = "spock/crates/spock_engine/tests"
CITED = [
    ("div", {"a": 1, "b": 0}, "folds.rs:103",
     'fails(0, "{ 1 / x for x in -1..=1 }.len() > 0", "division by zero");', "DivisionByZero"),
    ("add", {"a": generator.I64_MAX, "b": generator.I64_MAX}, "seq_sum.rs:99",
     'fails("(sum x in self.q { 9223372036854775807 }) > 0", "integer overflow");', "Overflow"),
]

def cited():
    return [{"unit": u, "theorem": u, "source": src, "quote": quote, "expect": name, "error": True,
             "value": {"record": {k: {"int": str(n)} for k, n in ops.items()}}}
            for u, ops, src, quote, name in CITED]

def main(out, stride):
    probes, echo = [], []
    for unit in generator.UNITS:
        seeds = generator.seeds(unit)
        for v in seeds[::stride]:
            probes.append({"unit": unit, "theorem": unit, "value": v})
        echo += [v for v in seeds[::stride * 8] if "b" in v["record"]]
    with open(out, "w") as f:
        json.dump({"test_root": TEST_ROOT, "echo": echo, "fixtures": cited(), "probes": probes}, f, indent=1)
    print(f"{out}: {len(echo)} echo values, {len(probes)} probes")

if __name__ == "__main__":
    main(sys.argv[1], int(sys.argv[2]) if len(sys.argv) > 2 else 7)
