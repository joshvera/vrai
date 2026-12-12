#!/usr/bin/env python3
"""Diffo generator for the `ops` target: pairs of 64-bit operands for spock's integer
operators. Boundary values first (the ends of i64, zero and its neighbours, powers of two
and their neighbours), then seeded random draws whose bit length is uniform, so small
and large magnitudes are both common. It knows nothing about either side's answers."""
import json
import random
import sys

I64_MIN, I64_MAX = -(1 << 63), (1 << 63) - 1
UNITS = ("add", "sub", "mul", "div", "rem", "lt", "le", "neg")
RANGE = "i64_operands"

def edges():
    out = {0, 1, -1, 2, -2, 3, -3, 7, -7, I64_MIN, I64_MIN + 1, I64_MAX, I64_MAX - 1}
    for k in (31, 32, 62):
        for d in (-1, 0, 1):
            out |= {(1 << k) + d, -(1 << k) + d}
    return sorted(v for v in out if I64_MIN <= v <= I64_MAX)

def rec(unit, a, b):
    fields = {"a": {"int": str(a)}}
    if unit != "neg":
        fields["b"] = {"int": str(b)}
    return {"record": fields}

def seeds(unit):
    e = edges()
    if unit == "neg":
        return [rec(unit, a, 0) for a in e]
    return [rec(unit, a, b) for a in e for b in e]

def draw_int(rng):
    if rng.random() < 0.2:
        return rng.choice(edges())
    bits = rng.randrange(0, 64)
    n = rng.getrandbits(bits) if bits else 0
    return max(I64_MIN, min(I64_MAX, -n if rng.random() < 0.5 else n))

def holds(value):
    try:
        fields = value["record"]
        ints = [int(fields[k]["int"]) for k in fields]
    except (KeyError, TypeError, ValueError):
        return {RANGE: False}
    return {RANGE: all(I64_MIN <= n <= I64_MAX for n in ints)}

def reply(req):
    unit = req.get("unit")
    if unit not in UNITS:
        raise ValueError(f"unknown unit {unit!r}")
    op = req["op"]
    if op == "describe":
        return {"restrictions": [{
            "id": RANGE, "kind": "documented",
            "source": "spock/docs/rfds/RFD0001-spock-language.md:Int",
            "quote": "64-bit signed integers; overflow is an error in `spock check`"}]}
    if op == "seeds":
        return {"samples": seeds(unit)}
    if op == "generate":
        rng = random.Random(f"{unit}:{req['seed']}")
        return {"samples": [rec(unit, draw_int(rng), draw_int(rng)) for _ in range(req["count"])]}
    if op == "check":
        return {"holds": holds(req["value"])}
    if op == "violate" and req.get("restriction") == RANGE:
        return {"samples": [rec(unit, I64_MAX + 1, 1)]}
    if op == "fuzz":
        data = bytes.fromhex(req["data"]).ljust(16, b"\0")
        a = int.from_bytes(data[:8], "little", signed=True)
        b = int.from_bytes(data[8:16], "little", signed=True)
        return {"sample": rec(unit, a, b)}
    raise ValueError(f"unknown request {op!r}")

if __name__ == "__main__":
    for line in sys.stdin:
        try:
            answer = reply(json.loads(line))
        except (ValueError, KeyError, TypeError, AttributeError) as exc:
            answer = {"protocol_error": str(exc)}
        print(json.dumps(answer, separators=(",", ":")), flush=True)
