#!/usr/bin/env python3
"""Diffo driver of the original side for the `ops` target: spock itself. Each input becomes a
one-step model whose state holds the operands as values (so nothing is folded at compile
time), and `spock check --json` runs it; the operator's result is read from the trace's
last state. SPOCK names the binary; SPOCK_VM=1 in the environment selects the VM, unset
the machine code. The driver only converts values: the operator runs inside spock."""
import json
import os
import subprocess
import sys
import tempfile

SPOCK = os.environ.get("SPOCK", "spock")
I64_MIN, I64_MAX = -(1 << 63), (1 << 63) - 1
# unit -> (result type, expression over self.a and self.b)
UNITS = {"add": ("Int", "self.a + self.b"), "sub": ("Int", "self.a - self.b"),
         "mul": ("Int", "self.a * self.b"), "div": ("Int", "self.a / self.b"),
         "rem": ("Int", "self.a % self.b"), "lt": ("Bool", "self.a < self.b"),
         "le": ("Bool", "self.a <= self.b"), "neg": ("Int", "-self.a"),
         # echo: the operands through spock's state and back, no operator
         "echo": ("Int", "self.a")}
# spock's error messages -> the names both sides answer with (compare.toml)
ERRORS = {"integer overflow": "Overflow: integer overflow",
          "division by zero": "DivisionByZero: division by zero"}

TEMPLATE = """struct State {{ a: Int, b: Int, r: {ty}, done: Bool }}
impl State {{
    action init() -> State {{ State {{ a: {a}, b: {b}, r: {zero}, done: false }} }}
    action step(self) -> State {{
        require !self.done;
        State {{ a: self.a, b: self.b, r: {expr}, done: true }}
    }}
    fn open(self) -> Bool {{ !self.done }}
}}
model m {{ init = State::init; next = State::step; invariants = [State::open]; deadlock = false; }}
"""

def literal(n):
    # spock has no literal for i64::MIN: its negation overflows.
    return f"({n + 1} - 1)" if n == I64_MIN else str(n)

def run_spock(unit, a, b):
    ty, expr = UNITS[unit]
    src = TEMPLATE.format(ty=ty, a=literal(a), b=literal(b), expr=expr,
                          zero="0" if ty == "Int" else "false")
    with tempfile.TemporaryDirectory() as d:
        path = os.path.join(d, "ops.spock")
        with open(path, "w") as f:
            f.write(src)
        out = subprocess.run([SPOCK, "check", "--json", "--no-cache", "--ignore-expect",
                              "--workers", "1", path], capture_output=True, text=True, timeout=60)
    report = json.loads(out.stdout.splitlines()[-1])
    first = report["trace"][0]["state"]
    if (first["a"], first["b"]) != (a, b):
        raise RuntimeError(f"spock's initial state {first} is not the input {(a, b)}")
    outcome = report["outcome"]
    if outcome["kind"] == "invariant" and len(report["trace"]) == 2:
        r = report["trace"][1]["state"]["r"]
        return {"ok": {"bool": r} if ty == "Bool" else {"int": str(r)}}
    if outcome["kind"] == "error":
        for text, answer in ERRORS.items():
            if outcome["message"].endswith(": " + text):
                return {"error": answer}
    raise RuntimeError(f"unexpected spock outcome {outcome}")

def operands(value):
    fields = value["record"]
    a = int(fields["a"]["int"])
    b = int(fields["b"]["int"]) if "b" in fields else 0
    return a, b

def reply(req):
    op = req["op"]
    if op == "echo":
        a, b = operands(req["value"])
        if not (I64_MIN <= a <= I64_MAX and I64_MIN <= b <= I64_MAX):
            raise ValueError("outside i64")
        r = run_spock("echo", a, b)
        if r != {"ok": {"int": str(a)}}:
            raise RuntimeError(f"echo through spock gave {r}")
        return {"ok": req["value"]}
    if op != "run":
        raise ValueError(f"unknown op {op!r}")
    unit = req["theorem"]
    if unit not in UNITS or unit == "echo":
        raise ValueError(f"unknown theorem {unit!r}")
    a, b = operands(req["value"])
    if not (I64_MIN <= a <= I64_MAX and I64_MIN <= b <= I64_MAX):
        return {"rejected": "setup"}  # spock's Int cannot hold the operand
    return run_spock(unit, a, b)

if __name__ == "__main__":
    for line in sys.stdin:
        try:
            answer = reply(json.loads(line))
        except (ValueError, KeyError, TypeError) as exc:
            answer = {"protocol_error": str(exc)}
        print(json.dumps(answer, separators=(",", ":")), flush=True)
