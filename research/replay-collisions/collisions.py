"""Experimental #208 fixtures for protocol 1 of spock trace drive."""

import argparse
import json
import os
import re
import subprocess


ZERO, ONE = {"x": 0}, {"x": 1}
START = {"state": ZERO}
BAD = {"state": ONE}
STUTTER = {"stutter": True, **START}
REFUSED = {"applied": "refused", "why": "disabled", **START}
UNSUPPORTED = {"applied": "unsupported", "why": "missing"}


def took(*hooks, end=ZERO):
    return {"applied": "took", "saw": list(hooks), "state": end}


def action(name):
    return {"action": f"State::{name}", "args": []}


NAMED = {**action("C"), **START}


def expect(actual, expected):
    if actual != expected:
        raise AssertionError(f"expected {expected!r}, got {actual!r}")


def drive(options, replies, retained, phase):
    names, model = ("ABC", "three") if len(replies) == 3 else ("C", "one")
    inputs = list(map(action, names))
    expect(len(replies), len(inputs))
    command = [options.binary, "trace", "drive", "disabled.spock", "--model", model,
               "--seeds", "31", "--steps", str(len(inputs)), "--disabled-every", "0"]
    env = os.environ.copy()
    env.pop("SPOCK_DRIVE_SEED", None)
    answers = "".join(json.dumps(r) + "\n" for r in [START, *replies])
    run = subprocess.run(command, input=answers, text=True, stdout=subprocess.PIPE,
                         env=env, timeout=30)
    if options.capture:
        print(json.dumps({"command": command, "stdin": answers, "stdout": run.stdout,
                          "exit": run.returncode}))
    expect(run.returncode, 14)
    *requests, last = map(json.loads, run.stdout.splitlines())
    expect(requests, [{"protocol": 1, "inputs": inputs}, {"start": {"seed": 31}},
                      *({"apply": i} for i in inputs)])
    expect(list(last), ["done"])
    done = last["done"]
    done["trace"] = list(map(json.loads, done["trace"].splitlines()))
    message = done.pop("message")
    expect(done, dict(failure="conformance", seed=31, step=len(inputs),
                      inputs=inputs, trace=[START, *retained]))

    # Keep the phase, line, diagnostic and counters. Only elapsed time varies.
    prefix = {
        "named": "",
        "during": "a state seen during State::C[]:\n",
        "after": "the state after State::C[] doesn't follow from those seen during it:\n",
    }
    line = len(done["trace"])
    headline = f"error: no behavior of {model} matches line {line} of the trace"
    expect(message.split("\n -->", 1)[0], prefix[phase] + headline)
    diagnostic, count = re.subn(r"(?<=generated in )\d+\.\d{2} s(?=\))", "<time>", message)
    expect(count, 1)
    return {**done, "message": diagnostic, "exit": run.returncode}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--experimental", action="store_true", required=True,
                        help="run experimental collision checks")
    parser.add_argument("--capture", action="store_true", help="emit raw exchanges as JSONL")
    parser.add_argument("binary")
    options = parser.parse_args()

    def pair(label, left, right, trace, phase, other_phase=None):
        expect(left != right, True)
        a = drive(options, left, trace, phase)
        b = drive(options, right, trace, other_phase or phase)
        changed = [k for k in a if a[k] != b[k]]
        expect(changed, ["message"] if other_phase else [])
        if not options.capture:
            print(label, *(f"{k}={'different' if k in changed else 'equal'}" for k in a))

    pair("refusal", [REFUSED, UNSUPPORTED, took()], [UNSUPPORTED, REFUSED, took()],
         [STUTTER, NAMED], "named")
    pair("rewind", [took()], [took(ZERO)], [NAMED], "named")
    pair("tail", [took(ONE)], [took(ONE, ZERO, end=ONE)], [BAD], "during")
    pair("control", [took(ZERO, end=ONE)], [took(ZERO, ONE)], [START, BAD], "after", "during")


if __name__ == "__main__":
    main()
