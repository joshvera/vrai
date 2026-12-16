"""Experimental Spock CLI probes. Check actual results independently of grading."""
import argparse
import json
import re
import subprocess
from dataclasses import dataclass
from pathlib import Path


@dataclass(frozen=True)
class Case:
    source: str
    model: str
    counts: tuple[int, int, int] = (0, 0, 0)
    violation: str = ""
    trace: tuple[int, ...] = ()
    diagnostic: str = ""
    feature: str = ""


GUARD = "guard"
PATTERN = "pattern"
# Match the reason itself. Names like guards.spock and tuple_arity occur in
# unrelated diagnostics, including selection and parse failures.
FEATURE_NAMES = {
    GUARD: r"(?:action (?:match )?|match )guards?",
    PATTERN: r"predicate (?:closure )?patterns?",
}
CASES = (
    Case("exact", "exact", (4, 9, 3)),
    Case("guards", "ordered", (3, 4, 3), feature=GUARD),
    Case("guards", "first", (2, 2, 2), "skips_one", (0, 1), feature=GUARD),
    Case("guards", "fallthrough", (3, 3, 3), "skips_two", (0, 1, 2), feature=GUARD),
    Case("guard_error", "guard_error", (1, 1, 1), trace=(0,),
         diagnostic="computing the successors of a state: division by zero", feature=GUARD),
    Case("guard_type", "guard_type", diagnostic="expected `Bool`, found `Int`", feature=GUARD),
    Case("predicates", "bounded", (2, 3, 2)),
    Case("predicates", "changed", (2, 2, 2), "unchanged", (0, 1)),
    Case("annotation", "annotation", diagnostic=r"expected `Int`, found `Bool`|expected `Bool`, found `Int`"),
    Case("arity", "arity", diagnostic="a predicate takes one state, or two for a step"),
    Case("pattern", "pair", (2, 3, 2), feature=PATTERN),
    Case("pattern", "changed_pair", (2, 2, 2), "unchanged", (0, 1), feature=PATTERN),
    Case("tuple", "tuple_arity", diagnostic="the tuple has 2 components", feature=PATTERN),
)


def verify(binary: Path, case: Case, excluded: bool, exact: bool) -> None:
    source = case.source + ".spock"
    command = [binary, "check", "--local", "--no-cache", "--no-config", "--workers", "1",
               "--ignore-expect", "--json", "--model", case.model]
    if exact:
        command.append("--exact")
    run = subprocess.run([*command, source], capture_output=True, text=True, timeout=30)
    try:
        report = json.loads(run.stdout)
    except ValueError as error:
        raise ValueError(f"exit {run.returncode}, expected one report: {run.stdout} {run.stderr}") from error

    def require(ok: bool, reason: str) -> None:
        if not ok:
            raise ValueError(f"{reason}, exit {run.returncode}, got {report}")

    require(report["spec"] == source and report["model"] == case.model, "wrong case")
    require(report["unchecked"] == [], "unchecked requests")
    counts = tuple(report[k] for k in ("distinct", "generated", "depth"))
    outcome = report["outcome"]
    if excluded or case.diagnostic:
        require(run.returncode == 150 and outcome["kind"] == "error", "expected error")
        message = outcome["message"]
        require(not re.search(r"internal error|panic|engine failed", message, re.I), "internal failure")
        if excluded:
            name = FEATURE_NAMES[case.feature]
            refusal = rf"(?:unsupported {name}|{name} (?:is|are) not (?:yet )?supported)\.?"
            require(bool(re.fullmatch(refusal, message, re.I)), "expected explicit feature refusal")
        else:
            require(bool(re.fullmatch(case.diagnostic, message)), "wrong diagnostic")
    elif case.violation:
        require(run.returncode == 12 and outcome["kind"] == "invariant"
                and outcome["name"] == "State::" + case.violation, "wrong violation")
    else:
        require(run.returncode == 0 and outcome["kind"] == "ok", "expected success")

    target = (0, 0, 0) if excluded else case.counts
    require(all(type(n) is int for n in counts) and counts == target, f"expected counts {target}")
    require(isinstance(report["trace"], list), "expected a trace array")
    states = [step["state"]["x"] for step in report["trace"]]
    xs = () if excluded else case.trace
    expected = [[x, x + 1] for x in xs] if case.feature == PATTERN else list(xs)
    # JSON distinguishes Boolean values from 0 and 1, unlike Python equality.
    require(json.dumps(states) == json.dumps(expected), f"expected x trace {expected}")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--experimental", action="store_true", required=True)
    parser.add_argument("spock", type=Path)
    parser.add_argument("--guards", action="store_true", help="require action guard support")
    parser.add_argument("--patterns", action="store_true", help="require predicate pattern support")
    args = parser.parse_args()
    if not CASES:
        raise SystemExit("empty fixture inventory")
    enabled = {"": True, GUARD: args.guards, PATTERN: args.patterns}
    binary = args.spock.resolve(strict=True)
    failures = 0
    for case in CASES:
        for exact in (False, True):
            label = f"{case.model} {'--exact' if exact else 'default'}"
            try:
                verify(binary, case, not enabled[case.feature], exact)
            except (KeyError, TypeError, ValueError, subprocess.TimeoutExpired) as error:
                print(f"FAIL {label}: {error}")
                failures += 1
            else:
                print(f"PASS {label}")
    if failures:
        raise SystemExit(f"{failures} of {2 * len(CASES)} checks failed")


if __name__ == "__main__":
    main()
