# Experimental Spock parity fixtures (#319)

Run `just experimental-verify /absolute/path/to/spock` here with a prebuilt
candidate that supports `check --local`. Every invocation forces local execution,
even with a saved cloud default. The recipe runs each model with one worker,
ordinary settings and then `--exact`, without cache or config. Repeat with
`SPOCK_VM=1` for the VM. It checks one identified JSON report, raw exit and outcome, no
unchecked requests, distinct and generated counts, depth and the trace of
`x`. Expectation grading is disabled.

By default the candidate must explicitly refuse action guards and predicate
patterns before exploration. The diagnostic must identify the feature directly,
for example `unsupported action match guards` or `predicate patterns are not supported`.
A file or model name alone cannot establish why the check failed.
Add `--guards` or `--patterns` to require the corresponding behavior instead,
including the invalid cases. Use both for the unrestricted development
comparison. These switches select fixture expectations only.

| Cases | What distinguishes them |
| --- | --- |
| `ordered`, `first`, `fallthrough` | At zero both leading guards match. The first wins. At one the second wins. The counterexamples must visit 0, 1 and 0, 1, 2 respectively. Evaluating the third guard eagerly would divide by zero. |
| `guard_error`, `guard_type` | Moving the division first must expose the error at zero. An unreachable integer guard still fails type checking. |
| `bounded`, `changed` | Canonical state predicates accept a Boolean return annotation. The false `always` property produces a named invariant counterexample. |
| `annotation`, `arity` | Reject a Boolean body annotated as Int and a three-state predicate, even when extra arguments are unused. |
| `pair`, `changed_pair`, `tuple_arity` | Destructuring a pair binds locals inside a one-state predicate. Reject a three-component pattern on that pair. Internal errors fail the check. |
| `exact` | An independent spare bit doubles the state space. Both runs must report 4 distinct states, 9 generated and depth 3. |

`just experimental-controls` runs offline with Python optimization level 2.
It substitutes CLI reports to check argument placement, specific diagnostics
and failure on an empty inventory. It never launches Spock.

These small models distinguish reduced counts from exact counts. They do
not establish that partial-order reduction (POR) ran or that a particular
reduction caused a difference. At the pin a distinct-state cap disables POR.
The default engine starts in the VM and may promote hot code to the JIT.
A run with `SPOCK_VM=0` alone gives no evidence of native code execution.

The comparison target is leostera/spock
`fdb414a41f8aa5566b05e8f2e563a3902ef4b191`. These probes can fail on that
source. They exercise the Rust side of the [F0019](../../docs/F0019-surface-semantics.md)
questions about arm order and predicate binding. They establish no Lean
agreement or feature admission.

## Checked arithmetic in the 0.18 sync

Spock v0.18.0 (`59c04aa3b50a7cb5f9dc74837fcf101a427d4668`) treats division
in the combined `audit2_5` proof as unbounded. Under F0017, invariant `true`
admits `x = -9223372036854775808`. The quotient `x / -1` exceeds i64 by one.
This is a counterexample to induction. From `x = 0` the model stays at zero.
The remainder `x % -1` is always zero, including at that pre-state.

The `solver` recipe runs `audit2_5_checked_division_overflows_at_min` for
the precise overflow witness and `audit2_5_remainder_by_minus_one_is_defined_for_every_int`
for the proof. It also checks the encoder obligations and the `modmin` and
`modzero` cases through proof and bounded symbolic execution.

See [F0017 §5](../../docs/F0017-proof-certificates.md#checked-division-and-remainder-in-319-impl).
