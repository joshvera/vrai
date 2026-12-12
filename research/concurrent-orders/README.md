# Experimental bounded bank orders

Offline [F0004](../../spock/docs/rfds/F0004-concurrent-drivers.md) fixtures
for #199. Vrai base `28028a9a649358750e02e327077ca31976c4d532`.
The serial evaluator and JSONL encoder come from the reviewed
`concurrent-observations` fixtures at `667edcb7d04016e67e3f316c1371544fe142595d`.
The experiment reads `specs/bank/bank_cap8.spock` from testbed commit
`3c672a881c9f5ded920aeb90b56f5dba8e2634f0` with Git. It uses `four_accounts`.

Here, run `just build` (Rust 1.97) or set `SPOCK` to a binary. Set
`TESTBED` if the clone is outside `~/github/conformance-testbed`. Run
`just experimental` with uv and Python 3.10+. The script requires
`--experimental`. Each directory under `.target/logs/` contains the calls
and first conflict per order in `history.json` (null means legal), four
logs, a call-to-line map and the checker's JSON report.

## Bound

Shuffle all invocation and return endpoints for each lane pair below.
Uppercase starts a call, lowercase completes it. Each lane waits for its
own return. U and V each deposit one into A, B deposits one into B and
R audits all accounts. Each history starts at zero. A full stutter J
observes the join after both lanes complete, outside the call count.

| Left | Right | Schedules | Observations per schedule | Histories |
|---|---|---:|---:|---:|
| R | V | 6 | 4 | 24 |
| U | V | 6 | 8 | 48 |
| UR | V | 15 | 16 | 240 |
| UR | VB | 70 | 16 | 1,120 |

For R/V, V returns 1 and both R and J independently show A in {0,1}.
Otherwise vary each A deposit return, A at J and A at R when present
independently over {1,2}. B returns 1. R sees B=0 and J sees B=1
if B was called, zero otherwise. C and D stay zero.

The oracle tries each permutation consistent with lane order and every
return before a later invocation. A single order must explain all
results through J. Separately, the encoder counts completed calls at
invocation for each vector clock and includes the local call itself.
Only the prefix observes reset. Strict breadth-first multi-log replay
must match (0) exactly when a legal order exists and diverge (14)
otherwise. Unexpected errors fail the recipe. For a disagreement the
runner replays subsets by increasing call count, preserving times,
observations, J and mismatch direction, and prints a smallest witness.

## Evidence

Spock 0.15.0 (28028a9a) agreed on all 1,432 ordinary histories.
There were no ordinary disagreements to minimize.

| Calls | Matched (0) | Diverged (14) |
|---|---:|---:|
| 2 | 20 | 52 |
| 3 | 31 | 209 |
| 4 | 103 | 1,017 |
| Total | 154 | 1,278 |

| Fixture | Legal orders / possible | Reason |
|---|---:|---|
| 0003-RrVv-1-1 | 0/1 | R sees V before V starts |
| 0007-RVrv-1-1 | 1/2 | V can take effect before R returns |
| 0043-UVvu-12-0-2 | 1/2 | U then V, even though V returns first |
| 0041-UVvu-11-0-2 | 0/2 | Same final A=2, both claim the first increment |
| 0042-UVvu-12-0-1 | 0/2 | Compatible returns, stale join |

The refusal control FBfUbu omits an enabled deposit F while retaining
its ordinal in U's clock. The full history fails in all three orders.
The smallest projection example keeps only F and a zero join. Neither
match judges F. The limit control uses UBbu with two valid orders. It
matched without a limit (0) and exhausted a one-state budget (150). Both controls are
inconclusive for full conformance and excluded from ordinary totals.

## Shortcuts

No additional deferrals. This compares constructed histories for the
listed programs only. It makes no claim about live drivers or all bank
operations.
