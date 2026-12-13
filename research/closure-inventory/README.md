# Experimental closure inventory (#163)

In this directory, `just experimental-report` writes JSON to stdout.
`just experimental-controls` runs that same recipe and checks its decoded
fields against the ledger, including every model and temporal request.
Both use Python with optimization level 2 and disable Git replacement refs.
The default recipe lists commands. There is no build or CI gate.

At `ee94f371f70268a3602b3efdc0ec319ab429ec07` the
[translation census](../translation-gaps/README.md) and
[F0019 ledger](../../ci/props_expected.txt) agree on all 264 model keys,
557 requests and model settings. The report checks both SHA-256 pins
before using the snapshots. The census was captured earlier and itself
uses ledger answers. Agreement checks accounting, not independent execution.
Nine external testbed requests have no corpus model row and are excluded.

## Reading the snapshot

Each key includes entry path and model. Binding fingerprints are SHA-256.
100 models declare fairness. Lean expansions and IR binders can differ
under quantification. The 33 constrained models (25 fair) have effective
state or step constraints. The ledger combines these kinds.

| Recorded Lean model evidence | Closure field | Models |
| --- | --- | ---: |
| Run with ok, open or safety not shown | prerequisite_passed | 90 |
| Run with machine closure not shown | unestablished | 2 |
| Blocked, slow or no-temporal | unchecked | 172 |

[propsLine](../../formal/Pipeline/Pipeline/Surface/Cli.lean#L103-L126)
reports a shared [blocker](../../formal/Pipeline/Pipeline/Surface/Verify.lean#L526-L540)
before individual verdicts. The [adapter](../../ci/props.py#L239-L270)
uses open when there is no reason and the aggregate failed. Thus the first
row records passage of the closure prerequisite for that run, including
48 models with declared fairness. It says nothing about a different fairness
setting, which branch of the check passed, or whether safety held.

Of 23 fair models without temporal requests, five have runs and 18 are
unchecked. Two of the 23 have no requests of any kind. All constrained
models are unchecked for closure. Neither a Rust success nor a reported
violation settles closure. Both fair_recovery runs with fairness are
inconclusive even though Rust reports different outcomes.
**Zero demonstrated failures** means the snapshots provide no validated
negative evidence. A negative checker result alone lacks the exactness
premises described in [F0023](../../docs/F0023-property-ledger.md#L87-L89).

Of 151 temporal requests, 41 have translator errors and 110 translated.
The latter include 19 blocked by constraints and five unsupported shapes.
The [gap inventory](../../ci/props_inventory.txt) records no antecedent
reachability check. All 151 carry unchecked wherever applicable, including
55 with an established Lean answer. This does not count syntactic triggers,
classify them as unreachable or establish non-vacuity. No checker was rerun
and no source-level guarantee follows.
