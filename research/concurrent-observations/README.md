# Experimental bank observations (#199, step 1)

Offline fixtures for [concurrent driving](../../docs/research/concurrent-driving.md)
and [F0004](../../spock/docs/rfds/F0004-concurrent-drivers.md). Vrai base
`dfe1078006c863c5dc94f80c212a4f7f457b7e9e`. The experimental recipe reads
`specs/bank/bank_cap8.spock` from testbed commit
`3c672a881c9f5ded920aeb90b56f5dba8e2634f0` via Git, leaving its checkout alone.
It uses the striped driver's `four_accounts` model.

In this directory use `just build` (Rust 1.97) or set `SPOCK` to an existing
binary. Set `TESTBED` if the clone is outside `~/github/conformance-testbed`.
Run `just experimental` with uv and Python 3.10+. The script requires
`--experimental`. A zero recipe exit means the eight expected outcomes
were reproduced, including rejections and inconclusive runs.

## Reading the evidence

Each call in observations.py has invocation and return ordinals. The
enumerator tries every permutation respecting lane order and return before
invocation. It starts from zero and checks each deposit result (cap 8),
refusal, audit and join on the same path. Only amounts 1 and 2 occur.
The output gives each order and its first conflicting ID or `ok`.

Independently, the translator writes four JSONL logs per case under
`.target/logs/`, with a call-to-line map and Spock's JSON report.
Only the prefix observes reset. Deposits show just the returned balance.
Clocks count other lanes' returns at invocation and the local return
ordinal, including omitted calls. J is a full stutter after both lanes.
The checker uses breadth-first strict multi-log replay.

| Case | Legal / possible | Observed strict result |
|---|---:|---|
| Stale mask | 0/3 | 14, P cannot return 9 after J shows A=7 |
| Mask control | 3/3 | 0, P judged disabled in 1 of 1 states |
| Lost update | 0/2 | 14, the second deposit cannot return 1 |
| Lost control | 1/2 | 0, UV despite V returning first |
| Future read | 0/1 | 14, R returns before W starts |
| Overlapping read | 1/2 | 0, WR explains the same observations |
| Unjudged refusal | 0/3 | 0, zero probes, projected match only |
| Mask control with one-state limit | 3/3 | 150, search width reached 2 |

S and T bring A to 4. X overlaps Y then Z in both mask cases. The control
allows X to publish first and delay its reply. XYZ, YXZ and YZX all give
A=7 and B=1 at J. Only the serial probe P distinguishes the outcomes.

The only apparent false pass is the known F0004 projection. F refuses an
enabled deposit while B is in flight. All full orders fail at F. Its lane
next emits L with ordinal 2. Strict replay sees no F and matches the
remaining history. Both this result and the search limit are inconclusive
for full conformance. Unexpected checker errors fail the recipe.

Observed with Spock 0.15.0 (f1dbc27), SHA-256
`7157c0e66244d5a28178c6e870757b23a64c151cfbf5f2eb7d388c5893355c7b`.
Its revision and the base share Spock tree
`67c53ab5ed0851c337263aac47f64952a1cb3634`.

## Shortcuts

No additional step 1 deferrals. These are constructed histories. Live
scheduling, replay packaging and refusal-aware search remain outside this
experiment as described in the linked design.
