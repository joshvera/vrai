# Experimental walk budget for #200

This clean generation preflight covers runs 100 and 200 from the
[paired budget](../../docs/research/walk-baseline.md). Each model, run
and policy gets 600 transitions. Walk k uses 1000000 × run + k for
0 ≤ k < 999. Only ordered action and argument pairs after initialization
count. Each request is the smaller of the policy length and the unspent
balance. A no_moves stop spends only the actual length. Empty walks
consume seeds. Exhaustion rejects the capture with the empty count and
remaining balance. No partial JSONL is published.

## Reproduction

Use this directory's justfile. The experimental capture and verify recipes
take the original [dispatch](../walk-dispatch/README.md) scratch path,
the required --experimental flag and an optional local testbed path.
Capture emits one JSON line per cell with walk boundaries, seeds, draws,
requests, weights, actual lengths, stops and ordered inputs. Progress goes
to stderr. Verify compares the entire stream to capture.sha256 with invalid
parent overrides. Test takes an optional runner directory. Python runs
optimized in all recipes.

Local origin/main was 45e3326b117c33f6ab32cbdf7bee3672f977ac25.
Its walk-s60 directory matches d9c13aa58cb27b7a1b2c890fc83a3a06b3eac7f1.
Both reviewed captures are pinned by digest. The release receipt and
Spock SHA-256 1ffaa37dc257495182cc7e61d33aae8a6609c7c0fd82bf468d8497b1a8195cce
are checked before and after generation. Source is Vrai
2820aa0996ee7efcf5306a0b59ce1c318b0d0927. Specs, imports and sampler
come from testbed 3c672a881c9f5ded920aeb90b56f5dba8e2634f0 via
replacement-disabled Git reads and digest checks.

D60 uses explicit uniform. Each block rechecks the reviewed W60 scores
and winner, then freezes the vector (explicit uniform for KVS).
S60 uses the [reviewed Python draw](../walk-s60/s60.py) in frozen
declaration order with explicit zeros. The six first draws are checked
against the reviewed Rust-backed capture. Subsequent draws use Python
alone. Every first walk must reproduce the original ordered inputs.
A second generation of each cell must match the first including metadata.

## S60 zero weights

The audit at 5aef14f counted 272 zero picks in 451 transitions. Testbed
eval.rs lines 558–584 assigns zero to masked-out actions. In pinned
spock/crates/spock_engine/src/search.rs lines 2896–2942 the engine drops
stutters, then draws by weight among actions with moves. Missing weights
default to one. When the total is zero it draws uniformly among those
actions. Explicit zero therefore gives conditional exclusion.

For those six exact vectors, audit_zeros checks each regenerated pre-state
against the positive action guards. Paxos needs a higher promise or a
permitted vote that would change state. Two-phase needs an enabled
commit, a working RM or an abort delivery that changes an RM. KVS needs
an open transaction with an absent key for add or a present key for
remove. The first KVS vector weights only remove. Initially only open_tx
can move. The second weights both add and remove, so whenever a transaction
is open at least one positive action can move.

## Controls

The base has no budget implementation. In a separate detached checkout
of 45e3326b I added a deliberately incomplete loop as a negative control.
It reused the starting seed and full limit, subtracted requested length,
returned partial results on exhaustion, compared totals alone and
counted zeros without checking guards or positions. This is a seeded
fault experiment, not evidence of a pre-existing bug in main.

- `just test /private/tmp/budget.Q0MSbD/red/research/walk-budget` exited 1.
  All 11 assertions failed. The loop repeated 100000000, spent only 120
  actual transitions on twelve-step walks, requested 60 instead of 36
  after 12 × 47, and returned after 10 of 999 seeds on the empty prefix.
  It accepted exhaustion, wrong counts, reordering, empty comparisons,
  an available positive alternative, an impossible positive pick and
  missing zero positions.
- `just test` passed all 11, none skipped, including 989 empty walks
  followed by 10 full walks and rejection after 999 empties.
- `just capture /private/tmp/walk.hCaaJD --exper` exited 2.
  Two early full attempts timed out on KVS --show-weights with zero
  stdout bytes. Calibration now has a separate 300 second timeout.
  The 30 second walk subprocess timeout is not a replay cell watchdog.

## Results

`SPOCK_VM=invalid SPOCK_WALK_ARGS=--bogus just capture /private/tmp/walk.hCaaJD --experimental`
exited 0. Each entry gives walks / final request for 600 generated
transitions. Both repeats matched for all 18 cells, none skipped.

| Model | Run | D60 | W60 | S60 |
|---|---:|---:|---:|---:|
| three_ballots | 100 | 45 / 18 | 44 / 10 | 44 / 3 |
| three_ballots | 200 | 44 / 10 | 46 / 4 | 46 / 5 |
| three_rms | 100 | 104 / 3 | 70 / 4 | 103 / 5 |
| three_rms | 200 | 108 / 6 | 67 / 3 | 100 / 2 |
| small | 100 | 10 / 60 | 10 / 60 | 3 / 57 |
| small | 200 | 10 / 60 | 10 / 60 | 5 / 92 |

The 487,139-byte capture contains 10,800 ordered pairs in 869 walks
per pass. Recounting from inputs gave 809 early stops, 134 clipped
requests and zero empty walks. Clipping can happen repeatedly near
the end when the shortened walk itself runs out of moves.

All 272 zero picks had no positive move in the preceding state.
Paxos contributed 14 and 5, two-phase 3 and 1, KVS 248 and 1.
All 179 positive picks passed their corresponding action guard.
This is expected uniform fallback on available moves, with no evidence
of a sampler or record error. The guard check covers action availability
for these vectors only. It does not independently validate every argument
or prove the distribution of the random draws.

Local origin/main advanced during generation. Bundle base
c452e1626db5891050e0080568019f2948b84aa9 has identical harnesses.
In a fresh checkout there, `just test` passed 11 of 11 and
`just verify /private/tmp/walk.hCaaJD --experimental` exited 0, reproducing
the full digest with another two passes of all 18 cells.

## Shortcuts

No requested generation case deferred. Empty walks were exercised with
controlled lengths. No driver replay, timing comparison, mutant campaign,
Cargo build or Lean check. GitHub access failed, so remote freshness,
issue details and latest reviews remain unverified.
