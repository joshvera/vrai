# Keep protocol pilot runner ledger

Count aggregate hosted Linux job time for pilot workflows, including setup,
log scans, failed attempts and cancellations. Independent checks triggered by
repository pushes are outside this ledger. Times below are seconds.

## V3 authorization, 2026-12-17

Josh approved 620 additional hosted runner-minutes (37,200s). This raises
the cumulative cap from 37,800s to 75,000s. The final #458 bounded rerun
below charged 70s after V2's 35,360s, so 35,430s have been used.
The [V3 plan](V3-PLAN.md) caps this phase at 39,600s. Use the smaller
cumulative balance of **39,570s (659m30s)** for admission.
Check the full ceiling of each arm before starting it.

Josh approved the sealer's [recorded port](https://github.com/vrai-lang/vrai/issues/431#issuecomment-7805687806)
to `f0207aa42deab92288467ddf76d595a1f44676e1`, published at 12:18:40Z.
It links `1d359b6d6a0e8da54186bf2570a23c8df0635789622ac2cb67ca2ade3a458324`
to the original `06414217baf8801a062ef88c47fbabb4ea87b4a7ed8137c5a13bde07d6b66e3d`.
The evaluator confirmed both builds compile for every row.

### V3 dispatches

Wall seconds include queues. Charges sum the active job seconds, including
registration and log scan, in job start order. Balance starts at 39,570s.

| Run | Arm | Ceiling | Jobs | Charge | Wall | Balance | Result |
|---|---|---:|---|---:|---:|---:|---|
| [50051365314](https://github.com/vrai-lang/vrai/actions/runs/50051365314) | clean | 960 | 14 + 164 + 179 + 6 | 363 | 497 | 39207 | Cancelled on review hold, no credit |
| [50056821996](https://github.com/vrai-lang/vrai/actions/runs/50056821996) | clean | 960 | 8 + 159 + 283 + 8 | 458 | 676 | 38749 | Matched V2 digest |
| [50058928016](https://github.com/vrai-lang/vrai/actions/runs/50058928016) | repeat | 960 | 8 + 157 + 291 + 7 | 463 | 518 | 38286 | Matched V2 digest |
| [50060975155](https://github.com/vrai-lang/vrai/actions/runs/50060975155) | repeat | 960 | 7 + 168 + 192 + 9 | 376 | 390 | 37910 | Matched V2 digest |
| [50062904520](https://github.com/vrai-lang/vrai/actions/runs/50062904520) | dev1 | 1800 | 11 + 187 + 7 | 205 | 219 | 37705 | M2/M3 diagnostic time differed, no credit |
| [50064604523](https://github.com/vrai-lang/vrai/actions/runs/50064604523) | dev1 | 1800 | 13 + 189 + 6 | 208 | 216 | 37497 | M1–M3 detected and replayed |
| [50065579941](https://github.com/vrai-lang/vrai/actions/runs/50065579941) | dev2 | 1800 | 11 + 201 + 7 | 219 | 227 | 37278 | M4–M6 detected and replayed |
| [50066526700](https://github.com/vrai-lang/vrai/actions/runs/50066526700) | history | 2160 | 8 + 166 + 9 | 183 | 191 | 37095 | pr55 enabled still exhaustive, no credit |
| [50068026319](https://github.com/vrai-lang/vrai/actions/runs/50068026319) | history | 2160 | 7 + 194 + 7 | 208 | 217 | 36887 | 4/4 history groups detected and replayed, 16 tests listed |
| [50069120730](https://github.com/vrai-lang/vrai/actions/runs/50069120730) | freeze | 420 | 12 + 67 + 8 | 87 | 96 | 36800 | Freeze emitted, pending manifest review |
| [50069793903](https://github.com/vrai-lang/vrai/actions/runs/50069793903) | warm_control | 420 | 12 + 117 + 6 | 135 | 145 | 36665 | Passed, prebuilt binaries |
| [50070636904](https://github.com/vrai-lang/vrai/actions/runs/50070636904) | warm_contract | 960 | 7 + 165 + 192 + 5 | 369 | 385 | 36296 | Matched V2 digest |
| [50072593796](https://github.com/vrai-lang/vrai/actions/runs/50072593796) | warm_control | 420 | 11 + 131 + 6 | 148 | 162 | 36148 | Passed, prebuilt binaries |
| [50073483886](https://github.com/vrai-lang/vrai/actions/runs/50073483886) | warm_contract | 960 | 7 + 121 + 183 + 7 | 318 | 329 | 35830 | Matched V2 digest |
| [50075367818](https://github.com/vrai-lang/vrai/actions/runs/50075367818) | warm_control | 420 | 9 + 159 + 5 | 173 | 187 | 35657 | Passed, prebuilt binaries |
| [50076186500](https://github.com/vrai-lang/vrai/actions/runs/50076186500) | warm_contract | 960 | 12 + 128 + 188 + 11 | 339 | 350 | 35318 | Matched V2 digest |
| [50078026530](https://github.com/vrai-lang/vrai/actions/runs/50078026530) | warm_control | 420 | 10 + 168 + 6 | 184 | 194 | 35134 | Passed, prebuilt binaries |
| [50078857575](https://github.com/vrai-lang/vrai/actions/runs/50078857575) | warm_contract | 960 | 8 + 138 + 178 + 6 | 330 | 342 | 34804 | Matched V2 digest |
| [50080648251](https://github.com/vrai-lang/vrai/actions/runs/50080648251) | warm_control | 420 | 13 + 174 + 6 | 193 | 204 | 34611 | Passed, prebuilt binaries |
| [50081453028](https://github.com/vrai-lang/vrai/actions/runs/50081453028) | warm_contract | 960 | 6 + 140 + 237 + 11 | 394 | 418 | 34217 | Matched V2 digest |
| [50083265086](https://github.com/vrai-lang/vrai/actions/runs/50083265086) | cold_control | 420 | 6 + 69 + 7 | 82 | 91 | 34135 | Empty Cargo home and targets |
| [50083878267](https://github.com/vrai-lang/vrai/actions/runs/50083878267) | cold_contract | 1620 | 9 + 327 + 6 | 342 | 352 | 33793 | Matched V2 digest, empty Cargo home and targets |
| [50089572814](https://github.com/vrai-lang/vrai/actions/runs/50089572814) | preflight | 420 | 7 + 80 + 11 | 98 | 107 | 33695 | Public evaluator regression passed, 5/5 |

The pre-review run on the pinned V2 branch started at 12:20:02Z.
Cancellation was requested at 12:27:23Z on the review hold. The final
scan completed and the workflow closed at 12:28:19Z. Charge **363s
(6m03s)**, leaving **39,207s (653m27s)** under the cumulative limit.
No clean repetition, timing or detection credit. No subsequent dispatch
before independent review.

### V3 public checkpoint, 2026-12-17

After the hold, 21 dispatches used **5,414s (90m14s)** of 39,207s.
Including the cancelled run, V3 used 5,777s (96m17s). The pilot stands
at 41,207s of 75,000s, leaving **33,793s (563m13s)**. No private cases
have been opened or charged by this lane. The next gate is review of
[the freeze at b2916393](https://github.com/vrai-lang/vrai/blob/b29163935e2ce68040f367f539d8e7177439250e/research/vrai-symmetry/FROZEN.sha256),
SHA-256 `0eca2ce0bc405ee5471ebee1fa472c1790ff2283fafeaa60d34cf06790ef811d`.

All three clean repetitions on `f0207aa4` matched the frozen normalized
digest `b9711caf3367e047361e35808158530706270708de4ec2a133f1d00808ff1cac`.
Each passed 84 schedules, 12 obligations, 64 seeds and 100 matrix cells,
with 312 deliveries, 134 insertions, 134 published rows, 70 changed
winners, 64 concrete changes and 54 witness schedules.

The first development attempt compared elapsed seconds in the rendered
M2 and M3 rejection messages. The rerun at `84e42825` retained counts,
traces, steps and raw reports, excluding only this time from comparison.
Both batches passed, with 6/6 public detections and independent replays.
BothBad 3,9 stayed clean for M2 and M6. The first history attempt retained
a second exhaustive guard in the optimized enabled path. At `f1a720a6`
the historical copy restored early exit there too. All four clean groups
and all four historical reintroductions passed, including 16 pr55 and
12 choose-tie symmetric discrepancies. Both failed attempts receive zero
credit. The freeze binds the default-feature comparator and lists all
16 tests. Listing is not a baseline pass on a fault.

### Binding wall time

The linked control and contract durations are creation to completion
including queues, in seconds. The final column sums active job seconds.
The V2 preliminary pair is excluded.

| Pair | Control | Contract | Delta | Limit | Charged |
|---|---:|---:|---:|---:|---:|
| Warm 1 | [145](https://github.com/vrai-lang/vrai/actions/runs/50069793903) | [385](https://github.com/vrai-lang/vrai/actions/runs/50070636904) | +240 | 300 | 504 |
| Warm 2 | [162](https://github.com/vrai-lang/vrai/actions/runs/50072593796) | [329](https://github.com/vrai-lang/vrai/actions/runs/50073483886) | +167 | 300 | 466 |
| Warm 3 | [187](https://github.com/vrai-lang/vrai/actions/runs/50075367818) | [350](https://github.com/vrai-lang/vrai/actions/runs/50076186500) | +163 | 300 | 512 |
| Warm 4 | [194](https://github.com/vrai-lang/vrai/actions/runs/50078026530) | [342](https://github.com/vrai-lang/vrai/actions/runs/50078857575) | +148 | 300 | 514 |
| Warm 5 | [204](https://github.com/vrai-lang/vrai/actions/runs/50080648251) | [418](https://github.com/vrai-lang/vrai/actions/runs/50081453028) | +214 | 300 | 587 |
| Cold | [91](https://github.com/vrai-lang/vrai/actions/runs/50083265086) | [352](https://github.com/vrai-lang/vrai/actions/runs/50083878267) | +261 | 1200 | 424 |

All five warm pairs and the cold pair met their respective limits.
[Pair records](V3-TIMING.json) preserve UTC endpoints and run IDs.
Warm control and contract builds matched the frozen clean and driver
digests in each pair. Both cold arms ran on `b2916393` against the same
candidate with empty Cargo homes, absent target trees and no restored
cache. The cold build had distinct binary hashes and the same normalized
result. Timing was calculated from the completed hosted metadata and
artifact records outside the Mac test runner. The standalone local
`cold-pair` recipe was not run because critical-lane status was unavailable.

### V3 evaluator preflight, 2026-12-17

[Public regression 50089572814](https://github.com/vrai-lang/vrai/actions/runs/50089572814)
at `be29937d` used 98s of the 420s ceiling. All five tests passed.
The original entry admitted both drivers. The [verified launcher](EVALUATION.md)
accepted the clean bundle and rejected the history driver before any seed.
It also rejected changes to the archived adapter, model, engine and fixture.
The manifest at `b2916393` remains byte-identical. No private evaluation ran.

V3 has now used **5,875s (97m55s)** including failures and cancellation.
The cumulative pilot charge is **41,305s of 75,000s**, leaving
**33,695s (561m35s)** pending review.

## V2 clean checkpoint

Josh approved 30 additional hosted Linux runner-minutes for V2 on
2026-12-17 at 07:13Z. The aggregate cap is now **37,800 seconds (10h30m)**.
With 33,581 seconds spent, V2 opened with **4,219 seconds (70m19s)**
(40m19s plus 30m). Count failed attempts, setup, artifacts and log scans.
Check the sum of all eligible job ceilings against the remaining balance
before each dispatch. Stop on a clean failure or insufficient budget.

Reserve **2,880 seconds (48m)** for the three sequential clean dispatches.
Charge actual job durations after each run. Each dispatch builds on the
same revision with no cross-run cache.

| Dispatch | Registration | Build | Contract | Log scan | Ceiling | Remaining at ceiling |
|---|---:|---:|---:|---:|---:|---:|
| Clean 1 | 60 | 240 | 540 | 120 | 960 | 3,259 |
| Clean 2 | 60 | 240 | 540 | 120 | 960 | 2,299 |
| Clean 3 | 60 | 240 | 540 | 120 | 960 | 1,339 |

The [V1 log](https://github.com/vrai-lang/vrai/actions/runs/49983117560/job/154069390542)
shows 73.86s for both clean builds and 9.84s for 12 drives. Scaling by
482 versus 24 deliveries and allowing one V1 drive per matrix and reference
call gives about 300s of execution. With 25% planning margin rounded up
to whole minutes, the build step gets 120s and the contract step 420s.
Each job also allows 120s for setup and artifacts.

Use `clean` once and `repeat` twice. Both repeats must match the first
clean `v2.json` via `v2_baseline` (`sha:normalized_sha256`). Stop for review
after the clean repetitions. A later warm pair needs at least 1,380s
remaining for control (420s) followed by contract (960s). Recheck the
balance before each dispatch. No retries are planned.

### Actual V2 runner charges

Tested revision `f0207aa42deab92288467ddf76d595a1f44676e1` on
`codex/vrai-in-vrai-v2`. Times are completed job durations, excluding queue
waits and skipped jobs. The baseline normalized SHA-256 is
`b9711caf3367e047361e35808158530706270708de4ec2a133f1d00808ff1cac`.

| Run | Registration | Build | Contract | Log scan | Total | Balance | Result |
|---|---:|---:|---:|---:|---:|---:|---|
| [Clean 1](https://github.com/vrai-lang/vrai/actions/runs/50002676229) | 8 | 151 | 188 | 5 | 352 | 3,867 | Passed, baseline |
| [Clean 2](https://github.com/vrai-lang/vrai/actions/runs/50004423756) | 12 | 152 | 292 | 5 | 461 | 3,406 | Passed, matched baseline |
| [Clean 3](https://github.com/vrai-lang/vrai/actions/runs/50006736826) | 11 | 160 | 174 | 14 | 359 | 3,047 | Passed, matched baseline |

The three runs used **1,172 seconds (19m32s)**. Aggregate usage reached
**34,753 of 37,800 seconds** at the clean checkpoint, leaving **3,047
seconds (50m47s)** before the warm pair. The combined 1,380s ceiling fit
that balance.

Each run passed all 84 schedules and 12 obligations, with 312 deliveries,
134 insertions, 134 published rows, 70 changed winners, 64 concrete changes
and 54 witness schedules. All 64 development seeds and 100 matrix cells
matched. The matrix covered 25 cases on VM and JIT with one and four workers.
All three negative checks passed in each run. The archives include 100
barrier logs per run, separate from the problem-prefix counts.

The four clean history groups (pr55 and c2 through c4) and both MEET
races passed. The c2 constraint, c3 step property and c4 enabled branch
refused at byte ranges 683–705, 675–697 and 380–402 respectively.
MEET reached 1,002 distinct states at depth three. These clean controls
earn no historical detection credit.

### Preliminary warm pair

Opening balance **3,047 seconds (50m47s)**. The warm control ceiling is
420s and the warm contract ceiling is 960s. GitHub rejected the initial
control dispatch by raw SHA at 08:24Z on 2026-12-17 (HTTP 422, no such
ref). No run was created and the charge was zero.

The named ref `codex/vrai-in-vrai-v2-warm` pins the clean revision
`f0207aa42deab92288467ddf76d595a1f44676e1`. Wall time runs from workflow
creation to completion, including queues. Only active job durations are
charged to the ledger.

| Arm | Registration | Build | Contract | Log scan | Charged | Wall | Balance |
|---|---:|---:|---:|---:|---:|---:|---:|
| [Control](https://github.com/vrai-lang/vrai/actions/runs/50010545332) | 13 | 124 | 0 | 5 | 142 | 203 | 2,905 |
| [Contract](https://github.com/vrai-lang/vrai/actions/runs/50011416550) | 9 | 156 | 290 | 10 | 465 | 681 | 2,440 |

The control passed, leaving **2,905 seconds (48m25s)** before the contract.
This covered its full 960s ceiling. The contract passed and matched the
clean normalized digest, including coverage. Both arms built on hosted
Ubuntu 24.04 with a 12 GiB container limit and no cross-run cache. Their
candidate and driver SHA-256 values matched. The contract used its own
prebuilt binaries.

**Preliminary wall-time delta +478s (7m58s)**, 178s above the five-minute
target. The control ran from 08:29:21Z to 08:32:44Z and the contract arm
from 08:34:25Z to 08:45:46Z on 2026-12-17. Active jobs added 323s and
the intervals outside active jobs added 155s (216s versus 61s). This
single pair is preliminary. The registered five warm pairs and one cold
pair remain outstanding.

The warm pair used **607s (10m07s)**. V2 used **1,779s (29m39s)** across
all five dispatches. Total pilot charges are **35,360 of 37,800 seconds**,
leaving **2,440s (40m40s)** at V2 review.

## M1, independent V1 acceptance

The [#458 follow-up ledger](https://github.com/vrai-lang/vrai/blob/ea378830b4478ea17ecba1b851fca04e777a5dff/research/vrai-symmetry/RUNNER-LEDGER.md)
records 33,113 seconds through D3 and the four bounded follow-up dispatches.

| Run | Seconds | Outcome |
|---|---:|---|
| [49979827060](https://github.com/vrai-lang/vrai/actions/runs/49979827060) | 114 | BothGood probe observed successful reevaluation |
| [49982356158](https://github.com/vrai-lang/vrai/actions/runs/49982356158) | 184 | Harness error at `97963637`, no credit. The M2 comparison changed an earlier input through a shared row in the expected table. |
| [49983117560](https://github.com/vrai-lang/vrai/actions/runs/49983117560) | 170 | V1 passed at `2e1f39ad` |

The passing dispatch used 10 seconds for registration, 150 for the contract
and 10 for log scanning. The three runs add 468 seconds for a total of
**33,581 seconds (9h19m41s)**, leaving 2,419 seconds (40m19s) under ten hours.

Independent Codex reviewer `v1_acceptance` returned **READY** on
`2e1f39ad835158cfcc25dd8f2e2621c6b89130ed` against main `6c73e604` after
reviewing the [contract job](https://github.com/vrai-lang/vrai/actions/runs/49983117560/job/154069390542)
and [evidence bundle](https://github.com/vrai-lang/vrai/actions/runs/49983117560/artifacts/17084580208).
The frozen driver used M0 `b18fba7a`. The corrected verifier checks the
two changed fields against the untouched hand answers and requires the
frozen engine to report divergence on replay.

All 12 controlled VM deliveries matched through inspection with zero
stutters, unsupported actions or refusals. BothBad and BothGood used pure
symmetry with the Tag swap and least key `[2,0]`. Drop and Find used a view.

| Pair | Frontier in both orders | Witness |
|---|---|---|
| BothBad | KA at 3 | P → KA |
| BothGood | KA at 3 | None |
| Drop | KA at 3 | None |
| Find | KA at 3 | P → KA |
| Separate | KA at 3, LB at 9 | Q → LB |
| Seen | LB at 9, prior KB unchanged | None |

Isolated M2 on BothBad reached position 3 in order 9,3 but retained KB.
The first difference on line 5 was
`finish_level.batch.result.frontier[0].item.rep` (expected A, observed B).
The witness also retained B. The rejected prefix reproduced byte for byte.
Order 3,9 matched. This checkpoint covers controlled VM delivery only.

## M0 and D3 history

| Run | Seconds | Outcome |
|---|---:|---|
| [49849060909](https://github.com/vrai-lang/vrai/actions/runs/49849060909) | 549 | M0 passed |
| [49889791159](https://github.com/vrai-lang/vrai/actions/runs/49889791159) | 322 | Performance setup failed, retry cancelled |
| [49890965837](https://github.com/vrai-lang/vrai/actions/runs/49890965837) | 218 | Cancelled for harness corrections |
| [49891497324](https://github.com/vrai-lang/vrai/actions/runs/49891497324) | 465 | Setup failed, retry cancelled |
| [49893062250](https://github.com/vrai-lang/vrai/actions/runs/49893062250) | 5,781 | Paired performance passed |
| [49890231614](https://github.com/vrai-lang/vrai/actions/runs/49890231614) | 6,633 | Corpus timed out |
| [49891503934](https://github.com/vrai-lang/vrai/actions/runs/49891503934) | 6,680 | Setup failed, retry timed out |
| [49913262625](https://github.com/vrai-lang/vrai/actions/runs/49913262625) | 5,802 | Partial corpus retained |
| **Before final D3 dispatch** | **26,450** | **7h20m50s** |

## Final D3 plan recorded before dispatch

Josh authorized two additional runner-hours for one final full-corpus D3
comparison. The aggregate cap is now **10 hours (36,000 seconds)**, leaving
9,550 seconds (159m10s). See [the deviation log](DEVIATIONS.md).
No retry, even for a partial comparison.

Build the pinned base 2877d8fb and the branch head once. Verify both binary
digests in every shard. Run four independent jobs with fail-fast disabled.
For each engine, sort distinct (file, model) keys separately within the
oracle and additional sets. Assign zero-based even positions to shard 0
and odd positions to shard 1. Check the model-free ring_spec library
separately in shard 0 of each engine, outside all model denominators.

| Engine | Shard | Oracle | Additional | Total models |
|---|---:|---:|---:|---:|
| JIT, four workers | 0 | 90 | 57 | 147 |
| JIT, four workers | 1 | 89 | 57 | 146 |
| VM, one worker | 0 | 90 | 57 | 147 |
| VM, one worker | 1 | 89 | 57 | 146 |

Keep 120 seconds per binary invocation and compare exits and complete JSON
except top-level seconds. Retain both sides even on failure. Timeouts,
unsupported diagnostics and missing results cannot establish equivalence.
The earlier standalone baseline, lint and performance results remain separate.

Job ceilings are 3 minutes for registration, 32 for the shared build,
4 × 27 for comparison and 15 for the log scan. The maximum is 158 aggregate
minutes (9,480 seconds), leaving 70 seconds under the revised cap.

## Final D3 result, blocked

[Run 49936302366](https://github.com/vrai-lang/vrai/actions/runs/49936302366)
compared 2877d8fb with 3123c518. The single attempt consumed 6,036 seconds
(1h40m36s). Registration took 8 seconds, the shared build 967, JIT shards
1,113 and 1,231, VM shards 1,376 and 1,323, and log scanning 18.
Total spend was **32,486 seconds (9h01m26s)**. The remaining 3,514 seconds
(58m34s) do not authorize a retry.

All four shards uploaded their reports. Both binaries ran on every assigned
model. No job hit its cap. Counts are model pairs, with the oracle subset
included in the total. Each unresolved pair had the same failure on both sides.

| Engine and population | Matched | Mismatched | Timed out | Unsupported | SIGKILL | Missing |
|---|---:|---:|---:|---:|---:|---:|
| JIT, all 293 | 280 | 0 | 5 | 6 | 2 | 0 |
| JIT, 179 oracle | 179 | 0 | 0 | 0 | 0 | 0 |
| VM, all 293 | 276 | 0 | 10 | 6 | 1 | 0 |
| VM, 179 oracle | 175 | 0 | 4 | 0 | 0 | 0 |

- Both engines timed out on `spock_cache_dst`, `spock_check_dst` and
  `ewd998` models `four`, `five` and `six`.
- The VM also timed out on four oracle models, `elevator.safety_large`,
  `elevator.safety_medium`, `key_value_store.medium` and `multi_paxos.mc`.
- `ewd998_chan.trace` timed out on VM and returned −9 on JIT.
  `mc_reachability.graph_7` returned −9 on both engines. These SIGKILLs
  left empty stdout and stderr. The cause is unknown.
- Six models returned exit 150 on both engines. Ghost fields blocked
  `escrow_ghost` models `conserved_escrow` and `leaked_fee`. Generic functions
  blocked `generic_pipeline` models `calibrated_batch` and `unclipped_gain`.
  Struct patterns blocked `order_pipeline` models `unchecked_discount` and
  `validated_orders`.

Excluding the separate matching library diagnostic, each JIT side returned
207 exits of 0, 40 of 12 and 33 of 13 among matched reports. Each VM side
returned 203 of 0, 40 of 12 and 33 of 13. Both engines matched 72 nonempty
traces with 493 steps and one failed proof report (`ddmin_unbounded`, 144
of 149 obligations proved). The explicit checks agreed on 213,672,761
distinct and 1,745,014,360 generated states for JIT, 82,369,624 distinct
and 611,952,913 generated for VM.

All shards verified the same [build](https://github.com/vrai-lang/vrai/actions/runs/49936302366/artifacts/17063368348).
The base SHA-256 was `2b0a00eaa1becb789d6aec25685b2f5d09ff0a4933dc4fea409e3ccc0723dee8`
and the candidate was `9752cc56dd2a4d422f4e514ba634bc0a69152276ac9c4eae9eaae12125ab741a`.
Both match the prior corpus run. The performance candidate digest differs
despite identical crate sources. The cause remains unresolved.

## Targeted evidence for #458

Josh authorized up to one runner-hour for this follow-up. The dispatch
reuses the exact pair from run 49936302366 and verifies each binary against
its recorded digest. Registration, comparison and log scanning have caps of
3, 40 and 15 minutes, respectively. The maximum of 58 minutes fits within
the 58m34s remaining above. No full-corpus rerun is scheduled.

Run all three SIGKILL pairs without a state limit at the original 120 seconds
per invocation. Save peak RSS and host and cgroup memory around each process.
Then run the ten previously timed-out models on both engines, 20 bounded pairs.
Use the same `--max-distinct` on both binaries and engines. The threshold is
100,000 except for `elevator.safety_large`, whose 390,625 initial states
require a higher threshold (500,000) to exercise successors. Stop after the
first whole breadth-first level that exceeds the threshold. A matching exit
20 requires the exact budget cause, count and limit. Compare every JSON field
except top-level seconds. Missing reports, unexpected exits and wall timeouts
(32 seconds per bounded invocation) fail the job.

The six exit-150 models listed above for ghost fields, generic functions
and struct patterns are outside the equivalence claim on both engines.

### Full-budget diagnostics

[Dispatch 49944530169](https://github.com/vrai-lang/vrai/actions/runs/49944530169)
on `0f27cada` failed closed. Each of the six full-budget processes returned
137 with empty stdout and stderr. For each invocation the container's
`memory.events` recorded one additional `oom_kill` at a 12 GiB memory limit.
The [raw artifact](https://github.com/vrai-lang/vrai/actions/runs/49944530169/artifacts/17067441830)
includes host memory snapshots, cgroup counters and GNU time peak RSS.
These results identify memory exhaustion on the rerun. No full model report
was available for any of these three pairs.

| Model | Engine | Base peak RSS (KiB) | Head peak RSS (KiB) | Result |
|---|---|---:|---:|---|
| mc_reachability.graph_7 | JIT | 12,531,256 | 12,534,292 | Both OOM-killed |
| mc_reachability.graph_7 | VM | 12,539,660 | 12,540,464 | Both OOM-killed |
| ewd998_chan.trace | JIT | 12,542,884 | 12,543,956 | Both OOM-killed |

All 20 bounded comparisons matched in this dispatch. Registration took 6
seconds, comparisons 406 and log scanning 14, totaling 426 seconds (7m06s).
The bounded-only dispatch on `codex/d3-bounded` repeats those 20 pairs
without repeating the OOM cases. Its maximum including setup and scanning is
46 runner-minutes, within both the follow-up allowance and the campaign cap.

### Bounded results on codex/d3-bounded

[Dispatch 49945798259](https://github.com/vrai-lang/vrai/actions/runs/49945798259)
at `54c24e30` passed all 20 pairs. The [artifact](https://github.com/vrai-lang/vrai/actions/runs/49945798259/artifacts/17066322965)
contains 40 reports from the pinned binaries. Each report matched its
counterpart in the first dispatch after removing only top-level seconds.
Every invocation returned exit 20 with cause `budget`. No comparison was
missing or mismatched. Every trace was empty. The table gives the actual
counts and depth shared by both binaries and engines after finishing the
level that crossed the distinct-state threshold.

| Model | Threshold | Distinct | Generated | Depth | JIT (4 workers) | VM (1 worker) |
|---|---:|---:|---:|---:|---|---|
| spock_cache_dst.spock_cache_dst | 100,000 | 100,647 | 2,567,215 | 53 | Bounded match | Bounded match |
| spock_check_dst.spock_check_dst | 100,000 | 100,801 | 1,498,576 | 225 | Bounded match | Bounded match |
| ewd998.four | 100,000 | 169,320 | 479,440 | 4 | Bounded match | Bounded match |
| ewd998.five | 100,000 | 420,480 | 924,672 | 3 | Bounded match | Bounded match |
| ewd998.six | 100,000 | 395,264 | 481,280 | 2 | Bounded match | Bounded match |
| elevator.safety_large | 500,000 | 1,328,125 | 6,171,875 | 2 | Bounded match | Bounded match |
| elevator.safety_medium | 100,000 | 112,995 | 485,514 | 3 | Bounded match | Bounded match |
| key_value_store.medium | 100,000 | 112,500 | 654,194 | 10 | Bounded match | Bounded match |
| multi_paxos.mc | 100,000 | 111,677 | 273,383 | 15 | Bounded match | Bounded match |
| ewd998_chan.trace | 100,000 | 494,376 | 2,320,857 | 6 | Bounded match | Bounded match |

The evidence establishes agreement through the reported levels. The original
full comparisons remain 280/293 JIT and 276/293 VM. Four JIT oracle models
already matched without a bound. Counting them only once, each engine has
286 models with either full or bounded agreement. The six excluded models
and `mc_reachability.graph_7` have no equivalence result.

Registration took 6 seconds, comparisons 69 and scanning 6. This adds
81 seconds to the first dispatch's 426. The first two dispatches used **507 seconds
(8m27s)** of one hour. Aggregate pilot spend is **32,993 seconds (9h09m53s)**,
leaving 3,007 seconds (50m07s) under ten hours.

### Verification after merging main

[Dispatch 49977765938](https://github.com/vrai-lang/vrai/actions/runs/49977765938)
at `8eff2e83` failed during container setup. GHCR returned `manifest unknown`.
No model ran. Registration, setup and log scanning took 9, 14 and 6 seconds
respectively, totaling 29 seconds.

After granting the bounded job read-only access to the pinned image,
[dispatch 49977988879](https://github.com/vrai-lang/vrai/actions/runs/49977988879)
at `7ee2d4e6` passed all three harness tests and verified both archived D3
binary digests. The [reports](https://github.com/vrai-lang/vrai/actions/runs/49977988879/artifacts/17080514725)
confirm the same 20 bounded matches above. This adds no new model coverage.
Registration took 7 seconds, comparisons 79 and log scanning 5, totaling 91.

The four #458 dispatches used **627 seconds (10m27s)** of one hour.
Aggregate pilot spend is **33,113 seconds (9h11m53s)**, leaving 2,887 seconds
(48m07s) under ten hours.

### Bounded coverage of the remaining SIGKILL case (#458)

[Dispatch 50025900128](https://github.com/vrai-lang/vrai/actions/runs/50025900128)
at `e2d9c655` ran `d3-gap bounded` on the archived binaries from 49936302366.
The [artifact](https://github.com/vrai-lang/vrai/actions/runs/50025900128/artifacts/17102239531)
records 22 bounded matches. The 40 reports for the
[ten timeout models](#bounded-results-on-codexd3-bounded)
also matched their counterparts in 49944530169 after removing only top-level
`seconds`. The new row completes the set of supported models.

| Model | Threshold | Distinct | Generated | Depth | JIT (4 workers) | VM (1 worker) |
|---|---:|---:|---:|---:|---|---|
| mc_reachability.graph_7 | 100,000 | 148,514 | 219,640 | 33 | Bounded match | Bounded match |

All 44 invocations returned exit 20 with cause `budget` and an empty trace.
Each side finished the first level over the same threshold. For `graph_7`,
level 32 had 95,871 distinct states. The budget stop left `State::termination`
and `State::live` unchecked. Peak RSS was 118,024/117,968 KiB on JIT and
109,032/108,936 KiB on VM (base/candidate). No bounded invocation incremented
`oom_kill`.

The [full-budget diagnostics](#full-budget-diagnostics) reproduced all three
killed pairs on the same binaries under the original 12 GiB limit. Each of
the six processes incremented `oom_kill` by one. The original shards had no
per-process memory counters. This rerun used only bounded searches.

| Engine | Full matches | Additional bounded matches | Unsupported | Total |
|---|---:|---:|---:|---:|
| JIT | 280 | 7 | 6 | 293 |
| VM | 276 | 11 | 6 | 293 |

Each engine now has evidence for 287 of the original 293 models. The four
oracle cases that timed out only on VM already had full JIT matches.
The six exit-150 models remain excluded. No full result changed.

The [V2 ledger](https://github.com/vrai-lang/vrai/blob/729ef223ced0737d8e98e2cdf2cfec9390b5ad9a/research/vrai-symmetry/RUNNER-LEDGER.md)
left 2,440 seconds. The bounded dispatch ceiling was 1,800 seconds (3 minutes
for registration, 12 for the comparison job and 15 for scanning). Actual
charges were 8, 58 and 4 seconds respectively, totaling 70 seconds. This
brings #458 to 697 seconds of its hour and the pilot to **35,430 of 37,800
seconds**, leaving **2,370 seconds (39m30s)**.
