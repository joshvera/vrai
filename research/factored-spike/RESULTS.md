# KILL · Partial factored image run

Josh stopped measurement at the 2026-12-13 01:27 UTC cut. Both named cases
completed all nine triples and exceeded both thresholds. The experimental engine
patch is excluded. The default-path comparison is incomplete.

## Peak memory and wall time

A is the base explicit explorer, B the candidate with its flag off, C the
experimental image, and D the delayed-elimination control. The kill thresholds
were 0.50× for peak RSS and 1.25× for wall time on either case.

| Model | Measure | A median | B median | C median | D median | C/A median [95% CI] | B/A median [95% CI] |
| --- | --- | ---: | ---: | ---: | ---: | --- | --- |
| simple_regular/eight | RSS KiB | 43,776 | 43,872 | 168,464 | 150,080 | **3.826 [3.808, 3.893]** | 1.003 [0.990, 1.008] |
| simple_regular/eight | Wall s | 0.662 | 0.653 | 2.873 | 1.958 | **4.383 [3.506, 5.442]** | 0.970 [0.799, 1.413] |
| key_value_store/small | RSS KiB | 434,592 | 434,720 | 2,524,208 | 6,224,880 | **5.809 [5.789, 5.835]** | 1.001 [0.995, 1.005] |
| key_value_store/small | Wall s | 28.281 | 27.274 | 66.373 | 40.863 | **2.196 [1.856, 3.058]** | 0.935 [0.779, 0.978] |

One warmup per variant, then ABC, BCA, CAB repeated three times. D ran separately
nine times. Ratios use paired observations, with D matched by index. The
[paired results](evidence/paired-ratios.tsv) include ranges and D/A. After the
cut, we calculated percentile intervals from saved pairs only, resampling nine
ratios with replacement 20,000 times per row, seed 263 in table-file order,
using sorted medians 500 and 19,500 (one-based). These intervals cannot
account for changing background load.

## Completion and omissions

The [measurement log](evidence/measure.log) ends with SIGINT (driver exit 130).
It contains **1,253 completed processes**, all exit 0, including warmups and
instrumentation. No further measurements were taken.

- 84 named-case runs, 42 each including two separate storage runs.
- 44 scaling runs, 11 per size. N=4, 6, 8, 10 respectively reached 526, 12,097,
  277,726 and 6,375,622 states. Peak live node and child-slot bytes were
  1,095,584, 7,835,792, 31,101,552 and 88,027,424. Median exploration times
  excluding setup were 12.721, 123.043, 806.345 and 3,358.038 ms. From 4 to 8,
  states grew 528×, bytes 28.39× and time 63.39×. Both 3× growth limits failed.
  N=4, 6 and 10 are candidate-only observations.
- 1,125 default-path processes, 562 complete AB/BA pairs and one unpaired A.
  All 14 JIT and 13 of 14 VM models finished ten pairs. Thirteen 22-pair
  repeats finished. VM `slush` finished six repeat pairs and the A half of
  pair seven. No repeat CI was computed for it. VM `boulanger` never started.
  The final automatic hash recheck and aggregate summary did not run.

The paired 22-pair bootstrap independently blocked promotion for JIT
`game_of_life` (B/A 1.070, 95% CI 1.046–1.129) and VM `tcommit` (1.062,
1.009–1.091). Six repeat increases remained unresolved, four on JIT
(`two_phase`, `sailfish`, `cf1s_folklore`, `boulanger`) and two on VM
(`vote_proof`, `bakery`). Five repeats cleared. No full-corpus speed claim follows.

## Equality and scope

Before timing, [11 tests passed](evidence/final.log) with no failures.
Decoded init sets, each reachable source's successor multiset, frontiers,
final visited sets and ordered reports agreed on the tested cases.
All six named CLI checks returned `ok` with empty traces and no unchecked properties.

```text
eight: distinct=277726 generated=1454776 depth=25 exit=0
small: distinct=3409605 generated=56349379 depth=23 exit=0
179 models: 179 the same, 0 different
```

The last line is the flag-off oracle, which permits cache use. The
[broken join](evidence/red-final.log) exited 101 with extra `Ring(0, None)`.
Conservation preserved all three flights. Both exact schedules passed 64/64
subsets. The retained-holder mutant exited 12. Mixed `once` preserved delivery
of 0 and the error for 1. Removing the winner rejected replay in both init orders.
All [19 injected faults](evidence/mutants-more.log) failed their checks.
The [CLI](evidence/admission.log) refused 30 cases without a verdict.
These are observed Rust results. No Lean proof or general equivalence is claimed.

## Environment and evidence

Git SHA-1 base `a80f373bcb24e8981b6776a2644d60c52d64260e`, replacement refs
disabled. Locked release builds used Cargo and rustc 1.97.1. Binary SHA-256 digests follow.

```text
edc55f47569043af55e18e79721ae68e20ea724f2b54b6277561e41873005b4d  A
35d22685362e959feb14fc0e45800096c296890f48e0dc4228679ecfb4be00f2  B/C/D
```

Shared macOS 27.2 arm64, Apple M4 Max, 16 cores, 128 GiB. No Linux affinity
or isolation. Load varied substantially and the oracle overlapped the named
benchmarks. Darwin rejected the 8 GiB RSS limit. The driver polled every 50 ms
and checked the final wait4 peak in bytes divided by 1,024. Transient excess
could precede termination. It used a 600 s watchdog and monotonic launch-to-exit
timing including compilation. One worker, default packing, no cache, GPU or reductions.

[SHA-256 manifest](evidence/SHA256SUMS) and [executable hashes](evidence/binaries.tsv)
cover the archived evidence. Original logs are under `/private/tmp/factored-spike.DCfjCg`.
The archive includes preliminary failures. The first ring attempt used the wrong
working directory and an early green attempt reused a stale red executable.
Use `red-final.log` and `ring-final.log` for the corrected comparison.
Strict Clippy failed in unchanged `spock_types`. Package-only Clippy exited 0
with two existing warnings, and 32 selected integration tests passed.
