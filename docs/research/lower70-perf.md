# Does #70 slow ordinary lowering?

**No detectable regression** at the registered thresholds for either
#70 alone (M/A) or pinned main (B/A). In [hosted run 49057131302](https://github.com/vrai-lang/vrai/actions/runs/49057131302),
ordinary lowering changed by **−0.37%** for #70 (95% CI −1.37% to +0.72%).
The interval allows a small slowdown. Lowering took **2.31% less time**
on pinned main than on A. That comparison includes later changes.

## Results

Each entry is the geometric mean of the cell median paired ratios,
expressed as a percentage change from A with its bootstrap 95% CI.
A cell is one model at one worker count. Positive values mean more time
or memory.

| Metric | Cells per comparison | M/A, #70 alone | B/A, pinned main |
| --- | ---: | ---: | ---: |
| Lowering time | 28 | −0.37% [−1.37%, +0.72%] | −2.31% [−3.38%, −1.08%] |
| Total check time | 28 | +0.24% [−0.46%, +0.89%] | −0.27% [−0.77%, +0.23%] |
| Total check time, eligible | 20 | +0.18% [−0.04%, +0.45%] | +0.02% [−0.20%, +0.25%] |
| Peak RSS | 28 | +0.07% [−0.03%, +0.15%] | +0.06% [+0.00%, +0.16%] |

All 168 per-cell gates cleared. Both eligible wall-time intervals ended
below +5%. **No lowering cell qualified for the aggregate gate** in either
comparison. Median A lowering times ranged from 0.173 to 1.066 ms, far
below the 250 ms eligibility floor. The all-cell rows are descriptive.
No individual lowering interval lay wholly above zero. The largest M/A
lowering estimate was +4.20% [−1.75%, +10.61%] for `two_phase` with one
worker, a median paired difference of about 9 µs.

### Measurable changes below the gates

Eight whole-check time intervals lay wholly above zero. These pointwise
intervals have no adjustment for multiple comparisons. The absolute
column gives the median paired difference in milliseconds.

| Comparison | Model | Workers | Total check change [95% CI] | Δ ms |
| --- | --- | ---: | ---: | ---: |
| M/A | paxos_tiny | 4 | +2.04% [+0.81%, +2.31%] | +1.53 |
| M/A | vote_proof | 4 | +0.92% [+0.26%, +1.94%] | +1.11 |
| M/A | game_of_life | 4 | +0.63% [+0.13%, +1.15%] | +1.88 |
| M/A | sailfish | 4 | +0.69% [+0.14%, +1.08%] | +14.76 |
| M/A | boulanger | 4 | +2.09% [+0.09%, +4.45%] | +166.28 |
| B/A | lamport_mutex | 1 | +1.40% [+0.47%, +2.67%] | +20.66 |
| B/A | paxos_commit | 4 | +0.51% [+0.10%, +1.27%] | +13.96 |
| B/A | boulanger | 4 | +0.57% [+0.10%, +2.60%] | +45.77 |

Only `boulanger` at four workers appears in both comparisons. Its M/A
absolute interval reached +346 ms, but the relative upper bound of +4.45%
cleared the joint gate. Five peak RSS intervals also lay above zero.
The largest median increase among those five was +0.82 MiB for
`cf1s_folklore` at one worker in M/A (+0.09% [+0.02%, +0.49%]).

### Implication for effect-optin

This corpus gives no performance reason to require effect-optin as a
remedy for ordinary lowering. The whole-check slowdowns do not identify
a lowering cost. The timer covers all of `lower_files`, so it cannot
isolate the return-type map, read-set construction or repeated handler
scans. The experiment did not test effect-optin itself or target
effect-heavy generic and imported traits. Keep the semantic guarantees in place. Any speedup
from narrowing or sharing those checks remains unmeasured.

## Pre-registration

Freeze the three inputs before timing. Compare each candidate to a fresh A.
Only M/A isolates the merge. B/A includes all subsequent changes.

| Arm | Commit |
| --- | --- |
| A, first parent | 69105d4cccb50cc1aef8f5cc6bc5f3d71b16564e |
| M, #70 | 7d3b410b9cd6c810dd559f58ace3dce9365797a0 |
| B, refreshed origin/main | 6f3a1b098f9bf2b88311992d28d00aeac6756d9c |

The branch and initial registration used 7f17c91f358f2198b52ba019e65cebfb0593e520.
Before dispatch, #298 advanced main with two research documents only.
The spock tree is identical. The analysis and thresholds are unchanged.

Use spock-perf's locked Rust 1.97 release builds and B's 14 models at
1 and 4 workers. Use ordinary packing, no cache, one process per JSON
check. In one ubuntu-latest job, for each model and worker count run B/A
then M/A. Warm each side once per comparison, then run five AXXA blocks
(X is the candidate), pairing adjacent runs in execution order for ten
pairs. No trimming, retries or early stopping for significance.

In disposable builds only, enable an identical timer by environment variable.
Sum all lower_files calls per check (including effect resolution and typed
checks, excluding entry parsing and search). Use perf.py's whole-command
wall seconds and wait4 peak RSS in MiB. Reject missing or nonpositive
measurements, failed or timed-out checks, incomplete schedules or inconsistent
answers on perf.py's default keys, including warmups. An invalid experiment
is inconclusive.

## Analysis and decision

For each candidate, model, worker count and metric take the median of
paired X/A ratios and the median of paired X minus A differences. Report
relative changes as 100 × (ratio − 1). Resample ten whole pairs with
replacement within each cell, independently across cells, using the same
draws for all metrics. Use 10,000 replicates, Python Random seed 70,
and percentile 95% intervals (nearest ranks 250 and 9750). These are
pointwise intervals conditional on this machine and corpus.

Apply the [spock-perf gates](../../spock/bench/perf/perf.py) as follows.

- For lowering and wall separately, a cell must exceed both +15% and
  +0.25 s. For RSS it must exceed both +10% and +16 MiB.
- For each time metric also gate the geometric mean of cell median ratios
  at +5%, fixing eligibility to cells with observed median A for that
  metric at least 0.25 s. Recompute the mean in each bootstrap draw.
  No eligible cells means no aggregate gate for that metric.
- Report all-cell geometric means with intervals for context, especially
  subsecond lowering. A small phase can show a measurable slowdown well
  below the gate. Call this out for effect-optin even if no gate fires.

A gate shows regression if every required lower bound exceeds its cutoff.
It clears if any required upper bound is at or below its cutoff. Otherwise
it is inconclusive. Per comparison and overall, any regression wins, then
any inconclusive gate, otherwise **no detectable regression** at these
thresholds. Distinguish later changes from #70 in the verdict.

## Hosted run and evidence

[Run 49057131302, attempt 1](https://github.com/vrai-lang/vrai/actions/runs/49057131302/attempts/1)
used harness `200d1a4364565e834493f2df725eafe8b4cfe201` and the pins above.
The `lower70` job in `engine-perf.yml` ran `just lower70-test` and
`just lower70-perf` on one GitHub-hosted Ubuntu runner with four logical
CPUs (AMD EPYC 7763), Rust 1.97.1 and Python 3.14.4. Git reads disabled
replacement refs. The job capped builds and checks together at 14 GiB
with swap disabled, with a 325-minute step and 345-minute job limit.

Artifact `lower70-49057131302-1` contains 1,232 records in execution
order. All 112 warmups and 1,120 timed checks passed with consistent
answers, positive measurements and one lowering marker each. The schedule
matched all 560 pairs across 56 comparison cells. Replaying the registered
analysis from `pairs.jsonl` reproduced `report.md` byte for byte, including
all per-cell ratios, differences, intervals and decisions. Only this
completed attempt contributed data.

The three extracted files matched the ZIP entries byte for byte.
Executable digests come from `machine.json`, recorded before warmup.

| Evidence | SHA-256 |
| --- | --- |
| `archive.zip` | `075be833ff5cec88ee9e34ecd14a9480811a53fcc39ac5c46076bf6453ea08f6` |
| `machine.json` | `0df23e093c05e0bae3abe443ed00166542e26f90b4d86ed4168ddb7ddacb53e0` |
| `pairs.jsonl` | `8c9f36e7949c8f74ce0c0d2853fff51c303da8a0a9505903334eadb6ed2d3157` |
| `report.md` | `420e27b0c386f93dcc59764486c7f897c8fe1069d5bee65c1a1b10c8da8e9876` |
| A executable | `18a15ff760bfe9fe526cefd8ea5ae8ee6914841a4acdf9058b2e343aa71d0071` |
| M executable | `dbecb9d8e8156a03ba04e9fc8dc9160953c7c07bcbe1297f4122876cb48c2930` |
| B executable | `2c052c559a04eaab82b03ece74acd676419755be6d1646927ed19602eaf12ee2` |

### Incomplete hosted run 49054522389

[Run 49054522389](https://github.com/vrai-lang/vrai/actions/runs/49054522389)
at `5505fe4d` stopped on record 705 of 1,232. A's first one-worker
`multi_paxos` warmup passed the check, but the 2,000-character stderr
suffix began partway through a symmetry warning and contained no timer.
The preceding 704 records each contained one marker. No performance
verdict follows from this run. Exclude the entire attempt from analysis.

For the completed run, the disposable copy of B's perf.py retained full stderr
after stopping the wall clock. This preserves early and later markers
for every arm. The pins, timer, schedule, validation and analysis are
unchanged.
