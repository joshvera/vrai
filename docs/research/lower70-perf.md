# Does #70 slow ordinary lowering?

Pending hosted measurement. Put any regression on line one when reporting.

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

After Astra High review, Claude can select the lower70 input of the existing
engine-perf dispatch on the published codex/lower70-perf branch. This skips
the regular engine jobs. The base and repeats inputs do not apply. The job runs
`just lower70-test` and `just lower70-perf`. It caps builds and checks
together at 14 GiB with swap disabled. The corpus estimate of 90 seconds
per engine pass gives about 66 minutes for 44 passes before build time.
The measurement step stops at 325 minutes and the job at 345 minutes.

Git reads disable replacement refs. Before warmup, machine.json records the
harness revision, toolchain, pinned sources and SHA-256 of each executable.
The artifact includes this file and pairs.jsonl
in execution order (pair −1 is warmup, 0 through 9 are timed, lowering
nanoseconds are in run.err as `lower70_ns=`), and report.md on success.
Expect 1,232 records including 112 warmups. Link the run and record both
comparisons here after checking completeness. A failed or partial run
cannot support an effect-optin decision.

### Incomplete hosted run 49054522389

[Run 49054522389](https://github.com/joshvera/vrai/actions/runs/49054522389)
at `5505fe4d` stopped on record 705 of 1,232. A's first one-worker
`multi_paxos` warmup passed the check, but the 2,000-character stderr
suffix began partway through a symmetry warning and contained no timer.
The preceding 704 records each contained one marker. No performance
verdict follows from this run. Exclude the entire attempt from analysis.

For a fresh run, the disposable copy of B's perf.py retains full stderr
after stopping the wall clock. This preserves early and later markers
for every arm. The pins, timer, schedule, validation and analysis are
unchanged.
