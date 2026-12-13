# Experimental explicit search baseline, step 0

## Registered before measurement

Launch base b6941261834f606c7b8f46737684cdbeb38e430a, branch codex/factored-step0.
Only the hosted ubuntu-24.04 panel decides. Use the release CLI, no result cache,
default JIT and packing, no symmetry, POR or COI. Run each point at one worker
and the default count, interleaving sizes and workers for a warm-up and seven
measured rounds. Use medians of fresh processes, including CLI startup. Cap
each invocation at 300 seconds. Any missing or divergent result invalidates the panel.

The two eligible families are dual_pipeline_traits (independent progress with
a barrier, stages 8/20/50/200/400/800/1200) and two_phase (broadcast with
a global commit guard, 3 through 9 RMs). All ring sizes including bag_big
are ineligible. FIFO, Life and lost_update are controls only.

* Memory matters at peak RSS ≥4× the median RSS for the smallest size (8 stages or 3 RMs) at
  the same worker setting. Stop if neither family qualifies.
* Compare the largest size with the last size at or below 524,288 distinct
  states (the initial table's half-load limit), within family and worker setting.
  Continue to an S experiment if at least one eligible largest point clears
  the memory gate, its slot array exceeds the reported L3 per instance, and
  both wall/distinct and wall/generated successor rise ≥25% at one worker.
  Otherwise stop S. Missing L3 makes a qualifying timing signal inconclusive.
  Default workers are a sensitivity check. S would need to halve the relative
  increase in time per successor on matched sizes and beat A at the large end.
* Shared-host cache attribution is provisional. Branching, duplicate rates,
  allocation, resizing, width and model evaluation can all affect the curve.
  S would test the explanation. No S, diagram or Lean work here. Halving
  intermediate nodes with early quantification is separate from any future
  product gate (4× less RSS at ≤1.5× time on both families).
* These are observations of A. No unchecked run counts as an exactness or
  product win. Future arms must match full reached sets, successor multisets,
  generated counts, verdicts and failure traces, evaluation errors including
  their generated prefix, checks at each result commit and explicit refusals
  of unsupported features (#263). Counts alone cannot certify equivalence.

## Execution

In this directory use `just factored-sanity` and `just factored-step0`.
STEP0_TARGET names one private Cargo target directory. Local mode exercises
small cases only. A hosted artifact supplies the full results and decision.

## Original local observations, 2026-12-12

The registered section above had SHA-256
`cf23db62fc54d94ce5569d897c4c53ed5f45980d3d5733c9758ab08fa12acde2`
before the first run. The floor wording was clarified before running.
Mac arm64, macOS 27.2, one process and one worker, one warm-up plus two
measured rounds. The local samples only exercise the harness.

The recipes use Python 3.14.7 with PYTHONOPTIMIZE=2, just 1.50.0,
cargo +1.97 (1.97.1), rustc 1.97.1 and Spock 0.15.0. Fresh `just build`
exited 0 in 24m 55s. Cargo warned about future incompatibility of block
0.1.6. The pinned launch engine is unchanged. Local logs and tool hashes
are in `/private/tmp/factored-step0.ebU7UUrz/` (build.log, tools.sha256,
red.log, red-*.log, green-*.log, final-*.log, target/evidence).

Spock executable SHA-256 by invocation (each relink can change the digest)

| Run | SHA-256 |
|---|---|
| Fresh build, version only | 826fc8afec9c5c00951b16c15357d0f04248904bfca831f47386f3e24eb390b8 |
| Initial sanity | d37efa2d2f433e5c16a24c47102f547306be1dbe3db3d27288a73bbe19ff854e |
| Local panel, mutants and clean controls | 2cc9d7e54061cd2c79f49115a585baae7fc2a77b82b49b98f8131e8fc503891d |
| Final build and reuse | 5168b18a50b794d13a1708bfb49a9256f66c6052fb621f5d69aa4f98e7062ffe |

Both `just factored-sanity` and `just --no-deps factored-step0` exited 0 on the final build. The latter reused the former’s binary. The full local `just factored-step0` with its build also exited 0.

Initial sanity exited 1 because the suite mapped a violation to exit 1.
The harness now uses `--ignore-expect` to retain the raw outcome codes.
The mixed receive check also initially exited 1 expecting depth 1.
The first receive produces a distinct successor before the second errors,
so the engine reports depth 2 and a one-state trace (search.rs, found_before).

In the separate base checkout, the new recipe paths with seeded faults
(`just --no-deps factored-sanity`, `just --no-deps factored-step0`)
each exited 1. All 15 failures reached a semantic or coverage check.
The same commands on clean sources exited 0. Selected red output follows.

```text
cycle 1 ValueError: [1, 16, 2, 32]
pairs 1 ValueError: {32, 1, 2, 4, 8, 16}
prefix 1 ValueError: ('generated', 3)
empty 1 ValueError: missing or duplicate panel points
```

Other seeds selected lossy, neutralized drop or keep, set H=2 (21 states),
reversed process order, removed a duplicate yield, reversed which node had
received (1 generated), enabled the blocked gap or once continuation, or
increased the dual or phase input by one (1,200 or 1,568 distinct).
There were no engine edits. These are harness sensitivity tests.

### Clean sanity output

```text
bag and inline exit 0 distinct 6 generated 7, inline probe exit 12 [1, 16, 2, 32, 4, 8]
drop exit 11 deadlock [1, 0]
keep exit 12 State::at_most_h [1, 17, 3]
pairwise distinct 7 added {0}
H=3 exit 0 distinct 41 forced exactly 3 20
lost_update exit 12 {'kind': 'invariant', 'name': 'State::no_lost_update'} depth 5
undefined exit 150 prefix generated 2
duplicate loops exit 0 distinct 1 generated 3
gap exit 150 computing the successors of a state: State::deliver_gap did Net.recv and then took no step: an action that has done an operation must finish (F0014's commit rule) generated 6
once exit 150 computing the successors of a state: State::deliver_once did Net.recv and then took no step: an action that has done an operation must finish (F0014's commit rule) generated 75
mixed exit 150 computing the successors of a state: State::deliver_once did Net.recv and then took no step: an action that has done an operation must finish (F0014's commit rule) generated 2
```

The ring masks use bits 0..2 for holders and 3..5 for destinations in flight.
The inline probe catches the last flight before the cycle closes. Pairwise
reconstruction uses that trace. The H=3 control filters a small independent
cycle traversal and checks its unrestricted state and generation counts
against A. The mixed receive starts with both destinations buffered. Its synthetic send counter is 2 instead of 3 after a full post/deliver/repost history. The receive never reads that counter.

### Clean small panel

Arm A, SHA-256 5168b18a50b794d13a1708bfb49a9256f66c6052fb621f5d69aa4f98e7062ffe, L3 bytes None, exit 0 for all panel samples

|family|size|workers|distinct|succ|succ/state|wall s|ns/state|ns/succ|RSS MiB|floor ×|packed B|slots|grows|slot MiB|
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|dual|8|1|972|2106|2.167|0.011747|12085.35|5577.85|21.22|1.00|8|1048576|0|8|
|dual|20|1|5292|11466|2.167|0.011889|2246.60|1036.89|22.70|1.07|8|1048576|0|8|
|phase|3|1|288|1145|3.976|0.014287|49609.01|12478.07|19.68|1.00|16|1048576|0|8|
|phase|4|1|1568|8257|5.266|0.014364|9160.56|1739.58|24.44|1.24|16|1048576|0|8|


local smoke only, hosted decision pending. Cache attribution is provisional. No exactness win.

The timer is bench/perf/perf.py's wait4 runner. Succ excludes init emissions.
Raw JSON retains generated counts and cumulative distinct_by_depth (difference
adjacent entries for frontier sizes). Width, capacity and grows are derived,
not sampled. With no size hint, store.rs and search.rs start at 2^20 slots
and double above half occupancy. Each slot is eight bytes. This excludes
state arenas, marks, heap and temporary copies during growth. Codec::of in
pack.rs rounds to 64 bits including the escape bit. Dual has two stage ranges,
two flags and a round. Phase uses three bits per RM including absence,
a tagged TM variant and two set IDs. The native ID uses 36 offset/chunk bits
plus writer bits. Default worker width uses Linux CPU affinity as an estimate
of Rust available_parallelism, which can differ under quotas.

## PR #283, round 1

The review base is `3f4241da3370b77b866421cffd7e00d332cbe6cc`. A push to
`codex/factored-step0` triggers the single GitHub-hosted `ubuntu-24.04`
job. The workflow also declares `workflow_dispatch`. A failed step may
still upload diagnostics. Only a successful upload after a successful
panel permits publication of the decision in the job summary.

The workflow runs these recipes in this directory with one private
STEP0_TARGET. The CLI always receives `--no-config` and `--no-gpu`.
The Python checks run with PYTHONOPTIMIZE=2.

| Recipe | Evidence |
|---|---|
| `just factored-sanity` | Locked release build, ring, negative controls and exact error prefixes |
| `just --no-deps factored-seeds` | Same binary, 15 original seeds plus wrong prefix and substituted size, hostile config, 14 synthetic decision cases |
| `just factored-provenance` | Revision, versions, executable SHA-256 hashes, kernel, CPU, RAM, cache and load |
| `just --no-deps factored-step0` | Same binary, raw samples and summary |
| `just factored-load` | Load after measurement |

Each hosted size below has exactly two worker settings (1 and default).
Each setting has sample 0 for warm-up and samples 1 through 7 for timing.
The identity check precedes search. It rejects substitutions, missing points,
duplicate artifact labels and unregistered model names. Only dual 8/20 and
phase 3/4 at one worker belong to the local panel.

| Family | CLI model | Registered sizes | Floor / reference / largest for S |
|---|---|---|---|
| dual | dual_8 | 8, 20, 50, 200, 400, 800, 1200 | 8 / 200 / 1200 |
| phase | three_rms | 3, 4, 5, 6, 7, 8, 9 | 3 / 7 / 9 |
| bag | bag_big | 3, 4, 5, 6, 7, 8, 9, 10 | excluded |
| fifo | fifo_big | 7 | excluded |
| life | four_by_four | 4 | excluded |

### Local red and green evidence

The separate base checkout and logs are in
`/private/tmp/factored-step0.ebU7UUrz/round1/`. This round reused the
prior locked release build with `--no-deps` for local runs. The Spock
tree is unchanged from the launch base. Binary SHA-256
`5168b18a50b794d13a1708bfb49a9256f66c6052fb621f5d69aa4f98e7062ffe`.
The round 1 harness SHA-256 is
`e39630c168d3d6940ddd5c12125c1cf64053ad282334b18cf80aa47e2104d7a1`.
All five local recipes exited 0. The panel made 12 successful searches.
The Mac sandbox denied sysctl for CPU model and RAM. Linux collection
still requires lscpu and free.

| Check | Review base | Corrected path |
|---|---|---|
| Size substitution | 21 replaced 20 and passed, exit 0 | Exit 1, unregistered point |
| Ordering | 20 became the RSS floor, size 8 read 0.93× | Reordering preserves floor, reference and largest |
| Hosted decision fixtures | Swapping 800/1200 stopped S, replacement and duplicate passed coverage | Swap continues S, replacement and duplicate rejected |
| Exact 25% rise at 4× RSS | Rounded normalized times stopped S | Exact comparison continues S |
| First delivery instead of repeat | Passed with 6 distinct, 6 generated, depth 3 | Exit 1, expected 42 / 75 / 5 plus post, deliver, repost |
| Ambient max_distinct = 1 | Sanity exit 1, checker exit 20 after 2 distinct | Sanity exit 0 |
| Provenance, load and seed recipes | All three absent, just exit 1 | All present and executed, exit 0 |
| Workflow order (static check) | Summary before upload, exit 1 | Summary after upload with success guard, exit 0 |

The synthetic checks supply controlled samples and L3 values to the hosted
measurement loop. They exercise 384 labels per complete fixture and include
missing L3, boundary values and default-worker isolation. They provide no
performance evidence. The real seed runner also rejected an invalid gap
mutant (checker exit 150 instead of the intended successful exit 0).
See red-base.log, hosted-base2.log, workflow.log, invalid-green.log,
factored-*.log and green/ for the commands' output and raw records.

## Hosted evidence pending

Claude owns the push. The next report requires the corrected head SHA,
successful job and matching uploaded artifact, machine metadata, binary
SHA-256, passing controls and all 48 points with eight samples each.
The local 1.24× maximum RSS ratio cannot decide S. The prior run
49045338094 was inaccessible from this sandbox and predates the fixes.
No hosted decision, cross-arm differential or proof is claimed.
