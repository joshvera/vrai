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

## Hosted result, 2026-12-13 UTC

**Continue to the sort-and-merge experiment (S).** The one-worker dual
pipeline cleared every registered threshold. The baseline does not establish that
cache misses caused the slowdown, that S will help, or that any alternative
engine is exact.

[GitHub Actions run 49047515451](https://github.com/vrai-lang/vrai/actions/runs/49047515451)
succeeded on `79a044ad5587372aece2cd863c34480da06d7087` after the branch push.
The single `ubuntu-24.04` job used an Azure VM with an AMD EPYC 7763,
4 logical CPUs (2 cores, 2 threads each), 16,760,320,000 bytes of RAM,
1 MiB L2 across two instances and one 32 MiB L3. Linux 7.0.0-1020-azure,
x86_64, cargo and rustc 1.97.1, Python 3.12.3 and just 1.59.0.
One-minute load averages were 2.29 before and 2.48 after the panel.

### Why the gate opened

* **Dual, 200 to 1,200 stages.** One-worker wall cost rose from 383.77
  to 532.16 ns per state and 177.13 to 245.61 ns per successor. Both
  ratios were 1.3866×. Branching stayed at 2.167 successors per state,
  packed width at 8 bytes. At 1,200 stages median peak RSS was 1,180.84
  MiB, 10.54× the 8-stage floor. The derived slot array reached 512 MiB
  after six doublings. It exceeded L3 and the RSS ratio exceeded 4×.
* **Phase, 7 to 9 RMs.** The 256 MiB slot array and 6.97× RSS ratio
  cleared the memory thresholds. Wall cost rose 1.3348× per state but
  only 1.0342× per successor (191.18 to 197.72 ns). Branching increased
  from 9.259 to 11.949. Phase did not meet the 1.25× successor threshold.
* **Default workers.** Dual cost fell from 188.88 to 141.98 ns per
  successor. Phase fell from 100.64 to 99.27 ns. The slowdown did not
  reproduce at the default worker setting. Resizing, allocation and
  shared-host variability remain plausible contributors. Test S against
  the matched one-worker A curve before drawing a causal conclusion.

### Hosted panel

All 384 invocations exited 0 across the 48 registered points. Each row
uses seven measured samples after one excluded warm-up. Succ excludes
initial emissions. Width, slots, growth count and slot MiB are derived
from the pinned engine layout and counts. RSS is the median of process
peaks. The repeated 112.05 MiB readings at small sizes are the observed
process floor, not a measurement of the table alone. Only dual and phase
are eligible. The other families provide controls.

|family|size|workers|distinct|succ|succ/state|wall s|ns/state|ns/succ|RSS MiB|floor ×|packed B|slots|grows|slot MiB|
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|bag|3|1|41|96|2.341|0.010666|260137.24|111100.28|112.05|1.00|8|1048576|0|8|
|bag|3|default|41|96|2.341|0.010698|260923.95|111436.27|112.05|1.00|8|1048576|0|8|
|bag|4|1|162|512|3.160|0.010674|65888.70|20847.60|112.05|1.00|8|1048576|0|8|
|bag|4|default|162|512|3.160|0.010724|66200.19|20946.15|112.05|1.00|8|1048576|0|8|
|bag|5|1|637|2560|4.019|0.012775|20055.48|4990.37|112.05|1.00|8|1048576|0|8|
|bag|5|default|637|2560|4.019|0.014876|23353.03|5810.89|112.05|1.00|8|1048576|0|8|
|bag|6|1|2509|12288|4.898|0.021056|8392.13|1713.53|112.05|1.00|8|1048576|0|8|
|bag|6|default|2509|12288|4.898|0.021318|8496.47|1734.83|112.05|1.00|8|1048576|0|8|
|bag|7|1|9907|57344|5.788|0.039660|4003.24|691.62|112.05|1.00|8|1048576|0|8|
|bag|7|default|9907|57344|5.788|0.031794|3209.26|554.45|112.05|1.00|8|1048576|0|8|
|bag|8|1|39202|262144|6.687|0.099503|2538.22|379.58|112.05|1.00|8|1048576|0|8|
|bag|8|default|39202|262144|6.687|0.061780|1575.95|235.67|112.05|1.00|8|1048576|0|8|
|bag|9|1|155381|1179648|7.592|0.365872|2354.68|310.15|112.05|1.00|8|1048576|0|8|
|bag|9|default|155381|1179648|7.592|0.189855|1221.87|160.94|112.05|1.00|8|1048576|0|8|
|bag|10|1|616665|5242880|8.502|1.616122|2620.74|308.25|112.05|1.00|8|2097152|1|16|
|bag|10|default|616665|5242880|8.502|0.770225|1249.02|146.91|112.05|1.00|8|2097152|1|16|
|dual|8|1|972|2106|2.167|0.012761|13128.49|6059.30|112.05|1.00|8|1048576|0|8|
|dual|8|default|972|2106|2.167|0.012810|13179.13|6082.68|112.05|1.00|8|1048576|0|8|
|dual|20|1|5292|11466|2.167|0.018946|3580.04|1652.33|112.05|1.00|8|1048576|0|8|
|dual|20|default|5292|11466|2.167|0.019010|3592.24|1657.96|112.05|1.00|8|1048576|0|8|
|dual|50|1|31212|67626|2.167|0.029275|937.95|432.90|112.05|1.00|8|1048576|0|8|
|dual|50|default|31212|67626|2.167|0.029427|942.81|435.14|112.05|1.00|8|1048576|0|8|
|dual|200|1|484812|1050426|2.167|0.186059|383.77|177.13|112.05|1.00|8|1048576|0|8|
|dual|200|default|484812|1050426|2.167|0.198404|409.24|188.88|112.05|1.00|8|1048576|0|8|
|dual|400|1|1929612|4180826|2.167|0.805507|417.44|192.67|112.05|1.00|8|4194304|2|32|
|dual|400|default|1929612|4180826|2.167|0.650716|337.23|155.64|112.05|1.00|8|4194304|2|32|
|dual|800|1|7699212|16681626|2.167|3.510291|455.93|210.43|318.94|2.85|8|16777216|4|128|
|dual|800|default|7699212|16681626|2.167|2.279346|296.05|136.64|320.61|2.86|8|16777216|4|128|
|dual|1200|1|17308812|37502426|2.167|9.211015|532.16|245.61|1180.84|10.54|8|67108864|6|512|
|dual|1200|default|17308812|37502426|2.167|5.324624|307.63|141.98|1173.18|10.47|8|67108864|6|512|
|fifo|7|1|2446655|4587296|1.875|2.374613|970.55|517.65|227.76|1.00|8|8388608|3|64|
|fifo|7|default|2446655|4587296|1.875|1.127491|460.83|245.79|228.29|1.00|8|8388608|3|64|
|life|4|1|65536|65536|1.000|0.595460|9086.00|9086.00|112.05|1.00|8|1048576|0|8|
|life|4|default|65536|65536|1.000|0.301184|4595.70|4595.70|112.05|1.00|8|1048576|0|8|
|phase|3|1|288|1145|3.976|0.012782|44383.49|11163.71|112.05|1.00|16|1048576|0|8|
|phase|3|default|288|1145|3.976|0.012811|44481.35|11188.32|112.05|1.00|16|1048576|0|8|
|phase|4|1|1568|8257|5.266|0.018991|12111.43|2299.95|112.05|1.00|16|1048576|0|8|
|phase|4|default|1568|8257|5.266|0.017352|11066.40|2101.50|112.05|1.00|24|1048576|0|8|
|phase|5|1|8832|58145|6.583|0.031397|3554.97|539.99|112.05|1.00|16|1048576|0|8|
|phase|5|default|8832|58145|6.583|0.027290|3089.93|469.35|112.05|1.00|24|1048576|0|8|
|phase|6|1|50816|402305|7.917|0.095415|1877.65|237.17|112.05|1.00|24|1048576|0|8|
|phase|6|default|50816|402305|7.917|0.059969|1180.11|149.06|112.05|1.00|24|1048576|0|8|
|phase|7|1|296448|2744705|9.259|0.524724|1770.04|191.18|112.05|1.00|24|1048576|0|8|
|phase|7|default|296448|2744705|9.259|0.276224|931.78|100.64|112.05|1.00|24|1048576|0|8|
|phase|8|1|1745408|18507777|10.604|3.518084|2015.62|190.09|123.60|1.10|24|4194304|2|32|
|phase|8|default|1745408|18507777|10.604|1.771485|1014.94|95.72|125.80|1.12|24|4194304|2|32|
|phase|9|1|10340352|123558401|11.949|24.429926|2362.58|197.72|780.76|6.97|24|33554432|5|256|
|phase|9|default|10340352|123558401|11.949|12.265366|1186.17|99.27|781.18|6.97|24|33554432|5|256|

### Reproduction and provenance

Run `just factored-replay <artifact-directory>` from this directory with
STEP0_TARGET set as for the other recipes. Pass the extracted
[artifact 16648566882](https://github.com/vrai-lang/vrai/actions/runs/49047515451/artifacts/16648566882)
directory with its original name. Use the current replay scripts with
the Spock inputs from `79a044ad` in a disposable checkout. In particular,
the later switch from `trait Net` to `effect Net` changes the input hashes
of `token_ring.spock` and `commit.spock`. The recipe reads the recorded commands,
inputs, results, wall times and RSS, regenerates the fixtures in a temporary
directory, and uses the measured harness to recompute the table and decision.
It does not launch Spock. The result matched `panel/summary.md` byte for byte.

Run `just factored-replay-controls <artifact-directory>` with the same inputs.
It first requires a clean replay, then checks 22 corruption cases
on disposable copies. On `b48c02b11fa276b18e5e334364318d9280a686a6`,
`just factored-replay` exited 0 for each of three changes to the
`dual-8-1-0` warm-up (`code: false`, `code: 0.0` or `timeout: true`).
With the strict completion check each exited 1. The controls recipe exited
0 under `PYTHONOPTIMIZE=2`, including the seven checks for missing samples,
worker, timing, prefix, exit status, input digest and seed evidence.
Replay reconstructs the original checks only to verify the hosted source
and seed hashes. Every sample must have the expected integer exit code,
no timeout and a positive wall time at or below 300 seconds. Replay
compares trace values by JSON type and checks the exact set of seed
logs and exit records. It parses each rejection and checks its payload
against the same seed-specific expectations as the live recipe.

Replay accepts only the revision and extracted manifest SHA-256 pinned
in `replay.py` for run 49047515451. Renaming an archive and updating its
metadata cannot select a different baseline or skip the manifest check.
A new baseline needs an independently verified revision and digest. On `17e8d283`,
changing L3 from 32 to 512 MiB and updating the summary to match produced
`stop S` with exit 0. The coordinated edit now fails with exit 1 at the
manifest check. The original 450 files still yield `continue to S experiment` (exit 0).

The replay checked all 13 sanity records. Bag and inline each reached 6
states with 7 generations. Drop exited 11, keep and the inline probe
exited 12, pairwise reconstruction added the empty seventh state, and the
H=3 filter kept 20 of 41. Lost update exited 12. The evaluation prefix
and gap, once and mixed controls exited 150 with the expected traces.
The hosted seed recipe rejected 17 faults, passed the ambient config
control and passed 14 synthetic decision checks. The replay matched each
seed's recorded executable and modified harness digests to its inputs.

All digests below use SHA-256. GitHub reported the ZIP digest on upload.
The download contained extracted files only. The local manifest digest
covers all 450 files in Python `pathlib.Path` order, comparing relative
paths component by component. Each entry has one lowercase file
digest, two spaces, relative path and LF per entry. The runner recorded
the executable hashes. The download contained no checker binary.

| Evidence | SHA-256 |
|---|---|
| Uploaded ZIP (GitHub log) | `c7e0119765a213bb53e916db87dc972c5a645b74459b4dda36c96d08cb33d9bb` |
| Extracted file manifest | `4daeb426a8f50477fe8b13bb523a8d1fbe08c7912b5c7059ee8bbf62ac5033d9` |
| run.log | `4c72effd9669f3e28aace46a242d0385832acc74cbe00680a0569c43e652882f` |
| machine.txt | `e87c8781e3732b7510aea444fe4e5a5d981073afa45f471fd646cc52d5c8ae9a` |
| panel/metadata.json | `8b3ce99677be78385931e0dd9ba107fbb1b5e24c2af1b09923a9339575a86b58` |
| panel/summary.md | `ab5e1f295b7df71519bd5cd7c8950fa98495ec0756de0f277ae0cb696b651dcf` |
| sanity.log | `dc446526a445886145aac4c01a1897bf10cf434e4aaf0a7a3bee6b41b7b6ed23` |
| seeds.log | `09f24a6e5cd5c668c6e1b161c21f4360de305a856372657ca087f344e99079cd` |
| Spock release binary | `de2618b069b6135768989aa83f217efe57d4a329ebadb9f6036442a5bc30319e` |
| Python executable | `e50d468e8b0adfb05733f5b87b3cff34829c4a8c1aea50c865aa8bdfe4bb150f` |
| baseline.py | `e39630c168d3d6940ddd5c12125c1cf64053ad282334b18cf80aa47e2104d7a1` |
| perf.py | `fff6baea3a3a9bbcd6c0f141e1ac29a84e4d086b5cc870cb429faa66e6455123` |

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


These local samples exercised the harness only. The hosted run above decides S.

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
