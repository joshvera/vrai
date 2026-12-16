# Experimental arm S registration

Before the 0.17 integration, test whether a one-worker sort-and-merge
visited set improves the explicit search curve on dual_pipeline_traits.
Freeze A and all inputs at Spock 0.15 base
`1f7432d3f2a4a7da63cdbdcec100c190053f0fa6`. [Step 0](../factored-step0/RESULTS.md)
observed a 38.66% rise in wall cost per successor. The
[image experiment](../factored-spike/RESULTS.md) stopped separately.
Neither supplies samples for this comparison.

Registration only. Independent Astra High review precedes implementation.
The following are contracts for future just recipes in this directory.
Review the implementation before hosted timing and the evidence before
accepting a result. No image revival, BDD, Lean extension or default change.

## Freeze the comparison

**`just arm-s-prepare`** builds A from the clean base and S from one
predeclared clean descendant with only the experimental storage change
and its supporting machinery. Disable Git replacements. Use separate empty
target directories, the same locked spock-cli release build, default features,
Cargo and rustc 1.97.1, target, flags and environment. No incremental builds
or restored binaries. Freeze both executable SHA-256s before exactness.
Reuse those binaries through timing. Check the candidate with its flag off
against A for correctness too. It cannot replace A in the panel.

Use [the step 0 generator](../factored-step0/baseline.py) on
`spock/bench/traits/dual_pipeline_traits.spock` from the base. Replace the
single `STAGES = 8;` binding with the indicated decimal size, preserving
all other bytes. Select `dual_8`, StagedPipeline, State::rounds_bounded,
deadlock off. Both arms read the same files.

| Stages | Input SHA-256 | Distinct | Generated including init | Successors |
| ---: | --- | ---: | ---: | ---: |
| 200 | `564d3ad39a8e348296efe021572edef2cf4bef35fd7e7789fabbd1448f78a55c` | 484812 | 1050427 | 1050426 |
| 1200 | `2edccabdd7087eec8a29989c203129ae5929269b53e7e6fcb28d7e2741365779` | 17308812 | 37502427 | 37502426 |

The CLI operation is `check`. Freeze options `--model dual_8`, `--workers 1`,
`--no-config`, `--no-cache`, `--no-gpu`, `--ignore-expect`, `--json` and the
input path. Only S adds the proposed `--experimental-sort-merge` flag.
Clear inherited SPOCK_* settings. Require CPU BFS, default JIT and packing
(8-byte dual states), no symmetry, POR, COI, hints, truncation or search
limits. Verify effective settings and actual backend on every run. Silent
fallback disqualifies the run. Controls change only fixture and model
except for explicit refusal probes.

## Exactness before timing

**`just arm-s-exact`** runs both sizes and all listed positive and failure controls twice
in fresh processes per configuration. Require identical semantic results
across repeats, A, flag-off and S. Use untimed observation of the real
search paths. Compare decoded initial emissions, every frontier and full
reached set, and each expanded source's successor multiset including
duplicates and already seen targets. Compare actual values, streaming or
externally sorting complete records if needed. Counts and hashes alone
cannot establish equality.

Preserve A's generation and first-discovery order for choosing parents,
checking properties and reporting the first failure. Compare exit status,
verdict, checked and unchecked properties, distinct and generated totals,
depth, cumulative distinct_by_depth, qualified failing property, complete
ordered witness with actions and states, and diagnostic including location.
On errors compare the exact ordered prefix through the failure, including
partial frontier, generated count and trace. No later emission may leak in.
Check [F0014](../../docs/F0014-effects-and-certificates.md) at each operation
result before deduplication. A duplicate yield counts as a yield. One
successful result cannot cover another result with no continuation.

Use the following pinned step 0 sanity fixtures and expected reports, including these
breaking cases. Require the expected outcome in addition to agreement.

| Control | Required observation |
| --- | --- |
| Duplicate self loops | Exit 0, one distinct, three generated including init |
| Undefined invariant then later yield | Exit 150, generated prefix 2 |
| lost_update two_procs | Exit 12, State::no_lost_update, depth 5, golden trace |
| Ring drop and keep | Deadlock exit 11 and invariant exit 12 respectively, pinned ordered traces |
| gap, once, mixed receive | Exit 150, generated 6, 75, 2 respectively, pinned commit diagnostics and traces including mixed's successful first delivery |

Add competing equal-depth violations in both emission orders. Require each
order's A winner and replay its witness. Require explicit refusal before a
verdict for unsupported S requests, probing multiple workers, reductions,
GPU and unsupported state representations. Seed lost duplicate, swapped
winner, post-error emission and omitted per-result check separately.
Each must fail its intended comparison with clean controls passing.
Archive the first difference. A demonstrated semantic failure kills S.
Missing comparisons or ineffective controls block timing as inconclusive.

## Hosted panel and audit

**`just arm-s-panel`** requires successful exactness bound to these builds
and inputs. Use one dedicated dispatch, one GitHub-hosted ubuntu-24.04
x86_64 job and the same runner throughout. Run serially without observation
instrumentation or concurrent benchmarks. Each cell gets one fresh CLI
process per round. Even rounds run A200, S200, S1200, A1200. Odd rounds
reverse that sequence. Round 0 warms all four cells and is validated then
excluded. Rounds 1 through 7 give 14 adjacent matched pairs, 28 measured
processes, 32 total. No retries, trimming, early wins or pooled runs.

Use the step 0 wait4 timer with a 300 s cap per invocation, monotonic
launch-to-exit wall time including startup, parsing, JIT and teardown,
and Linux per-child peak RSS in KiB. Exclude build and fixture preparation.
Require integer exit 0, no timeout or signal, ok verdict, empty trace,
no unchecked properties and the exact table counts and depth profiles
from exactness for every invocation. Subtract the single initial emission
from generated. Count every successor before deduplication.

Save revision and tree IDs, registration, workflow, recipe, harness,
lockfile, build logs, tools and versions, binaries, resolved inputs and
SHA-256s. Capture runner image, kernel, CPU, affinity, caches, RAM and
load before and after. Bind each record to run and attempt, sequence,
round, size, arm, executable and input hashes, argv, working directory,
effective settings, raw stdout and stderr, completion status, wall and
RSS. Recheck identities at end. Preserve exactness and control evidence,
raw pairs and all failures. Upload a complete file manifest and record
its SHA-256 and artifact digest independently in the hosted run log.

**`just arm-s-replay`** takes the archive and trusted hosted identities.
Verify the external digests, regenerate inputs from base, check every
binding and ordered sample exactly once and recompute from raw reports.
Require finite positive timings and RSS. Publish all samples, per-cell
medians, ranges, paired ratios and decision. Require repeat replay to
agree byte for byte. Test missing warm-up, duplicate or reordered sample,
substituted binary or size, boolean exit code, timeout, changed prefix,
wrong denominator and resealed edits. Require rejection of each. Exercise
threshold equality, either S condition alone, A below threshold and a
large-end tie with synthetic data before timing.

## Decision

Use unrounded values and exact cross-products. For arm X and size n,
let c_X(n) be the median of the seven per-run ratios wall / successors
and d_X(n) the median of wall / distinct states. Report median
peak RSS separately. Neither RSS nor paired-ratio medians decide.

1. Missing, invalid or conflicting evidence, including failed upload or
   replay, is inconclusive. Preserve diagnostics and stop.
2. Require matched A to reproduce step 0's timing trigger. Both
   c_A(1200)/c_A(200) and d_A(1200)/d_A(200) must be at least 1.25.
   Otherwise the panel is inconclusive even if S looks faster.
3. S passes only if **c_S(1200)/c_S(200) − 1 ≤ 19.33%** and
   **c_S(1200) < c_A(1200)**. A tie loses. Never rescale the fixed
   ceiling to the new A rise. Archive a failed experiment and stop.

Only a complete pass advances to review. This tests observed Rust behavior
on these inputs. It cannot establish cache causality or general equivalence.
