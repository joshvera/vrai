# L0 measurement of plain Spock

The tables in this directory measure the pre-NV0 prover by default.
The [post-NV0 comparison](post_nv0/diff.md) covers the second build,
its cold runs and every changed proof kind. Use `--pins post_nv0` with
`regenerate.py` to write to `post_nv0/` by default.
No command here runs a learner or invokes `--infer`.
The definitions come from [plan §3.3](../../docs/research/unbounded-liveness/plan.md#33-l0-and-what-is-cut-first-from-l1),
[l1-build §8](../../docs/research/unbounded-liveness/l1-build.md#8-lists-tests-and-exit)
and [liveness-and-lean §9](../../docs/research/unbounded-liveness/liveness-and-lean.md#9-milestones-after-l1).

Measured on `spock 0.15.0 (a479346c)`, the merge of `5a7939af` into `97b72b88`,
with `Z3 version 5.4.2 - 64 bit`, Darwin 27.2.0 arm64, Python 3.14.7,
rustc 1.97.1 (8bab26f4f) and Cargo 1.97.1 (c980f4866).
[The pins](pins.py) supply the full commit, version checks, flags, job counts and limits.

## Reproduce

From the repository root, use a full checkout containing the pinned commit,
Python 3, Git, Z3 on PATH and the Rust 1.97 toolchain with the locked dependencies
available locally. Build in a clean local clone so that the binary identifies the
measured commit even after the scripts and results have been committed.

```sh
set -eu
tmp=$(mktemp -d)
git clone --no-hardlinks --no-checkout . "$tmp/src"
git -C "$tmp/src" checkout --detach "$(python3 research/unbounded-liveness/pins.py)"
(cd "$tmp/src/spock" && cargo +1.97 build --release --locked --offline -p spock-cli)
python3 -B research/unbounded-liveness/regenerate.py "$tmp/src/spock"
python3 -B -m unittest discover -s research/unbounded-liveness
```

The runner checks both versions and the Spock sources, starts `table` and `lift`
together (four jobs each), then runs `lists.py` serially. Each pass has fresh scratch
space. Only the 13 result files are copied into `research/unbounded-liveness/`. To compare two clean
passes with the same build, give each a new output directory.

```sh
python3 -B research/unbounded-liveness/regenerate.py "$tmp/src/spock" "$tmp/first"
python3 -B research/unbounded-liveness/regenerate.py "$tmp/src/spock" "$tmp/second"
diff -ru "$tmp/first" "$tmp/second"
```

The following are the component commands. Here `S` is the release executable,
`specs` is the pinned `spock/specs` directory and `out` is an empty directory.
`lists.py` joins the frozen learner fields to both tables and produces the other 11 files.

```sh
python3 -B research/unbounded-liveness/corpus.py table "$S" "$specs" "$out/corpus.tsv"
python3 -B research/unbounded-liveness/corpus.py lift "$S" "$specs" "$tmp/lift" "$out/U.tsv"
python3 -B research/unbounded-liveness/lists.py "$S" "$out" --baseline research/unbounded-liveness/sf_baseline
```

Every Spock measurement uses `FILE --model MODEL --root ROOT --no-cache --workers 1`.
ROOT is the specs directory or `research/unbounded-liveness/models` for hand-written probes. Wall
limits are per subprocess, in seconds.

| Command | Additional flags | Wall limit |
|---|---|---:|
| `prove` | `--json --timeout 5` per obligation, plus `--ignore-expect` for lifts and probes | 180 |
| `check` for IR | `--ir-json OUT` | 120 |
| explicit `check` | `--json --ignore-expect` | 120 for corpus, 20 per rebound value |
| symbolic `check` | `--json --ignore-expect --symbolic --depth 1 --timeout 5` | 120 |
| `prove` for NV0 scripts | `--no-vacuity --dump-smt --ignore-expect --timeout 10` with a stand-in solver | 300 |
| NV0 query | `z3 -in -smt2 -T:20` with the real solver | 30 |

During development, the same commands also ran on a two-file table subset
(`--only '^ab_correctness|^sums_even'`) and a lift subset
(`--only '^history_|^sums_even|^coffee_can'` before overflow fallback).
One preliminary full sweep and the hand-written proof checks used these same
limits before solver exits and undecided NV0 queries received separate labels.
The two cold passes used the final scripts.

## Reading the results

`source=current` identifies the measured proof, shape and check fields. A separate
`learner_source` covers `inferred.outcome`, `reason.kind`, `tier`, `instances`,
`instance_values`, `instance_states`, `instance_check_s`, `distinct_spike`, `facts`,
`terms`, `queries` and `learner_reason`. These come exclusively from the 133
[historical PR 63 records](sf_baseline/res/) keyed by filename and model.
`unavailable` means the key is absent. A dash means no applicable value or no
recorded observation, with `learner_note` or the corresponding outcome giving
the reason. Zero is a measured count. The spike recorded instance counts and
sometimes an overall distinct-state count. It omitted per-instance assignments,
state counts and times. The raw reason is preserved even when no §2.2 kind fits.
The reason mapping groups budget and timeout messages, weak fixpoints and missing
instances. The frozen records do not contain a complete run manifest.

`required`, `expected`, `expected_reason` and fixture notes describe the plan.
For example, DI's `hint_init` returned `violated` historically and has a planned
answer of `init_failed`. PC has two planned answers and no learner records.
`unchecked`, `closes` and `closes_kinds` come directly from the current plain proof.
No proof report means these fields are unavailable. On a completed proof a dash
in a collection denotes an empty collection.

* `corpus.tsv` covers every named model. The normalized hashes include the
  source and model chain. `checked_hash` drops non-proof settings. The IR supplies
  state fields, constraints, symmetry, view, invariant and step-property counts
  and temporal shape. `prove_exit` is graded. `failing`, `failing_kinds` and
  `cti` describe obligations before inference. A candidate is a failed proof
  unless all failures triage as reachable. Missing triage counts as `none`.
  Every failed proof gets an explicit check.
* `R.tsv` and `E.tsv` retain the historical §8 fixture keys, with current
  results alongside. R includes explicit violation kind, name and trace length.
  For current eligibility, invariant and step-property violations go to R,
  `ok` and temporal-only violations to E. Inconclusive checks stay unresolved.
* `U.tsv` removes one integer binding from its declaring model, preserving other
  settings. The lower bound is 1 for a positive binding and 0 otherwise.
  Try 2^62, 2^62 − 1, 2^61, floor(sqrt(2^63)), then 2^20. Step down on constant
  overflow, ill-defined initialization or a first-step symbolic evaluation error.
  The cap on a refused or timed-out row is the attempted bound. Compare the
  original and next integer's IR. Dependent map keys, set elements and quantifier
  domains (including computed sets) count as process-count. Choices alone do not.
  The `why` column records the evidence.
* `UR.tsv` has an initialization failure or a symbolic or explicit safety witness.
  The explicit probes use the distinct values in [low, low + 1, 2, 3].
  `U_controls.tsv` holds proved variants. `UA.tsv` and `UB.tsv` hold the
  remaining data-parametric and process-count targets, including proof timeouts
  without a witness. Rows without a usable target remain in U with diagnostics.
* `H.tsv`, `DI.tsv` and `PC.tsv` cover the families, declared inductives and
  process-count probes in [models](models/). PC's `n3` fixes N, leaving only B free.
* `V.tsv` selects encodable temporal models with a state goal and rule A
  fairness (next or a direct sub-action without binders). It records the goal,
  fairness and ranking evidence. A dash in `agree` means no ranking result.
* `changes.tsv` compares historical and current membership, class, cap and
  comparable proof kinds and obligation counts, once per differing key.
  For U the reference is the complete [U5 sweep](sf_baseline/lists/U5.tsv)
  and its UA, UB and UR5 lists. For named bounded and hand-written rows the
  reference proof is `res.before` where available. An absent old key or proof
  is marked with a dash. A candidate outside the frozen lists has no historical
  eligibility measurement. A new list entry alone cannot establish a prover regression.

NV0 is an emulation using the encoder's initial-state scripts. `nv0_case` and
`nv0` record the query or why it was unavailable. `nv0_syntactic` evaluates the
proposed syntactic rule on the IR. No NV0 implementation is part of this build.
The dump-based `nv0` emulation column is not evidence because it negates `(and true true)` for case-3 models (see #173).

The archived `l0_rerun/`, spike certificates, round data, `engine_hot.txt`
and `repin.tsv` are outside regeneration. The learner itself is unavailable.

## Results and limits

The [cold comparison](cold.md) lists all non-timing differences. The committed
pass has 220 models and 160 lifts. All ten list sizes and all proof kinds
repeated. Detailed diagnostics and explicit checks near deadlines varied.

### Against the previous tables at 97b72b88

Compared on shared columns, 52 corpus rows and 110 existing U rows changed.
The previous sweep used a Linux build at 42ee7b6 with Z3 5.5.0. The only
intervening change under Spock was a benchmark script. The environment, solver,
cap checks and reporting changed together, so individual solver differences
cannot be attributed to a single cause.

* The 72 proved models stayed proved. Five proofs now fail with obligations
  available for inspection. `alternating_bit.two_data` and `tcp.two_peers`
  were unknown. Both `disruptor_mpmc` models and `disruptor_spmc.spmc` timed out.
  All five explicit checks returned ok. The full failure labels now survive
  the old 400-character cutoff. `bakery.two_procs` timed out on the NV0 query.
* U gained `sums_even.mc.MAX_NAT` because its literal uses digit separators.
  It proves at 2^62 − 1 with zero obligations. The model only checks assumptions,
  so the NV0 marker has no state implementation. Lifting now keeps same-line
  bindings in both history models. Their small checks pass. Eight
  `stale_shrink` lifts now descend past overflow and two PCR lifts descend
  after the symbolic step. Of 17 existing lifts with a different proof kind,
  eight are the overflow cases, four finished after previously timing out and
  five moved between failed and unknown. The NV0 status now distinguishes a
  missing proof from an encoding refusal, and triage labels timeouts explicitly.

### Against the historical spike

[The 69 differences](changes.tsv) comprise 34 bound models and 35 lifts.

* The frozen R and E keys still give 20 safety violations and 34 safe or
  temporal-only checks. `history_idioms.skip_ghost` now has only a reachable
  CTI, and `stale_shrink.patient` differs by one proved obligation. The current
  candidate rule also picks up 32 keys outside the lists, including failures
  without triage. Three qualify for R and 27 for E. `elevator.safety_large`
  and `ewd998_chan.trace` exceeded the explicit-check limit.
* Six U classes differ under the IR test and ten caps differ (overlapping
  categories). The historical syntax test marked some ranges without a dependent
  key or quantifier and missed other dependent sets or quantifiers. The repaired
  `history_idioms.clean.MAXREV` has no current safety witness at the tested
  values. Seven recovered `stale_shrink` variants have witnesses and one joins
  UA. Of U5's eight 60-second timeouts, five now return reports and three
  still time out at 180 seconds. Other solver differences include undecided
  obligations and one Z3 exit on `dining_philosophers_pcal.five.NP` (SIGSEGV).
  The latter has a historical failed U5 proof and a solver error in the later
  frozen UB run. Its current encodability is unknown.

The corpus has 86 failed proofs, 72 proved, 52 errors, nine unknown and one
timeout (`yo_yo.five_nodes`). U partitions into UA 32, UB 27, UR 17, controls 23,
60 refusals and the one solver exit. All three lifted proof timeouts are
`disruptor` SIZE variants in UB. Seven lifts have at least one explicit probe
timeout. The first-step symbolic results include a timeout for `bakery` and an
unfolding limit for `ewd998_chan`. See the rows for individual diagnostics.
