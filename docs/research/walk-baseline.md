# Which walks find bugs sooner?

Design for [Vrai #200](https://github.com/vrai-lang/vrai/issues/200). No campaign results yet.
Compare each policy with explicit uniform walks using the same clean model and
faulty implementations. Guard reach can explain a result. It cannot win the comparison.

## Source pins and compatibility

- Vrai `origin/main` at `32eb6f732690a699022187942e58013575cc1a0e` (V, paths under `spock/crates/`).
- [Testbed main](https://github.com/joshvera/conformance-testbed/tree/3c672a881c9f5ded920aeb90b56f5dba8e2634f0)
  at `3c672a881c9f5ded920aeb90b56f5dba8e2634f0` (T).
- [Learned experiment](https://github.com/joshvera/conformance-testbed/tree/02fbef574b03a41662f2494d496e569c01f110b7/eval/targets/learned)
  at `02fbef574b03a41662f2494d496e569c01f110b7` (L, paths under `eval/targets/learned/`).

[Spock #106](https://github.com/joshvera/spock/pull/106) dropped action goal IDs,
cases and `--cover actions`. Vrai #106 concerns determinism. Action witnesses
remain in `coverage.actions` under guards. Conditions were removed separately
(Vrai `spock/docs/rfds/F0001-fork-extensions.md:200-210`). Only the first and
third policies below ship as walk modes in V. Status here is from source inspection.

1. **Uniform D60** works via `--uniform` (V `spock/src/walk_cmd.rs:42-52,75-107`,
   T `crates/harness/src/shrink.rs:750-779`). #106 leaves sampling intact.
   Choose an enabled non-stuttering action uniformly, then a changing move
   uniformly (V `spock_engine/src/search.rs:2934-2959`). Bare walk defaults to W60.
2. **Saved R** lives in T `eval/corpus3c.py:39-40,63-68,84-126` and
   `crates/harness/src/eval.rs:681-754,760-816`. Replay survives. Generation
   requests removed families and calls a now-batched helper as if per seed
   (T `eval/reach.py:95-112`). Rebuild guard R from uniform 60-step walks on
   the walk model. For slice j use seeds 1000+20j through 1019+20j. Greedily
   choose the least frequent uncovered reached guard (tie by ID), then its
   lowest-seed walk. Save whole input sequences in order, remove all covered
   guards and repeat up to five walks. Replay once then fill with fresh D60.
   This fixes the base policy and caps R at half the step allowance, adapting
   T `eval/RULE.md:300-311` to isolate saving from weight selection.
3. **3c steering W60** works in V `spock/src/w60.rs:1-19,72-89,149-224`.
   T `eval/reach.py:115-155` still asks for action goals. Use V's current
   single-model derivation. It counts actions taken internally and uses guard
   search action witnesses for rare paths. Seeds 1000–1099 score uniform,
   capped inverse frequency, three inverse iterations and rare-path boosting
   by minimum reach then total, ties in that order. Record uniform wins as
   ties in policy choice and derivation errors as failures. Check identical
   input streams before claiming a distinct strategy.
4. **S60** survives in T `crates/harness/src/eval.rs:558-603`. Its launcher
   `crates/xtask/src/eval.rs:651-675` still asks for actions and fails. Feed
   the Rust sampler the walk model's step actions in declaration order,
   checking names against guard search witnesses plus unreachable names.
   Freeze the ordered list. SplitMix64 uses the walk seed, draws the entire
   half-probability mask until nonempty, then included weights round(16^v),
   then length 30–300. Use code order where T `eval/RULE.md:155-165` suggests
   interleaving. Pass excluded weights explicitly as zero. All-zero enabled
   totals revert to uniform in V.
5. **Learned L60** is absent from both mains. L `lw.py:29-69,101-106,119-183`
   requests conditions, action coverage and action IDs. Port pure `learn`
   with defaults (10 batches of 200, top 10%, Luce fit, cap 16). Use full
   guards/writes plans and reconstruct first action visits from 1-based
   `walk.steps[].taken` with private name keys. Preserve offered sets and
   first-visit prefixes. Apply the guard filter below before rarity scoring.
   L `mix.py:2-17` combines W60 and L60. MIXA needs a separate comparison
   if requested. Its old reach result gives no detection credit here.

## Guard evidence

Freeze a complete clean guard search per exact spec and walk model. Key by
model, action, require and part. For a reached reference goal require a
reached walk witness of the same form. Unique cause requires all other
requires to hold. Short circuit requires only earlier ones (V
`spock_engine/src/requires.rs:63-70`). Report matched counts by form,
rejected weak hits and raw ID hits separately. Stop on incomplete reference
search or inconsistent stronger evidence. Never infer form from brief IDs
(V `spock/src/cover_walks.rs:161-168`, `spock_report/src/json.rs:477-502`).
Test paired rows with the same ID. Short against unique must score zero,
short against short and unique against unique one each, missing witness zero.
Check agreement with V `spock/src/w60.rs:104-117` and T `eval/reach.py:95-112`.
For Advisor, confirm exact matching versus admitting stronger evidence and
whether private action features should remain after #106. Freeze before runs.

## Fixed panel and runner changes

Use T `eval/mutants/{paxos,two_phase,kvs}.json`, every `viable == true`
implementation diff, one at a time on clean T. In that target order, sort IDs
within target bytewise and append LF to each. The 32 + 16 + 28 IDs hash to
`445b77df24c4103f906f90795693a283127efd3936ea71826fca85a81bc0d85c`
(SHA-256). Use `three_ballots`, `three_rms`, `small` respectively (T
`eval/reach.py:26-30`). Keep survivors including possible equivalents.
Verify patches, builds, model parsing and clean strict replay for every arm
before scoring. A broken cell blocks comparison. Publish its error and rerun
the paired block after repair, without replacing IDs or dropping hard cases.

From Vrai root with T checked out at `$TB`, these are example production
calls for the future runner. Repeat with the other two target/model pairs.
`$PLANS` contains JSON lines like `{"seed":20000,"steps":60,"weights":{}}`.

    cargo build --locked --release --manifest-path spock/Cargo.toml -p spock-cli --bin spock
    export SPOCK_BIN="$PWD/spock/target/release/spock" JOBS=1
    unset SPOCK_WALK_ARGS SPOCK_VM
    cd "$TB"
    f=specs/kvs/kvs.spock
    m=small
    "$SPOCK_BIN" check "$f" --model "$m" --json --no-cache --workers 1 --cover guards
    "$SPOCK_BIN" check "$f" --model "$m" --json --no-cache --workers 1 --cover guards,writes --walk-plans "$PLANS"
    "$SPOCK_BIN" walk "$f" --model "$m" --json --show-weights
    "$SPOCK_BIN" walk "$f" --model "$m" --json --uniform --steps 60 --seed 100000000

Extend T `crates/xtask/src/eval.rs:1481-1684` to build each mutant once
and dispatch the five policies. Bypass estimated walk counts, extra walks
for killers, witness tiers and parallel replay. In T `crates/harness/src/eval.rs:607-644`
replace the walk-count loop with the limits below. Use explicit repeated
`--weight ACTION=N` in place of `--uniform` for frozen nonempty vectors.
Use the same strict `replay_one`, probe domain and fresh driver per walk
including saved inputs. Share probe deduplication only within one cell.
Log ordered inputs, probes, seeds, vector, elapsed times, steps and verdict
to private run files. Archive source, spec, patch, toolchain and binary
hashes, host, commands, calibration outputs and raw logs.

## Paired budgets and decision

Run blocks A and B with run seeds 100–119 and 200–219 respectively.
Walk k starts at k=0 with seed 1,000,000 × run seed + k, k < 999.
Set i = run seed mod 5 and j = i in A or i+5 in B. Use j for both the
saved slice and the L60 learner. Saved R uses calibration seeds 1000–1099
in A and 1100–1199 in B, with four run seeds per slice in each block.
Train L60 once per target per j (RNG 1000+j, walk seeds 20000+2000j
through 21999+2000j). Build setup independently for each block and freeze
both on clean data before observing mutant outcomes. W60 retains its fixed
scoring seeds in both blocks. Use one isolated core, release binaries and
serial cells. Rotate starting arm by run seed plus mutant ordinal modulo
five, reversing order in B.

Run two separate comparisons per mutant, seed and policy.

- **Steps** allow 600 replayed transitions, including saved prefixes.
  Clip the last walk to the remainder. Restart on early stop. Record empty
  walks and probes separately. A 30 s watchdog or seed exhaustion before
  completion without detection invalidates the cell.
- **Wall** allows 2 s on a monotonic clock including generation, process
  startup, probes and replay. Charge measured policy-specific setup
  (search, calibration, selection, saving or training) divided by 100
  independent uses of that model, a proposed reuse horizon. Charge each saved slice its own 20 walks. Zero remaining
  time means a miss. Seed exhaustion before deadline invalidates a survivor. Enforce the deadline during walks and probes. Also
  report full setup steps and time, cold first-use cost and warm replay
  separately. Build and common validation are outside both budgets.

Stop at first confirmed implementation divergence or mutant-only panic
(T `crates/harness/src/eval.rs:208-224`). Replay the exact failing prefix
and probe twice on fresh mutant and clean instances outside timing.
Require the same failure twice and two clean passes. Harness errors,
driver faults, hangs and flaky failures require investigation. Count no
late detections. Record step and elapsed time at first failure, including
step zero. For wall misses assign 2 s in the restricted mean time to
detection (RMST). Report step misses at 600 analogously.

For each block and budget report distinct IDs ever detected, mean detected
IDs per seed out of 76 and paired wins/losses by target. Compare the mean
count and wall RMST with uniform. Bootstrap 20,000 paired samples of
mutant IDs within target, carrying all seeds together (Python Random(200)).
Compute wall count gain as challenger minus uniform mean detections and
time saved as 100 × (1 − challenger wall RMST / uniform wall RMST).
Recompute both gains in each sample. Report one-sided 99.375% percentile
lower and upper bounds separately for each gain (eight arm/endpoint
comparisons per direction).

Promote only if the same path passes on the pooled panel in both blocks.

- **Detection** requires a wall count gain of at least one mutant on
  average and a wall count gain lower bound above zero.
- **Time** requires at least 10% time saved, a time saved lower bound
  above zero and no loss in mean wall detections.

In each block, either path also requires no loss in mean step-budget
detections and a positive point estimate on that path's wall endpoint
in at least two targets. Publish seed spread and leave-one-target-out
effects. Claims apply to this panel and reuse horizon only.

A replicated null for practical gain requires both upper bounds to fall
strictly below their respective thresholds in each block (wall count gain
below one and time saved below 10%). Classify every other non-promotion
as inconclusive, including split paths or intervals that still allow a
practical gain in either block.

Repeat this table for each block and target and the pooled panel.
Counts show distinct / mean. Deltas and bounds use positive for better.

| Policy | Step count | Wall count | RMST ms | Setup s | Wall count gain (lower, upper) | Time saved % (lower, upper) | Weak hits rejected | Decision |
|---|---|---|---|---|---|---|---|---|
| D60 | | | | | ref | ref | | control |
| Saved R | | | | | | | | |
| W60 | | | | | | | | |
| S60 | | | | | | | | |
| L60 | | | | | | | | |

Plan for 15,200 cells per budget. At an assumed 1 s per step-budget
cell and the full wall allowance, allow about 12.7 serial hours plus
builds, calibration and confirmations. Replace the assumption with a
clean pilot estimate before launch. No runtime was measured here.

## Closing #200

- [ ] Pin the runner and resolve Advisor questions. Verify guard fixtures,
      clean controls, all 76 patches and five distinct policy dispatches.
- [ ] Publish both complete paired matrices, timing breakdowns, replay
      evidence, raw artifacts, intervals and decisions for every challenger.
- [ ] Josh decides whether 100 uses reflects deployment.
      Recommend retirement only for an arm with a replicated null.
      Drop that arm from routine evaluation (saved selection, S60 or L60)
      or restore uniform as the default for a W60 null. Preserve saved
      regressions and manual weights. Document inconclusive results and
      leave those arms unchanged.

## Shortcuts

Research scope covers these sequential implementation mutants. It cannot
establish generality for spec faults, concurrent drivers or MIXA.
Implementation is deliberately deferred to #200. The adapters, credit
fixtures, timing loop and campaign remain unbuilt or unrun. Until those
checks pass, historical coverage cannot justify changing defaults.
