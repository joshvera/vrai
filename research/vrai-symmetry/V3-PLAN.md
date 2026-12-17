# V3 plan for #431

## Pin decision, 2026-12-17

Keep the actual V2 candidate. Josh authorized resolving the pin and funding V3. The source trees below are Git object IDs for `spock/crates/spock_engine/src`.

| Role | Commit | Source tree |
|---|---|---|
| Original seal | `13a0872d691d87aeb3d57b13908936df5c2711a0` | `7f3db5cf231e45648897e0d750112e12784630a5` |
| V3 candidate | `f0207aa42deab92288467ddf76d595a1f44676e1` | `7fa3f3423ab87b110e742c5ceb36b4c9ee8cb9f7` |

**Resolved by recorded port.** Josh selected the independent sealer's [re-pin published at 12:18:40Z](https://github.com/vrai-lang/vrai/issues/431#issuecomment-7805687806). It binds the V2 candidate above to the [original commitment](https://github.com/vrai-lang/vrai/issues/431#issuecomment-7779122315). Preserve both digests.

- Original SHA-256 `06414217baf8801a062ef88c47fbabb4ea87b4a7ed8137c5a13bde07d6b66e3d`
- Recorded port SHA-256 `1d359b6d6a0e8da54186bf2570a23c8df0635789622ac2cb67ca2ade3a458324`

The sealer confirmed every row applies and compiles at the candidate in the default and `keep-bridge` builds. Qualification and scoring remain private evaluator work after the freeze.

## Approved budget

The V2 balance of 40m40s plus 620 approved minutes gives 660m40s available. V3 is capped at **660 aggregate hosted Linux runner-minutes**. The later #458 bounded rerun charged 70s. Enforce the smaller remaining cumulative balance of **659m30s**. The final private attempt is conditional on both eligibility and remaining funds.

| Work | Full dispatch ceilings | Minutes |
|---|---:|---:|
| Three clean repetitions at the pinned revision | 3 × 16 | 48 |
| Development, historical controls and freeze | 2 × 30 + 36 + 7 | 103 |
| Five warm pairs and one cold pair | 5 × (7 + 16) + (7 + 27) | 149 |
| Private qualification, both arms and independent replay | 8 × 40 | 320 |
| One extra private attempt for demonstrated invalidity | 1 × 40 | 40 |

These are hard planning caps including setup, artifacts, scans and failures. Warm ceilings come from V2. Cold and fault costs are unmeasured. Charge actuals after each dispatch. Never start without its full ceiling available. Park on exhausted evidence budget.

## Gates in order

1. Pin one candidate. Require three identical clean results, zero unexplained gaps, all 84 schedules and 12 obligations. Run M1–M6 individually in two batches of three with clean controls. Require all six registered discrepancies, including pure-symmetry BothBad in both orders for M2 and M6. Score pr55 and c2–c4 separately, requiring 4/4 clean and 4/4 independently verified historical detections.
2. Before unsealing, commit and review `FROZEN.sha256` covering the adapter, model, fixtures, reference, normalizer, scorer, binaries, toolchain, seal digest and complete candidate-base `symmetry.rs` test inventory and settings.
3. Pair control then contract plus fixed regressions at identical SHA, runner class and cache state. Use prebuilt binaries for warm pairs and empty caches for cold. Measure creation-to-completion wall time including queues. Each warm delta must be ≤5m and cold ≤20m. V2’s preliminary +7m58s is a warning and earns no binding credit.
4. Only the evaluator unseals and runs privately outside the public repo. Qualify compilation, activation and an independent observable difference. Run each patch alone against the contract and full comparator separately. Use seeds 10000–10255, ≤32 inputs each through inspection. Count only independently replayed semantic rejections. Valid survivors stay in the denominator. Use ordered reserves only for proven invalidity.

Require eight valid cases, ≥7/8 detected, every critical case and ≥2 incremental detections with completed passing comparator runs on those faults. Archive failures and exclusions. Apply [V0’s decision rules](https://github.com/vrai-lang/vrai/blob/216573898c5fdde55ba9002f6775ba6c4f77f207/research/vrai-symmetry/PREREGISTRATION.md#L315-L321) unchanged. Stop for review before any V4 work.

## Public evidence and review boundary

The V3 controller runs in its own checkout. The public development arm
copies only the entry point and rejection-aware driver into the disposable
candidate. The candidate adapter supplies the fixture and panel to the
bridge. Record the loaded module path and check its pinned digest. Keep
the unmodified V2 driver for clean and timing runs. The control driver
checks conformance failures at their actual input, including step six
on four-slot schedules. Freeze both binaries.

After history restores the engine, it builds and inventories the full
default-feature comparator. The freeze arm takes the first accepted clean
run ID in `v3_run` and the history run ID in `history_run`. It verifies
the two named public artifacts, writes and checks `FROZEN.sha256` and
records the two public commitments in its header and hashed provenance.
The controller root, nested `candidate/reference`, `clean-evidence` and
`history-evidence` reproduce its paths. Commit the emitted manifest,
provenance and baseline settings and review them before any private run.

The cold control run ID is the pair ID. Supply it to the contract in
`v3_run`. Each arm records empty Cargo home and target state before
work. Keep the completed workflow metadata as `run.json` beside each
artifact, including databaseId, attempt, status, conclusion, headSha,
createdAt, updatedAt and url. The `cold-pair` recipe binds both IDs,
checks environment and revision equality and writes the wall-time delta
only after both workflows finish. Retain over-limit measurements.

The independent evaluator alone runs `evaluation` on private runners,
with the workflow's repository visibility supplied as
`KEEP_REPOSITORY_VISIBILITY`. The recipe drives the reserved seed range
against the frozen clean inventory. The evaluator separately runs the
deterministic inventory, fixed regressions and comparator, and adjudicates
any unresolved observation by independent replay. No exception earns credit.
