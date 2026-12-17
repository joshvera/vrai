# Unbounded inference and liveness

[#151](https://github.com/vrai-lang/vrai/pull/151) remains unscheduled.
[#298](https://github.com/vrai-lang/vrai/issues/298) moves the
[plans](https://github.com/vrai-lang/vrai/tree/22d2153f890944bc1a8c5cd2e0b9ac1be47b6e5d/docs/research/unbounded-liveness)
and [L0 measurements and controls](https://github.com/vrai-lang/vrai/tree/22d2153f890944bc1a8c5cd2e0b9ac1be47b6e5d/research/unbounded-liveness)
to `archive/unbounded-inference-22d2153f`. The [return criteria](../removed.md#items)
apply after the bounded fragment proofs and 0.17 integration.

## Proof boundaries

L1 proposed unbounded data at a fixed process count. Report any-N process
experiments separately. A solver-free learner would propose invariants.
Spacer would be optional after L1 only if measurements justified it.
Neither proposal source is trusted. Recheck generated `proofs/` certificates
independently with plain `spock prove`. This would still trust Z3 and lowering.
The proposed `--infer` and `--infer-check` modes never shipped.

Require an admitted initial state for every admitted constant valuation
(NV0). Discard the pre-fix dump emulation (#173). Keep constrained machine
closure and reachable property triggers separate under
[#163](https://github.com/vrai-lang/vrai/issues/163) and
[F0017](../../F0017-proof-certificates.md#shortcuts). One fair run cannot
establish fair extensions of every finite prefix. Preserve the empty-start,
off-step fair action and unreachable-trigger cases in the archived plan §4
of [Liveness and Lean](https://github.com/vrai-lang/vrai/blob/22d2153f890944bc1a8c5cd2e0b9ac1be47b6e5d/docs/research/unbounded-liveness/liveness-and-lean.md).

Liveness requires Lean kernel checking of `drain` for every natural
`N ≤ 2^62` under weak fairness of `work` (eventually `x = 0`, rank `x + 1`).
The archive describes this goal but lacks `drain_live.spock` and the proof.
The `drain_safe` certificate covers safety only. A hand-written theorem
would still leave source elaboration and certificate transfer open.

## Experimental L0 recovery

The [hosted measurement](../../../.github/workflows/infer-l0.yml) runs the
[`measure` recipe](../../../ci/experimental/infer-l0/justfile) on the two
data-parametric cases in the return criteria. It regenerates each lift from
the checked-out specs, freeing one constant at a time from 1 through
`2^62 - 1` for coffee and `2^62` for the clock. The three coffee models
become equivalent after lifting. Count them as one file.

`walk-bounds-v1` samples 64 seeded walks of up to six steps per binding.
Each instance contributes its distinct sampled states. The learner keeps
pairwise differences and sums relative to the free constant whose upper
bound is exactly zero at all three bindings. Tier 0 means unconditional
bounds. Integer fields supply the terms and there are no phase facts.
These are samples, so a fresh uncached `spock prove` must establish the
strengthened lift with vacuity checks on and the same unchecked list.
The artifact includes the walks, lifted sources, certificates and reports.

## Recovery and shortcuts

- [#161](https://github.com/vrai-lang/vrai/issues/161) remains open for L1
  and full list regeneration. The original `sf13.py` is missing. Its archived
  measurements remain historical. Keep the 11 original `sf_baseline/lists/UR5.tsv`
  controls separate from the 17 later `post_nv0_fix/UR.tsv` rows and the
  15 hand-written probes.
- [#160](https://github.com/vrai-lang/vrai/issues/160) deferred Z3 5.3.3,
  prover citation updates and inventory regeneration. Recover
  [engine_hot.py](https://github.com/vrai-lang/vrai/blob/22d2153f890944bc1a8c5cd2e0b9ac1be47b6e5d/research/unbounded-liveness/engine_hot.py)
  and adjacent `engine_hot.txt` from `archive/engine-hot-22d2153f`.
  Regenerate on the measured engine before the four seeded comparisons.
  Historical name matches give no timing evidence. Keep the
  [upstream performance gate](../../../.github/workflows/spock-perf.yml)
  and separate base comparisons for arm S and #282.
