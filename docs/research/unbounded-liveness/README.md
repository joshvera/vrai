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

## Recovery and shortcuts

- [#161](https://github.com/vrai-lang/vrai/issues/161) tracks stale learner
  results. The learner is absent. Generate fresh candidates for `coffee_can`
  and `real_time_hour_clock`. Use the 11 headerless `sf_baseline/lists/UR5.tsv`
  control identities and regenerate the lifts. The tag lacks the lifted
  sources. Revalidate witnesses because the later sweep found none for
  `history_idioms.clean.MAXREV` at the tested values. Keep the 17 later `post_nv0_fix/UR.tsv` rows separately, alongside the 15 hand-written probes and the measurement tests at the pin.
- [#160](https://github.com/vrai-lang/vrai/issues/160) deferred Z3 5.3.3,
  prover citation updates and inventory regeneration. Recover
  [engine_hot.py](https://github.com/vrai-lang/vrai/blob/22d2153f890944bc1a8c5cd2e0b9ac1be47b6e5d/research/unbounded-liveness/engine_hot.py)
  and adjacent `engine_hot.txt` from `archive/engine-hot-22d2153f`.
  Regenerate on the measured engine before the four seeded comparisons.
  Historical name matches give no timing evidence. Keep the
  [upstream performance gate](../../../.github/workflows/spock-perf.yml)
  and separate base comparisons for arm S and #282.
