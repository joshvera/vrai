# Unbounded safety inference and liveness for Spock: plan

Status: research, not scheduled. Nothing here is built or run by CI. The plan is kept so
the work can resume, and it may not.

Design for `spock prove --infer` (milestone L1) and unbounded liveness (L2 and later),
copied from the research folder. Start with `plan.md` (index, milestones,
decisions), then `l1-build.md` (the L1 build specification). `liveness-and-lean.md`
covers L2+, the machine-closure options, the Lean statements, the optional Spacer
oracle (§14) and the in-house checker track (§15). `solver-free.md` is the spike that
made the solver-free learner the default.

The plan cites `evidence.md`, the review files and `spikes/`, which were not copied
(about 300 KB of measurements and prototype scripts). The prototype learner and its
baseline runs are under `research/unbounded-liveness/sf_baseline` and
`research/unbounded-liveness/l0_rerun`. Paths under `ci/infer/` in `l1-build.md` name
where L1 would put its fixtures; today that material lives in `research/unbounded-liveness/`.

Decisions taken by the owner (Dec 11, 2026):
- L1's promise is unbounded data with a fixed process count; process-count (any-N)
  models are attempted and labelled, their rows reported, not gating.
- NV0 (every admitted constant valuation has an initial state within the
  constraints) is an obligation of `spock prove` for every model.
- Certificates live in generated files under `proofs/` beside the spec root,
  checked by `spock prove --infer-check`.
- The default candidate source is the solver-free learner; Z3 Spacer is optional
  (`--oracle=spacer`), after L1, only if a measured list needs it. Long term, SMT
  solvers are to be removed from vrai/spock.
- The Lean spike (LS0a/LS0b) runs on the owner's Mac, not in CI.
