# Shortcuts

Every deliberate shortcut gets an entry here and a GitHub issue labeled
[`shortcut`](https://github.com/joshvera/vrai/issues?q=label%3Ashortcut). A PR that takes a shortcut adds its
entry in the same PR, and review checks for it. When the shortcut is closed, remove its entry and close the issue.

Each entry says what was skipped, why, the risk, and what closes it.

| Issue | Skipped | Why | Risk | Closes when |
|---|---|---|---|---|
| [#158](https://github.com/joshvera/vrai/issues/158) | spock 0.16 merge (#131) parked. Its Lean checker and translator refuse closures, match guards, `?`, generic fns, `#ghost`, floats, `Char`, `String` | Correctness and CI work comes first | Those features would get Rust-only answers with no Lean meaning | Each feature is ported to Lean, or kept out of the supported release surface |
| [#159](https://github.com/joshvera/vrai/issues/159) | No explicit end-of-stream marker for streamed trace verification (#153) | #153 scoped it out as a separate design question | A cleanly ended stream and a truncated one can't be told apart beyond #153's repairs | Marker designed and enforced in `spock trace`/`drive` |
| [#160](https://github.com/joshvera/vrai/issues/160) | L0 (#151): z3 5.3.3 run, re-pinning `prove.rs`/`encode.rs` citations, `engine_hot.txt` regeneration | L1 is deferred and these only prepare it. 0.16 moves the cited lines anyway | L1 restarts on stale citations and an unknown z3 5.3.3 status | Redone on the base L1 builds on |
| [#161](https://github.com/joshvera/vrai/issues/161) | L0 learner columns (tier, instances, facts, terms) are historical PR 63 runs, not remeasured | The learner spike isn't in the repo, and L1 is deferred | The learner's numbers may not hold on today's prover | Lists regenerated with the L1 learner |
| [#162](https://github.com/joshvera/vrai/issues/162) | NV0 (#157) leaves fully bound explicit `spock check` accepting an empty init | Separate engine lane covering safety, temporal and probability routes | A bound model with no initial state passes `check` vacuously | Empty-init lane lands. Josh chose a hard error, exit 1 |
| [#163](https://github.com/joshvera/vrai/issues/163) | Machine closure under constraints and vacuous property antecedents aren't checked | Split from NV0 by the design review | Liveness or implication properties can hold vacuously | D2 machine closure and a property non-vacuity check |
| [#164](https://github.com/joshvera/vrai/issues/164) | No `expect` form matches an `init_nonempty` failure | NV0 spec accepts the grading cost. Not the same defect as contradictory assumptions | A fixture meant to have an empty init can't be graded `ok` | A distinct expect spelling, if a fixture needs one |
| [#165](https://github.com/joshvera/vrai/issues/165) | `spock_smt/tests/progress.rs:389` times out locally on z3 5.4.2 (main and #157 alike) | Predates NV0. A solver-version difference, and CI pins 5.5.0 | A red test on non-CI z3 versions can hide real regressions | Passes on the supported z3 range, or the range is stated and checked |
| [#175](https://github.com/joshvera/vrai/issues/175) | Temporal claim inventory across the corpus (requested claims, omissions, slow models) and new temporal operators | Deferred by the #127 brief to the prop-ledger and once lanes | The ledger can't certify every corpus claim. A safe verdict alone doesn't show that the temporal claims were checked | Property inventory lands and the ledger is rerun on it |
