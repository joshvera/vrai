# Observed evidence

The baseline was exported to `/private/tmp/vrai-temporal-gaps.7TotihX9/base`
from `64ef4b929c4ec0eb9732b8fbe6e985bbd4c406ab`. The worktree started at
`4fa98e78bc2a4c14d9b78d8ad7ccc82bb107d9fa`, which descends from that
base. The Rust exporter and past test use source from the separate baseline
directory. No files were swapped into the active worktree. Both cases and
controls use the same baseline production tools. Source edits in controls
affect only the generated inputs for that run.

The reused Pipeline executable was built for the inventory lane from
`8fa28feb63178f2a4ad68dd500343afe10a7ba20` (Lean 4.36.0, Lake 5.0.0-src+611c117).
The only formal source differences between that revision and the exact
workstream base are `formal/Surface/Main.lean` and
`formal/Surface/Surface/Check/Contracts.lean`. Pipeline imports neither.
Its translation and checking sources and their dependencies match the exact
baseline. There are no Rust corpus source differences between those commits.
The 14 input files matched [their SHA-256 pins](sources.sha256) before and
after replay, and the exported graphs report no imported files.

Tool output and the SHA-256 pins of the build and command-line utilities are
in `/private/tmp/vrai-temporal-gaps.7TotihX9/provenance.log`. Principal
versions and inputs observed:

| Tool | Version |
|---|---|
| Git | 2.54.0 (Apple Git-157) |
| just | 1.50.0 |
| Python | 3.14.7, optimized at level 2 |
| Cargo | 1.97.1 (c980f4866 2026-06-30) |
| rustc | 1.97.1 (8bab26f4f 2026-07-14) |
| Lean | 4.36.0, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9 |

| Input or executable | SHA-256 |
|---|---|
| Inventory JSONL from `e6ce6c7faeff014f02c2628b48d97bfe4528c58a` | `5038de39a0da475d965033de74da5ca01caec639a8e0cfd0467351030ee449be` |
| Fresh `ast_dump` | `31ab9a502cd625f621f68a069a8eff5fc57dce6336e91816f6e670243f303d46` |
| Fresh `past-78a48eadc1e9757c` | `e962cf55be7617ca94e72febc3a7225ebe05c5c454349f70d0790b2c56ede086` |
| Reused `pipeline` | `b8cf3557b363d020c1dc9e47f0288b8676c99f623a48950054a06a99f1e5e3a6` |
| Python interpreter | `c8a41706db062af069cf32b388a29eb2879b810d2d8dd4a5fd5bda3d163132ac` |

Git SHAs in this report identify Git objects. All file and binary pins above
use SHA-256. Git replacements were disabled for the archived base, inventory
and source pins.

## Executed recipes

From `research/temporal-gaps`:

```sh
D=/private/tmp/vrai-temporal-gaps.7TotihX9
P=/private/tmp/gapfix.0yGAC4ej/base/formal/Pipeline/.lake/build/bin/pipeline
S=b8cf3557b363d020c1dc9e47f0288b8676c99f623a48950054a06a99f1e5e3a6
just prepare "$D"
just experimental-fixtures "$D" "$P" "$S"
just experimental-controls "$D" "$P" "$S"
just check-older-once "$D"
```

`prepare` exited 0. The fresh offline Cargo build in the single private
target directory ended with:

```text
   Compiling spock_types v0.15.0 (/private/tmp/vrai-temporal-gaps.7TotihX9/base/spock/crates/spock_types)
    Finished `dev` profile [unoptimized + debuginfo] target(s) in 3m 10s
```

`experimental-fixtures` exited 0. Excerpts from `fixtures.log`:

```text
corpus: 14 source files, 55 lowered and translated models, 41 rejected requests across 33 models
checker-only (pinned ledger): {'unsupported:shape': 5, 'unsupported:constraints not supported': 19}
bounded_leads_to/rejected: State::respond_in_time, fairness 0, not modelled: translator: a temporal formula of another form, states 3, props exit 1
bounded_leads_to/neighbor: State::respond_in_time, fairness 0, not shown, states 3, props exit 1
bounded_possibly/unwrapped: State::can_settle_in_one, fairness 0, not modelled: translator: the temporal operator possibly, states 3, props exit 1
temporal_call/neighbor: State::convergence, fairness 9, not a checked shape, states 2, props exit 1
fairness_value/neighbor: State::liveness, fairness 2, holds, states 4, props exit 0
temporal_call_writes/neighbor: State::convergence_if_only_writes, fairness 6, not a checked shape, states 3, props exit 1
temporal_call_executions/neighbor: State::convergence_if_only_executions, fairness 3, not a checked shape, states 3, props exit 1
fixtures: 21 pairs and 4 unwrapped controls
random-model boundary: 3 Rust refusals for the linear-time neighbors
experimental-fixtures exit=0
```

`experimental-controls` exited 0. It checked that every seeded case failed
for its intended reason. The source changes remove a bound, remove a property
request, remove one applicable fairness condition, or replace a translated but
unchecked implication with a checked shape. Each edited source passes through
`ast_dump` and `trcensus`; the checker control reaches `pipeline props`. The
zero-case control presents the runner with no selected files. Actual output:

```text
translate: exit 1, ('bounded_leads_to-rejected.spock', 'translated'): expected [], got ['respond_in_time']
omit: exit 1, witness: missing effective request State::review_precedes_release
empty: exit 1, fixtures: zero cases
fairness: exit 1, ('witness', 'Rust fairness binders'): expected 2, got 1
checker: exit 1, temporal_call-neighbor.spock: expected 'not a checked shape', got 'holds'
experimental-controls exit=0
```

`check-older-once` built and ran the existing test binary at the exact base
and exited 0. Excerpt from `older-once.log`:

```text
    Finished `test` profile [unoptimized + debuginfo] target(s) in 5m 27s
running 5 tests
test refuses_model_combinations_and_trace_mode ... ok
test history_is_not_deduplicated_at_the_join ... ok
test malformed_direct_ir_is_an_error_but_false_is_a_verdict ... ok
test limits_errors_and_other_temporal_failures_leave_past_unchecked ... ok
test initialization_and_implicit_stutters ... ok
test result: ok. 5 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.16s
```

Full commands, JSON outputs, generated fixture sources and SHA-256 manifests
are under `/private/tmp/vrai-temporal-gaps.7TotihX9`. The successful fixture
run is in `observations-0nssr6z_`. The red command output and child run paths
are in `observations-piecu30m`. The combined logs are `prepare.log`,
`fixtures.log`, `controls.log` and `older-once.log`.

## Scope of the observations

This is a replay of the affected files with the observed identities and
dispositions. It exercises typed lowering, translation diagnostics, and
checking on the small graphs. It estimates neither full-corpus coverage
outside the pinned inventory nor general translation soundness. The existing
Lean monitor theorem addresses its stated Boolean past fragment along
a behavior. It does not establish a Surface translation or Rust/Lean
equivalence.

## Shortcuts

- The local experiment reused the hash-verified Pipeline artifact while
  `contracts-all-proof` had first access to Lean builds. A fresh Pipeline
  proof build, axiom audit and full differential CI run remain unrun.
- GitHub CLI could not reach the API to read live issues #137 and #248 or
  open PR reviews. The reconciliation is based on the pinned design, history,
  and executable evidence. A local fetch of main was denied access to the
  worktree's `FETCH_HEAD`. See `github.log`.
- The independent Sol review against the pinned checklist is pending.
