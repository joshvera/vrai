# Observed evidence

## Initial run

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

## Round 1 review fixes

The exact review baseline was `34ed68ae7c8cea79c7e9c2fa371143325d45b8b1`.
With Git replacements disabled, it was exported to
`/private/tmp/vrai-temporal-r1.42ZjiiOT/red` for baseline controls. The
production corpus and binaries used the original pins above. The only
additional formal source at the review baseline was
`Surface/Check/ContractEnumeration.lean`, outside the Pipeline imports.
Round 1 retained the verified Lean artifact and the original private Cargo
target. The `prepare` recipe and its fresh-build path were unchanged.

Logs under `/private/tmp/vrai-temporal-r1.42ZjiiOT` record the separate
baseline and patched runs. `provenance.log` records tool versions and
SHA-256 pins for the command-line utilities. `red-seed.sha256` records the
baseline probe input hashes. On the exact review baseline, the same
`experimental-fixtures` recipe exited 0 with each of three independent seeds.
They removed an exported model, removed an observed translated alias, or
changed a label in the parsed request table. Each observation passed the
baseline runner without detection.

| Baseline log | Seed | Observed recipe exit |
|---|---|---:|
| `red-drop-model.log` | Omit `specs/internal_memory.spock two_procs` from the exporter data consumed by Lean | 0, with `54 lowered and translated models` |
| `red-drop-translation.log` | Omit `State::liveness_property` from the `live` model's successful census translations | 0, with `55 lowered and translated models` |
| `red-misclassify.log` | Label `State::respond_in_one` as `fairness_value` | 0, with `41 rejected requests across 33 models` |

The typed matrix probe checked the configuration plus the census and
`props` JSON emitted by the unseeded baseline run (`red-clean.log`).
It found all four crossed variants missing and exited 1
(`red-crossed-matrix.log`). The patched run observed both pairs and the
probe exited 0 (`green-crossed-matrix.log`).

Rerunning `experimental-controls` on the patched research returned 0 for
the suite. All nine mutated runs returned 1 for the expected reason. The
new controls check structured failure subjects and, for missing coverage,
exact missing identities. Excerpt from `controls.log`:

```text
drop-model: exit 1, corpus model identities: missing [('specs/internal_memory.spock', 'two_procs')], unexpected []
drop-translation: exit 1, ('specs/internal_memory.spock', 'live', 'translation dispositions'): missing ['State::liveness_property'], unexpected []
misclassify: exit 1, ('examples/lease_deadline.spock', 'one_change', 'State::respond_in_one', 'source family'): expected 'bounded_leads_to', got 'fairness_value'
drop-crossed-pairs: exit 1, Temporal call fixture model identities: missing [('specs/replicated_log.spock', 'effectively_false_a'), ('specs/replicated_log.spock', 'effectively_false_b')], unexpected []
controls exit=0
```

The unmutated `experimental-fixtures` run returned 0 with Python
optimization level 2. Excerpt from `fixtures.log`:

```text
corpus: 14 source files, 55 lowered and translated models, 5 translated requests, 41 rejected requests across 33 models
Temporal call fixture matrix: 5 requests with their source fairness
temporal_call_writes_under_execution_fairness/neighbor: State::convergence_if_only_writes, fairness 3, not a checked shape, states 3, props exit 1, translation translated
temporal_call_executions_under_write_fairness/neighbor: State::convergence_if_only_executions, fairness 6, not a checked shape, states 3, props exit 1, translation translated
fixtures: 23 pairs and 4 unwrapped controls
random-model boundary: 3 Rust refusals for the linear-time neighbors
fixtures exit=0
```

`check-older-once` also returned 0 on the reused private Rust target
(`once.log`). It reported `5 passed; 0 failed; 0 ignored; 0 measured;
0 filtered out` with the same SHA-256 test-binary pin.

## Round 2 recheck fixes

The exact recheck base `1efd27fecfa19eaf751472dfaaf3c482c2f868ab` was
exported with Git replacements disabled to
`/private/tmp/vrai-temporal-r2.mSA0vvju/red`. The recipes retained the
original production source and binary pins, private Cargo target, and
`PYTHONOPTIMIZE=2`. Round 2 logs and the utility SHA-256 manifest
`provenance.log` are under `/private/tmp/vrai-temporal-r2.mSA0vvju`.

On the separate base checkout, the external seed moved
`["liveness_property", null]` into `unsupported` and removed the alias from
`translated` in the real `trcensus` response for `specs/internal_memory.spock
live`. The recipe included the request in its five translations and
reported `null-refusal base recipe exit=0` (`red-null-refusal.log`).
The patched replay keeps successful translations and refusals as distinct
dispositions. It requires a string diagnostic for a refusal before comparing
the outcome with the inventory.

```text
null-refusal: exit 1, ('specs/internal_memory.spock', 'live', 'State::liveness_property', 'refusal diagnostic'): expected a string refusal diagnostic, got None
controls exit=0
corpus: 14 source files, 55 lowered and translated models, 5 translated requests, 41 rejected requests across 33 models
fixtures: 23 pairs and 4 unwrapped controls
fixtures exit=0
```

All ten seeds returned exit 1 with their expected structured subjects
(`controls.log`). The clean run passed (`fixtures.log`). It rendered the
same 50 fixture source SHA-256 hashes as the base
(`rendered-sources.log`). The unchanged `check-older-once` recipe exited
0 and reported five tests passed (`older-once.log`). The unchanged fresh
build in `prepare` has the initial-run evidence above.

## Round 3 recheck fixes

The exact recheck base `fbaba5679de4b820172b91a690a229d2cabcf395` was
exported with Git replacements disabled to
`/private/tmp/vrai-temporal-r3.lhZVCtRd/red`. The original artifact and
inventory SHA-256 pins, private Cargo target, and `PYTHONOPTIMIZE=2` still
apply. Logs and SHA-256 utility and seed manifests are under
`/private/tmp/vrai-temporal-r3.lhZVCtRd`.

Both the base and the fix ran `experimental-fixtures` against the real
exporter and Pipeline. The external seed either removed a case or variant
after configuration parsing or altered a row in the actual census
response. The corresponding `red-*.log` and `fixed-*.log` files cover
the following observed results:

| Seed | Base exit and observation | Fixed exit and structured failure |
|---|---|---|
| `drop-case` | 0, 22 pairs | 1, missing `possibly_next/neighbor` and `possibly_next/rejected` |
| `drop-unwrapped` | 0, 3 unwrapped controls | 1, missing `always_branch/unwrapped` |
| `unknown-key` | 0, accepted an extra model field | 1, unexpected `unknown_key` on `specs/internal_memory.spock live` |
| `unknown-ignored` | 0, accepted an unknown setting | 1, unknown ignored-setting value `unknown_setting` |
| `mixed-row` | 0, accepted a refusal field on a successful model | 1, unexpected `error` on the successful model row |

The fixed runner checks case and variant identities against independent
required sets. Its census decoder reads all rows, including the detailed
inventory and summary. It checks exact keys, types and pinned enums, and
converts each property's result into a disjoint translation disposition.
It also checks the shape and disposition of every exercised `props`
report. These checks cover the pinned detailed report contract for the
experimental runner.

```text
corpus: 14 source files, 55 lowered and translated models, 5 translated requests, 41 rejected requests across 33 models
fixtures: 23 pairs and 4 unwrapped controls
fixtures exit=0
controls exit=0
older-once exit=0
```

The control recipe checked 15 seeded failures. The unchanged older `once`
recipe reported `5 passed; 0 failed` using the pinned Rust binary.

The exact base exited 1 because its Justfile had no
`experimental-tree-sitter-scope` recipe (`red-tree-sitter-recipe.log`).
From this directory, the named recipe now reproduces the scope comparison:

```sh
just experimental-tree-sitter-scope
just experimental-tree-sitter-scope 1efd27fecfa19eaf751472dfaaf3c482c2f868ab
```

The clean comparison printed
`Tree-sitter scope: 8 raw templates, 0 scan candidates, 0 memo inputs, 0 branch filter hits`
and exited 0. The second command exercised the guard on the historical
raw `.spock` tree and exited 1. That tree is the scope control. The exact
round 3 base already had correct suffixes and lacked the recipe.

## Round 4 recheck fixes

The exact review base was `193b2ca174a896d7409550e8a579a747a5a32e14`.
It was exported with Git replacements disabled to
`/private/tmp/vrai-temporal-r4.GbCiAuGa/red`. The committed
[allow-list](expected) was registered from the clean run of
`experimental-fixtures` in that export, using the original corpus,
inventory SHA-256, AST exporter and Pipeline binary pins. See
`red-clean.log`, `register.log`, `expected.sha256`, and `provenance.log`
under `/private/tmp/vrai-temporal-r4.GbCiAuGa`.

The allow-list preserves every JSON field and its exact type and value.
The Rust export's `files` AST payload is pinned by SHA-256 of compact,
key-sorted JSON. The rest of each exporter row is stored directly, including
model declarations, lowering results, and the request inventory. The Lean
census and property report rows are stored directly, including all claim and
disposition fields, `ok`, checker exit status, and the exact presence and
value of `why`. The comparison requires the exact sequence of rows and
array entries. The fixture and corpus checks also reconcile model identities
across the Rust exporter, Lean inventory and census.

The same external seeds changed actual tool output after execution on each
revision. Their payloads matched byte for byte (`seed-comparison.log`).
These are the observed results from the `red-*.log` and `green-*.log` runs:

| Seed | Exact base exit | Patched exit and result |
|---|---:|---|
| Add `phantom` to declarations and requests only | 0 | 1, unexpected `once-neighbor.spock phantom` in Lean declarations |
| Mark `State::review_precedes_release` inline | 0 | 1, inline claim must use name and alias `property 1` |
| Delete `possibly_fair-neighbor.spock` blocker | 0 | 1, missing key `why` |
| Replace that blocker with `fairness not modelled` | 0 | 1, expected `machine closure not shown` |

The generic test runs `just experimental-mutations` under
`PYTHONOPTIMIZE=2`. It uses the replay's exact comparator for every row
deletion and duplication and for nested field value changes, removals, and
unknown keys. It flips Booleans and substitutes other enum values. The
mutations run in memory against the 288 committed records. The clean fixture
recipe separately exercises the actual exporter and Pipeline.

```text
corpus-export: 14 expected rows, 1757 mutants rejected
corpus-census: 70 expected rows, 6507 mutants rejected
fixtures-export: 50 expected rows, 2250 mutants rejected
fixtures-census: 101 expected rows, 4376 mutants rejected
fixtures-props: 50 expected rows, 1712 mutants rejected
random-neighbors: 3 expected rows, 75 mutants rejected
expected inventory: 16677 of 16677 mutants rejected
mutations exit=0
fixtures: 23 pairs and 4 unwrapped controls
fixtures exit=0
controls exit=0
once exit=0
```

The clean run matched the pinned 55 corpus models, 5 translated requests
and 41 refusals. The existing control recipe caught its 15 seeded changes.
The older `once` recipe passed all five tests on the pinned Rust artifact.

## Sol recheck #34

The exact implementation base was
`62efaba6110aa38e57cfa75515de5f1dd3203b90`. The merge base with
`origin/main` was `4fa98e78bc2a4c14d9b78d8ad7ccc82bb107d9fa` (local tracking
ref `6b481a91fdfd3896fa9fa6dab7cd55b85e7b3b14`). The two red runs used separate
detached baseline checkouts and the same pinned corpus and producer binaries
as the patched runs. Git replacements were disabled. The [input
pins](replay_inventory.py) are SHA-256 digests of 17 files read from that
base's Git objects. This covers 11 lane inputs and the six report streams.
The external corpus sources and translation-gaps ledger retain their
existing SHA-256 pins.

`just experimental-fixtures` ran both seeds. The first deleted only
`fairness_value.checker_neighbor` from the fixture configuration. The second
changed the returned `props` blocker for `possibly_fair-neighbor.spock` and
wrote the same changed value to the working report inventory immediately
after the real producer returned. Each seed produced identical changed bytes
on both revisions. The changed checker report left the verdict, exit status,
and fairness observations intact.

| Seed | Exact base | Patched replay |
|---|---|---|
| Missing checker expectation | Exit 0, `fixtures: 23 pairs and 4 unwrapped controls` | Exit 1 at input preflight, subject `["replay input SHA-256", "cases.json"]` |
| Matching edit to report and inventory | Exit 0, `fixtures: 23 pairs and 4 unwrapped controls` | Exit 1, `report.why: expected 'machine closure not shown', got 'fairness not modelled'` |

With the altered inventory already on disk at startup, the patched replay
also exited 1 at input preflight, naming `expected/fixtures-props.jsonl`.
`just experimental-controls` repeats the two #34 seeds in private lane
copies and checks the structured failure identities and the blocker field.
It exited 0 with all 17 controls rejected under `PYTHONOPTIMIZE=2`.

```text
corpus: 14 source files, 55 lowered and translated models, 5 translated requests, 41 rejected requests across 33 models
fixtures: 23 pairs and 4 unwrapped controls
random-model boundary: 3 Rust refusals for the linear-time neighbors
experimental-fixtures exit=0
expected inventory: 16677 of 16677 mutants rejected
experimental-mutations exit=0
```

See `/private/tmp/vrai-temporal-final.8uVrAQbk` for the `red-*.log` and
`green-*.log` logs, `fixtures.log`, `controls.log`, `mutations.log`, and
`provenance.log`. The principal versions and the SHA-256 pins for
`ast_dump`, `pipeline`, and Python match the initial run above. The observed
results establish input and report identity for this research replay. This
round changes no temporal semantics and reuses the verified artifacts.
The mutation boundary is recorded in [Known limits](README.md#known-limits).

## Scope of the observations

This is a replay of the affected files with the observed identities and
dispositions. It exercises typed lowering, translation diagnostics, and
checking on the small graphs. It estimates neither full-corpus coverage
outside the pinned inventory nor general translation soundness. The existing
Lean monitor theorem addresses its stated Boolean past fragment along
a behavior. It does not establish a Surface translation or Rust/Lean
equivalence.

## Applicable gates

This branch changes the opt-in research replay and its fixtures. Local acceptance
uses the experimental recipes and seeded controls above, plus independent
review. The [required Gate](../../.github/workflows/gate.yml#L210) still
invokes its Lean suite for a PR. No PR CI ran for this handoff.

The [Tree-sitter path filter](../../.github/workflows/gate.yml#L169) includes
`**/*.spock`. The [acceptance scan](../../spock/editors/tree-sitter-spock/scripts/acceptance.mjs)
selects files ending in `.spock`, and the
[memo key](../../ci/memo.py#L48) includes those paths even under `research/`.
The round 2 base had eight matching raw templates in both the scan candidates
and the actual memo inputs. The template-scope probe exited 1 on that base and
0 after the eight templates moved to `.spock.in`. Only the private rendered
fixtures use the `.spock` suffix now. This verifies input scope. The
Tree-sitter grammar job was not executed.

For the full research branch diff from merge base
`4fa98e78bc2a4c14d9b78d8ad7ccc82bb107d9fa`, the Gate path comparison reported:

```text
{"revision": "base", "changed_paths": 15, "filter_matches": {"tree-sitter": 8}}
{"revision": "candidate", "changed_paths": 15, "filter_matches": {}}
branch filter comparison exit=0
```

The fixed branch and the pre-research merge base produced the same Tree-sitter
memo key. `branch-tree-sitter.log` records that SHA-256 key, and
`red-tree-sitter-scope.log` and `green-tree-sitter-scope.log` record the
round 2 candidate input lists. The round 3 `experimental-tree-sitter-scope`
recipe reproduces the scope and memo comparison from Git objects. A round 2
delta against its immediate parent still sees the old `.spock` paths being
removed.

The earlier evidence grouped three production verification jobs under
Shortcuts. The fresh full Pipeline proof build and its axiom audit belong to
[`lean-full`](../../.github/workflows/lean-full.yml#L1), which triggers on
formal or build-configuration changes. The full differential runs in the
nightly or manually dispatched [`pipeline`](../../.github/workflows/pipeline.yml#L1)
workflow. Neither job is part of the required Gate. This research diff changes
none of their inputs, so those jobs were outside local acceptance. There is
no deferred applicable Pipeline check to link from F0019.

## Shortcuts and pending checks

- GitHub CLI could not reach the API to read live issues #137 and #248 or
  open PR reviews. The reconciliation is based on the pinned design, history,
  and executable evidence. A local fetch of main was denied access to the
  worktree's `FETCH_HEAD`. See `github.log`.
- Sol recheck #34 findings 1 and 2 are covered by the evidence above.
  Finding 3 remains a [known limit](README.md#known-limits) under the final
  round's advisor scope.
