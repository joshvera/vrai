# Temporal translation fixtures for #248

The experimental replay checks every model and temporal disposition in the
pinned inventory for the 14 affected source files. It covers 55 models and 46
temporal requests, including 5 successful translations and 41 refusals across
33 models. The
[request table](requests.tsv) records the source, effective model, qualified
property name, line where the request was made, and line where the property was
defined. A request inherited from a parent model keeps the parent's request
line. The table uses the following pinned inputs:

| Input | Git commit |
|---|---|
| Production corpus and initial red-control base | `64ef4b929c4ec0eb9732b8fbe6e985bbd4c406ab` |
| Round 1 red-control base | `34ed68ae7c8cea79c7e9c2fa371143325d45b8b1` |
| Round 2 red-control base | `1efd27fecfa19eaf751472dfaaf3c482c2f868ab` |
| Round 3 red-control base | `fbaba5679de4b820172b91a690a229d2cabcf395` |
| Round 4 red-control base | `193b2ca174a896d7409550e8a579a747a5a32e14` |
| Read-only translation inventory | `e6ce6c7faeff014f02c2628b48d97bfe4528c58a` |
| Independent review checklist | `a36a90a2b727ab1060b2dbfcbe4c88eb5f35b264` |

## First refusal per request

| Cause | Requests | Reproduction |
|---|---:|---|
| Past operators | 12 | `once` 5, `prev_distinct` 3, `historically` 2, `since` 2 |
| Branching operators | 9 | `possibly` 4, `inevitably` 2, `always_branch`, `possibly_fair` and `potentially_always` 1 each |
| Qualitative probability operators | 8 | `almost_surely` 4, `positively_all` 3, `positively_exists` 1 |
| Bounded syntax | 6 | `within` around `leads_to` 2, around `possibly` 2, around a conjunction of two `possibly` queries 1, and around `possibly_fair` 1 |
| Calls to named Temporal helpers | 5 | `convergence` 1, `convergence_if_only_writes` 2, `convergence_if_only_executions` 2 |
| Fairness requested as a property | 1 | `State::liveness` in `internal_memory.spock live` |
| Total | 41 | One row per effective request |

[Lean's `trTemp`](../../formal/Pipeline/Pipeline/Surface/Tr/Props.lean) names
the first unsupported single-segment operator in 29 cases. The remaining 12
share its generic "a temporal formula of another form" error. The replay
derives these families from the pinned parsed definitions and checks the totals.

- `within` stops before the body is translated. Unbounded `leads_to` translates.
  In the other four requests, removing the bound exposes a second refusal for
  either `possibly` or `possibly_fair`. The conjunction is supported over
  linear-time formulas. In Rust, bounded `leads_to` itself lowers to a branching
  formula. The unbounded control exercises a different requirement.
- A qualified call of a zero-argument Temporal helper reaches the generic
  fallback. Rust expands those calls. Explicitly inlining the helper bodies
  translates the five reduced requests with their implication, step predicates,
  quantified domains and original model fairness. All five inlined neighbors
  reach `pipeline props` and report `not a checked shape`.
- `internal_memory` asks for a `Fairness` value as a property, separately from
  the model's fairness. The sequence-valued property body reaches the generic
  fallback. The neighbor replaces the requested value with a Temporal formula
  under the same declared model fairness. The original model also requests
  `State::liveness_property`, which translated and was established in the
  inventory ledger.

Two further refusals sit behind an earlier operator. Removing `always_branch`
from `routes_exist` exposes `possibly`. The `possibly` refusal on
`two_ways_to_close` hides two `possibly_next` calls. An isolated `possibly_next`
fixture preserves that request name. These probes leave the corpus count
unchanged.

The pinned inventory has a further 24 requests with **successful translation**
and an unsupported Lean checking result. Nineteen hit constraints and five hit
shape. Those checker-only counts come from the pinned ledger. The reduced
helper fixtures demonstrate the shape boundary directly. Their original
corpus models retain their constraints. The fixtures use smaller, unconstrained
graphs to expose checker shape independently.

## Earlier `once` work

[Spock's past-time design](../../spock/docs/rfds/RFD0012-branching-and-bounded-properties.md#asking-about-the-past)
and [Rust product search](../../spock/crates/spock_engine/src/past/product.rs)
already use the full state and a path-local monitor. The product must retain
both values of the monitor when paths merge into the same user state.
[Spock F0009](../../spock/docs/rfds/F0009-past-properties-and-traces.md#idioms)
records the ghost-field encoding and the fork's trace-checking decision.
[F0019's earlier plan](../../docs/F0019-surface-semantics.md#closing-the-refusals-every-feature-spock-accepts-gets-a-lean-verdict-plan-dec-11)
calls for history fields on the Lean side. Its older handoff tracks that work
under [#137](https://github.com/vrai-lang/vrai/issues/137).

[`TypedTLA/Past.lean`](../../formal/TypedTLA/TypedTLA/Past.lean) already proves
`once_recurrence`, `pastMonitor_sound` and `pastMonitor_stutter_idempotent`.
For a closed state predicate `p`, the initial bit is `p(s₀)` and the update
is the old bit or `p(s′)`. These results characterize the monitor along a
behavior. The observed translator refusal is in the F0019 connection from the
source formula to a checked property. The 5 corpus requests share
`always(trigger ==> once(predicate))`, with no fairness. A later slice can
reuse the proved monitor and require the merged-path failure, a signed-path
success, and an initially true operand as acceptance cases. Keep the Rust
admission restrictions on fairness, constraints, view and symmetry and preserve
the existing initial/current-state semantics.

## Smallest #248 slice

Add experimental translation of named, nullary Temporal calls in
`trTemp`. Use the checked callable identity and the callee's definition
context when translating its body. Preserve the outer request name, existing
binder handling, the caller's model fairness, and fuel/recursion bounds.
Use all five explicit-inline neighbors as the translation acceptance controls.
Both variants of each pair request the same qualified property under the source
model's fairness declaration. The entries below report the two stages observed
on the reduced graphs, first for the helper call and then for its inline form.

| Source model | Qualified property | Scoped weak fairness (Lean instances / Rust binders) | Translation, call / inline | Checker, call / inline |
|---|---|---|---|---|
| `crdt.spock mc` | `State::convergence` | `gossip(n, o)` (9 / 1) | Refused / translated | `not modelled` / `not a checked shape` |
| `replicated_log.spock mc` | `State::convergence_if_only_writes` | `write_tx(n, tx)` (6 / 1) | Refused / translated | `not modelled` / `not a checked shape` |
| `replicated_log.spock exec_fair` | `State::convergence_if_only_executions` | `execute_tx(n)` (3 / 1) | Refused / translated | `not modelled` / `not a checked shape` |
| `replicated_log.spock effectively_false_a` | `State::convergence_if_only_writes` | `execute_tx(n)` (3 / 1) | Refused / translated | `not modelled` / `not a checked shape` |
| `replicated_log.spock effectively_false_b` | `State::convergence_if_only_executions` | `write_tx(n, tx)` (6 / 1) | Refused / translated | `not modelled` / `not a checked shape` |

This slice uses the existing `Temp` constructors. Success is one typed
translation result per request. Checker shapes,
fairness-valued properties, bounded formulas and monitors each have their own
acceptance conditions.

## Reproduce

Run this directory's `prepare` in a fresh private directory under
`/private/tmp`. It exports the exact base and inventory with Git replacements
disabled and builds Rust's `ast_dump` with Cargo 1.97 in that directory's single
target directory. Run `experimental-fixtures` and `experimental-controls` with
the same directory, the verified Lean pipeline executable and its expected
SHA-256. Run `check-older-once` to execute the existing exact-base Rust
past-product tests with the same target directory. See [evidence](evidence.md)
for the actual commands, pins and results.

The replay requires an exact match to the [committed report inventory](expected)
from the pinned tool run. The [SHA-256 allow-list](replay_inventory.py) binds
the case configuration, templates, request table, corpus source manifest, and
all six report streams. The replay verifies these files and loads the report
expectations before invoking Rust or Lean. It compares the output using that
snapshot throughout the run. The large Rust AST field is represented by the
SHA-256 of its compact, key-sorted JSON.
Run `just experimental-mutations` to exercise the replay comparator against
every expected row and nested field.

The tracked `.spock.in` templates contain placeholders. The fixture recipe
renders them as `.spock` files in its private run directory.
Run `just experimental-tree-sitter-scope` to compare the checkout's commit
with the pinned pre-research and pre-rename trees. Pass a Git revision to check
a particular commit.

Both fixture variants use the same qualified property name. The shared
templates keep their fairness declarations and domains fixed. That includes
the two weak fairness conditions on fair recovery, quantification over nine
CRDT gossip choices, the replicated log's write and execution fairness, and
internal memory's two processor choices. The experiment compares Rust's
unexpanded binder count and Lean's expanded count. Neither a matching count
nor a shared declaration establishes fairness preservation for arbitrary
models. The probability neighbors use nondeterministic choice with the same
outcomes. Rust refuses the ordinary linear-time property when the draw is
left random. The neighbor is a translation control, with no probability
equivalence claim. The other neighbors are also boundary probes. Only the
helper-call pairs use explicit expansion of the same formula.

The experiment requires 23 named fixture pairs and 4 named unwrapped probes
independently of the editable case definitions. It observes Rust lowering and
validates census rows and property dispositions from `pipeline trcensus` and
`pipeline props` against the pinned report schemas. Red controls modify the
inputs and observations checked by that path under `PYTHONOPTIMIZE=2`. The
existing Rust test uses the VM and machine-code backends. The experiment adds
no production semantics or public checks.

## Known limits

The generic mutation recipe starts at the normalized report rows. It mutates
the stored AST digest and exercises the exact comparator. Coverage before that
boundary remains limited to the existing replay and controls. The recipe does
not inject a raw nested AST change before hashing or remove a stream comparison
from the driver. The four round 4 production-path seeds used a separate local
harness.
