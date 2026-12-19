# F0027 History cover goals

Draft for [#419](https://github.com/vrai-lang/vrai/issues/419), through M4.
Ghost carriers and the `covers` setting require the `experimental-ghost-carriers` Cargo feature,
which `experimental-history-goals` enables. It admits no other upstream syntax; `experimental-upstream` is a
separate comparison flag (`crates/spock_types/tests/admission.rs`).
The experimental history family requires the `experimental-history-goals`
Cargo feature and explicit opt-in with `--experimental-history-goals` and `--cover history`. Ordinary
cover families, case IDs and models without `covers` keep their behavior.

## What a witness means

A goal is a zero-argument `spec fn g(&self) -> Bool` on an effect or its
bound handler. It reads only the handler's ghost state. Pass observations
such as the newest term through operations. Freeze the goals before any
known-answer run. They name no inputs, nodes, messages or orderings.

For `#f: any I`, the goal holds at state s when `g(s.#f)` holds. For
`#f: Map<K, any I>`, some present key k must satisfy `g(s.#f[k])`. Record
the witnessing key at that stage. A model selects an ordered ladder with
`covers = [I::g1, I::g2, ...]`. The order guides search. Each predicate
describes a state of the monitor.

Search breadth-first from init for the first stage. Retain up to K distinct
satisfying states in deterministic search order, each with its own prefix.
Search the next stage from those seeds. Stop budgets at level boundaries
and report the seeds tried, depths and actual distinct counts. Worker count
must not change seed selection. Join each segment to its own seed's prefix,
dropping observation stutters. Only the first stage promises a globally
shortest witness.

By default, take the first K hits. With the experimental engine option
`SeedSelection::ByDepth`, take the first hit at each of the first K satisfying
depths of the current stage. Fill any spare slots with the earliest remaining
hits. Return the selection in breadth-first order, including the original
shortest hit. This can keep a delayed reply in flight when the earliest
hits all lack one. It can also discard a useful sibling. Budgets, projection
counts and the terminal stage's first-K rule stay the same. A seeded miss
under either policy says nothing about global reachability.

A final witness starts at init, follows real transitions of the bound model
and ends where the final predicate holds. Erasing ghost state and operations
must yield a behavior of the uninstrumented model, with every case input
taken. This is a proof obligation. Following [F0009](../spock/docs/rfds/F0009-past-properties-and-traces.md),
the monitor extends the state product. It must neither disable a real step
nor introduce a new observable step. Check non-interference, including total
monitor updates, and compare the sets of projected reachable states on small
fixtures. A small Lean projection module is planned for M7.

## Strictness

| Situation | Required result |
| --- | --- |
| Goal true initially | Zero-input witness. A satisfying seed adds zero steps. |
| Next stage misses its budget | Report `budget_exhausted` and the seeds tried. |
| Seeded search finishes without a hit | Still `budget_exhausted`. Only complete unseeded search can establish `unreachable` within the model's constraints. |
| Goal undefined at a state | Treat it as unmet there, as with `Builtin::Defined`. |
| Non-ghost or unbound carrier, invalid signature or predicate outside the interface or handler | Lowering error. |
| Direct read of non-ghost workload state | Lowering error. Supply the observation through an op. |
| Symmetry | Refuse with `Unsupported::Symmetry` initially. |
| Step constraints | Support them on every real step, including across stage boundaries. |
| History requested without `covers` | Explicit empty inventory. Validation requiring a target fails. |
| Goal confirmed on replay, oracle clean | Report `reached_clean`. Only an oracle violation is a finding. |

For raft-rs, check prefix conformance, implementation-side goal confirmation
and the `read_commit` oracle separately. Target a stale answer, leaving the
commit-floor comparison to the oracle. Use unique contexts as the primary
fixed-path control and keep `control_r01_green`. Fresh context substitution
can deliberately diverge at reuse. Record the divergence and evaluate the
implementation's observations and oracle independently.

## M0 flat baseline

[The toy](../spock/specs/history_read_index.spock) uses plain fields and
observation stutters so today's action cover can measure the gap. The
isolated leader still serves term 1 while another leader commits in term 2.
Coalescing a new read with a pending ticket lets an old echo release it.
The ladder is pending, stale pending, stale reuse, stale reuse answered.
Early witnesses may lack an echo that can still arrive, so retaining only
one seed risks losing the useful prefix.

`just history-flat` runs [the engine test](../spock/crates/spock_engine/tests/history.rs).
At a 500-distinct limit it requires a budget stop with the first three
probes reached and the final one missing. A complete control on the same
model must find the final probe after 12 real inputs, excluding init and
the observation step. A same-budget ladder comparison belongs to M3.

[Hosted run at `e72331d7`](https://github.com/vrai-lang/vrai/actions/runs/49812561423/job/153473185887)
passed one test. The 500 limit stopped at a level boundary with 523
distinct states and coverage through depth 10. The 25,000 limit allowed
completion at 10,872 distinct states and depth 34, with a shortest
12-input witness.

The real `seek_stale_read` result remains **unsettled**. The [original
60M job](https://github.com/joshvera/conformance-testbed/actions/runs/49782285261/job/153369879256)
lost runner communication. [Testbed PR 52](https://github.com/joshvera/conformance-testbed/pull/52)
reports budget stops at [3M](https://github.com/joshvera/conformance-testbed/actions/runs/49796849523)
and [30M](https://github.com/joshvera/conformance-testbed/actions/runs/49801276214)
and exit 143 on a [later 60M run](https://github.com/joshvera/conformance-testbed/actions/runs/49796844392).
None establishes unreachability.

## Ghost carriers (M1)

- **GC1** A scalar or keyed ghost handler may observe workload data and
  return values to ghost fields or other ghost operations. Propagate taint
  through tuples, aliases and chains. Reject flows to real calls, guards,
  branches, choice domains and observable fields.
- **GC2** Keep opacity and linearity checks. Require deterministic, structurally
  total monitor actions, including constructors. This excludes nested action
  binds and blocking guards. Expression evaluation can still report errors.
- **GC3** Ghost calls execute without committing or entering trace `ops`.
  A real call in the same step must still commit and appear in the trace.
  Reject a handler or interface shared across ghost and real carriers while
  operation marks are per action. Run `just history-carriers` for these
  controls and the existing effect corpus.

## M2 surface and IR

- **HG1** Resolve each `I::g` in declaration order against the selected
  model, including inherited settings with a new binding. Accept a borrowed
  `spec fn g(&self) -> Bool` on the effect or its bound handler. Keep the
  qualified name, source span, concrete function ID and state field index.
  A keyed field selects the handler in the map value. The ladder searches present keys.
- **HG2** Require one ghost carrier for the interface in the state. Reject
  missing bindings, real carriers and ambiguous references to multiple fields.
  A key selects a handler within a field and cannot disambiguate fields.
  The IR validator checks the ghost field, carrier shape and predicate types.
  Lowering checks the spec marker and borrow before erasing them.
- **HG3** Absent and empty ladders serialize without a `covers` member.
  `just history-goals-test` checks these rules and pins the cache fixture's
  program digest from c96e9ae6. Build identity remains a separate cache input.

M2 records metadata only. It adds no search mode, witness claim or CLI option.

## Experimental search and case replay (M3 and M4)

The ladder keeps full states for deduplication. `projected_distinct` counts
states after recursive ghost erasure. `--history-seeds` limits the number of
distinct witnesses retained per stage (default 8). Each stage receives its
own `--history-stage-max-distinct` budget, falling back to the model's
`--max-distinct`. The model and ordinary families keep their original
budget. Random walks cannot run the ladder.

The JSON report lists stages in declaration order under `coverage.history`.
`history_searches` counts stage searches separately. A history ID includes
the model, family, qualified predicate, canonical body, carrier and one-based
stage number. The first witness for each reached stage becomes a case.
Its inputs are real transitions with `expect: taken`. Each entry in
`stages` identifies the goal, its ID, the number of inputs consumed
(`input_index`), the segment depth and the witnessing key when applicable.

Case replay checks every hit on the same execution. Two goals may hold
before any input or after the same input. A successful model replay says
nothing about an implementation's oracle. A successful check exits 0,
a stage budget miss exits 20 and a conflicting case exits 21. Existing
cases are preserved on conflict.

The hosted checks use `just history-ladder`, `just history-cases` and
`just history-cli` for projection, ordinary-family compatibility, CLI
validation and replay.

## M0 ghost carrier spike

At `4f12c5fa`, a local `spock_types::load` probe used
[ok_keyed_ok1](../spock/crates/spock_types/tests/typed_cases/ok_keyed_ok1.spock)
with `logs` renamed to `#logs`. The unchanged control loaded in both builds.
Default lowering rejects even the declaration (`unsupported ghost fields`).
With `experimental-ghost-carriers`, initialization and a step updating only
`n` load. Calling `self.#logs[k].append(self.n)` fails in
`lower/ghost.rs` at `Step::Bind` with “action call argument cannot depend
on a ghost `#field`”. Adding a subsequent `require` instead hits “require
after an operation” earlier.

Keep the ghost carrier. This spans several checks, but a separate annotated
effect would still need the same exclusions and taint tracking. A bounded
first implementation can reject mixed ghost and real uses of one interface
until it can distinguish them at every call site.

- Gate the declaration narrowly. Permit a proven ghost receiver and taint
  the entire bound result through aliases and destructuring. Forbid leaks
  into control flow, choices, real operations and observable writes.
- Preserve opacity and linearity. Exclude ghost calls from source commits
  in `effects/walk.rs`, `check_step_lin` and `opaque_effect_binds` in
  `lower/traits.rs`, and the later commit scan in `lower.rs`. Account for
  both resolved operations and `trait_effects`. Action IDs alone cannot
  distinguish two carriers sharing a handler.
- Keep ghost-only calls executable without public `Action.op` marks after
  typed checks and before SROA. This avoids inlined commit points, runtime
  commit checks and `OpPush`/`OpPop` in `compile.rs`. No ghost ops should
  reach traces, cases or drivers. Test real commits and trace contents
  alongside ghost calls before relying on this design.
