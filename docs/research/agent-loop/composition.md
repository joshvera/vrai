# Which results survive a change of model?

**Decided by Josh, 2026-12-12 (F0024 §3, draft at `582edc7`).** Use named
configurations, explicit observation projections and preservation obligations.
The mechanism below is proposed. At Vrai `93c7806` it gives a design argument
for Tally. No comparison run or Tally theorem is claimed.

When growing from `server` to `system`, ask whether **every system run has a
server explanation**. That direction can carry a server invariant into the
system. When shrinking, the same argument can carry a system witness to the
server. It cannot certify every server input from system tests.

Josh approves the model, projection, assumptions, bounds and required checks.
Freeze that contract before a repair. An agent may repair the implementation.
Reproduce the failure on the original from reset, replay on the fix and rerun the original
campaign and coverage gates. Keep both revisions and the evidence. If a trace
suggests a contract defect, submit the trace, proposed delta and impact report
separately. Expansion, shrinkage, changing a projection or weakening a check
requires Josh's approval. A green run after hiding the mismatch cannot close
the repair.

## What to reuse

Paths below start at [R](../../../spock/crates) for Rust, [P](../../../formal/Pipeline/Pipeline)
for Pipeline and [C](../../../formal/Composed/Composed) for Composed.

| Existing mechanism | Where it stops |
| --- | --- |
| [F0019](../../F0019-surface-semantics.md), `R/spock_types/src/lower.rs` (`resolve_model`, `lower_model`), `P/Surface/Tr/Model.lean` (`entriesOf`, `setting`) | Resolve `..base` and overrides first. A child's invariant list replaces the parent's list. A new `spec` can displace inherited init, next and fairness. Inheritance carries no simulation. |
| [F0014](../../F0014-effects-and-certificates.md) §1, `R/spock_types/src/lib.rs` (`models_in_entry`, `load_entry`), `effects/mod.rs` alongside it (`resolve`, `bindings`) | Reuse traits, `any Net` fields and `type Net = Fifo`. Expand `type Net = any Net` into separate instances. Binding a handler says nothing about substitutability. F0014's header retires the old §2 proof route. |
| `R/spock_types/src/lower/refine.rs` (`refinement`, `refined_init`, `refined_steps`, `refined_images`, `fairness_formula`), `P/Surface/Tr/Refine.lean` (`trSpec`, `trRefine`) | `refines = [s via f]` targets a spec. It has a state map, initial membership, next-or-equality, image error checks and target fairness. Two model names do not declare that spec or match action names and arguments. |
| `R/spock_ir/src/lib.rs` (`Model.view`), `R/spock_engine/src/compile.rs:438–441` (`compile`) | The IR declares states with equal views identical. The Rust search compiler rejects every model with a view (`unsupported("views")`). Report this reduction as unsupported, as F0023 §3 requires. |
| `R/spock_ir/src/lib.rs` (`Fairness.changes`, `Model::role`), `P/View.lean` (`View.Sound`) | A fairness view specifies which changes count. Roles distinguish logged inputs, logged system actions and hidden environment or internal actions. Pipeline's checker encoding requires injectivity on its domain. A driver projection can omit fields without authorizing a state merge. |
| [F0022](../../F0022-in-process-driving.md), `R/spock_engine/src/trace.rs` (`step_actions`, `Session::push`, `enabled_many`, `finish`, `state_matches`, `ops_match`, `unchecked`) | Partial observations and optional effect records filter possible paths, with hidden-step closure including at the end. A matching path explains that log. Trace acceptance alone gives no temporal verdict. |
| `R/spock_trace/src/drive.rs` (`Adapter`, `Drive::run`, `Applied`, `Failure::RefusedEnabled`), `R/spock/src/trace/drive.rs` (`run`, `Remote`) | Drive checks observed outcomes. A refusal with every candidate enabling fails strictly when there are no hidden actions. Otherwise a refusal is checked as a stutter. Unsupported inputs can be dropped by drive. Require zero unsupported for Tally. |

## Name the contract before comparing it

Reuse [F0023's claim keys](../../F0023-property-ledger.md). Keep the normalized
entry path, named instance with concrete bindings, claim kind and qualified
name. Bind evidence to the resolved source graph digest, effective definitions
(including property bodies), parameter domains, semantics and tool revisions.
Include the action alphabet, roles, guards, fairness instances and change views,
constraints, terminal/deadlock policy, observations and requested checks. Store
the two identities, direction and versioned maps with the comparison. Separately
bind empirical results to adapter, target binary, reset, schedule and coverage.
A name match after an edit is insufficient.

[The five models](https://github.com/joshvera/vrai-demo/blob/da4931ad03b810457f62f8916c62d5cfbbe9c7b9/model/sync.spock#L250-L280)
share `State::init` and `Store = Tally`. `protocol` selects `Lossy` and
`submissions`, and `server` inherits both. `fifo` replaces the network, next
and invariant list. `lossy` switches it back to `Lossy`, and `system` inherits
`lossy`. [DEMO.md](https://github.com/joshvera/vrai-demo/blob/da4931ad03b810457f62f8916c62d5cfbbe9c7b9/DEMO.md#L81-L90)
reports 16, 2,440 and 5,439 distinct states for server, FIFO and system.
Those are separate bounded searches. They establish no relation.

Illustrative resolved record, with provisional fields and abbreviated identities.
The comparison belongs outside the language. No new CLI is assumed.
Action and predicate names below omit the `State::` qualifier.

```yaml
entry: vrai-demo@da4931a/model/sync.spock
common:
  domains: {Device: [0, 1], Count: [0, 1, 2, 3], Update: [1, 2, 3]}
  arithmetic: checked-i64
  init: State::init
  assumptions: []
  constraints: []
  step_constraints: []
  deadlock: true
  terminal: null
  fairness: []
  hidden: []
  driver: {reset: per-seed, calls: serial, other_writers: false}
system:
  handlers: {Store: Tally, Net: Lossy}
  next: State::next
  inputs: [increment, send, retry, deliver, drop, refresh]
  observe: [store.counts, store.total, local, sent, ack, display, net.pending]
  invariants: [exact_tally, consistent_clients, display_never_falls]
server:
  handlers: {Store: Tally, Net: Lossy}
  next: State::submissions
  inputs: [submit]
  observe: [store.counts, store.total]
  invariants: [exact_tally]
compare:
  from: system
  to: server
  state: server_init_with_source_store_and_delivered
  events: {"deliver(d,c)": "submit(d,c)"}
  silent: [increment, send, retry, drop, refresh]
  common_observation: [store.counts, store.total]
  request: [successful_prefix_inclusion, pullback_exact_tally]
```

## What an arrow requires

Write `C → A` for a proposed inclusion from source to target. Fix the alphabet
and observation times first. For finite safety, every admitted C prefix must
have a **single consistent** admitted A prefix with the specified events and
observations. A sufficient forward simulation uses a relation `R(c,a)` or
`a = f(c)` and these checks.

1. Establish both sets of assumptions, including that the C environment
   implies the A premises used, under the parameter map. Evaluate all raw
   starts without error. Require a witness admitted by state constraints on
   each side. Relate **every** admitted C start to an admitted A start,
   including initial observations. A lucky seed or one matching pair fails
   to cover multiple starts.
2. Typecheck projections and evaluate them totally on their required domain.
   For every related pair require `pC(obsC(c)) = pA(obsA(a))`. Specify units,
   device order, collection semantics, missing fields and history explicitly.
   Require each claimed observable predicate to factor through that view or
   give a checked reconstruction from the observed prefix. A model predicate
   may instead use a richer state map. Keep the two claims separate.
3. From every reachable related pair, for **each** admitted C edge and outcome
   find a finite admitted A path with the mapped label, arguments and results,
   ending related again. Preserve all required intermediate observations.
   One target choice suffices per obligation. Picking a fresh unrelated
   target state at each line is unsound. Failure of a particular simulation
   need not refute trace inclusion under another relation.
4. A silent source step can match zero steps only if the same target still
   relates and the common observation is unchanged. A logged no-op still
   needs its event if retained. For split calls specify the commit point and
   relate intermediate phases, including aborts and interference. For one
   call matching several steps give the path and justify each invisible
   intermediate state. Infinite internal activity needs its own progress
   argument. A finite matching rule permits endless stuttering.
5. Disabled inputs give no successful edge. Keep refusals, errors and
   unsupported inputs distinct. For refusal traces require a matching
   disabled input and unchanged observation along the same path. To promise
   input availability require every enabled required A input to have an
   enabled C realization at related states, with all C outcomes matched.
   Equality of menus needs the converse too. Hiding an input in this
   comparison does not change its driver role.

### Admission and error boundaries

Use `P/Constrained.lean` (`InitC`, `NextC`, `inModel`, `InitOk`, `StepOk`,
`Quiet`, `SafeC`) and `R/spock_engine/src/search.rs` (`Search::initial`,
`find_initial`, `Look::look`, `expand_level`). State constraints filter starts
and successors. Step constraints follow successful successor admission.
Check mapped admission on A for each retained path, even when the two
constraint lists look identical. For example, a target bound `total ≤ 1`
excludes a legal delivery of 2. Its bounded invariant cannot cover that run.

Keep excluded starts and successors for invariant checks and changing raw
edges for step properties, including excluded ones. Recheck those obligations
directly or supply separate boundary simulations and predicate implications.
Deadlock uses raw successors before pruning, including self-loops, subject to
the terminal predicate. Lean requires defined step constraints on self-loops
where non-recording search can skip them. Record the difference.

Preserve the order of checked i64 operations (`R/spock_engine/src/rt.rs`,
`arith`). Evaluate `total + merged - old` as written. Reject overflow even
when reassociation would fit. Check errors across all branches, including
after a match, in mappings and on target images. Never turn errors into
disabled actions. Resource exhaustion leaves the check incomplete.

## Two comparisons on Tally

### System to server

Use the [domains and Tally.merge](https://github.com/joshvera/vrai-demo/blob/da4931ad03b810457f62f8916c62d5cfbbe9c7b9/model/sync.spock#L1-L40)
and [State and its actions](https://github.com/joshvera/vrai-demo/blob/da4931ad03b810457f62f8916c62d5cfbbe9c7b9/model/sync.spock#L107-L248).
The server still has a full State. Start with its zero arrays and empty set,
replace only `store` and `delivered` by the source values. This maps reset
to reset. `delivered` tracks maxima independently of the store, so the
server's `exact_tally` pulls back literally. Projecting only counts and total
would lose the independent comparison.

| Successful system step | Server match and reason |
| --- | --- |
| `increment(d)`, `send(d)`, `retry(d)`, `drop(d,c)` | Empty path. Only local, sent or pending data change. |
| `refresh(d)` | Empty path for this projection. It reads the store and updates display and peak. A log retaining GET events needs a different mapping. |
| `deliver(d,c)` | Pending membership enables removal. Choose that same `d,c` in `submissions` and take `submit(d,c)`. Update is a subset of Count. Both call `record` and `Tally.merge`. Network removal, ack, peak and display do not affect the image. |

**Breaking example, missing ack.** From reset increment A, send 1, increment
A, send 2, deliver 2, deliver 1. The mapped events are `submit(A,2)` then
`submit(A,1)`. The last merge computes `2 + 2 - 2 = 2`. Counts stay
`[2,0]`, total stays 2, delivered stays `[2,0]`. The last submission is
visible even though its state stutters. A client recording the request's 1
instead of the response's 2 violates `ack[A] = delivered[A]` in
`consistent_clients`. With ack hidden the correct and faulty observations
agree at every step. This mutant is a proposed test.
Conversely `submit(A,0)` is legal immediately and can never be a delivery.
Server submission traces strictly contain the mapped successful event traces.

[DRIVER.md](https://github.com/joshvera/vrai-demo/blob/da4931ad03b810457f62f8916c62d5cfbbe9c7b9/DRIVER.md#L43-L84)
and [Swift Adapter.observation and apply](https://github.com/joshvera/vrai-demo/blob/da4931ad03b810457f62f8916c62d5cfbbe9c7b9/Drive/Sources/TallyDrive/Adapter.swift#L60-L116)
use the last actual reset, submit or refresh body for `store`. Local operations
retain it. Read both clients and sorted pending pairs, omitting `delivered`
and `peak`. Require every promised field at reset and after each input.
Compare typed values and outcomes against compatible model paths. A refresh
that reveals drift fails the store stutter check. Between reads a server could
return 2 yet persist 1. Independent readback would require a separately
approved probe, ordering and isolation assumptions. Even a matching GET
samples API state and cannot certify durable storage.

### FIFO to lossy, and back?

For successful model actions with arguments, identical bounds and reset, no
extra writers, constraints or fairness, keep all other fields and map the
[global queue to its set of pairs](https://github.com/joshvera/vrai-demo/blob/da4931ad03b810457f62f8916c62d5cfbbe9c7b9/model/sync.spock#L42-L105).
Inductively each pending count is at most its device's sent count and pairs
are unique. Initially empty, send inserts a strictly higher count, retry
requires absence, and removal preserves both facts. Thus removing the head
removes exactly one set member. Membership guards agree, every FIFO receipt
is allowed by Lossy, and FIFO has no successful loss. The other updates
agree edge by edge. This gives FIFO → lossy for that view. With duplicates,
popping one copy could leave membership true while set deletion makes it false.

* The reverse fails after sending 1 and dropping it, or delivering 2 first
  in the stale example even with drops forbidden. Restrict lossy runs to
  no losses and oldest-first delivery using enqueue history, and the queue
  can be reconstructed inductively. The set alone cannot recover order.
* FIFO can refuse a non-head pending delivery that Lossy enables. The forward
  inclusion therefore fails for logs retaining those refusals. It also gives
  no equality of available inputs.
* Erase **all** events and collapse consecutive equal stores. Then the finite
  store histories coincide even with server. Each change raises one device's
  maximum. Realize any such sequence in FIFO by incrementing that device to
  the new value, sending once and immediately delivering, leaving no backlog.
  The two forward inclusions give the other direction. This construction
  loses step counts, stale calls and all client guarantees.

**Breaking example, progress.** Neither demo network declares fairness.
Consider the extra contract that each delivery instance (device, count) is
weakly fair on full state changes. Weak fairness requires service under
continuous enablement, strong fairness under recurrent enablement
([`Enabled`, `WeakFair`, `StrongFair`](../../../formal/TypedTLA/TypedTLA/Temporal.lean)
count only nonstuttering steps). In FIFO, every enqueued pair eventually gets
delivered. Its finitely many predecessors drain by induction because each
head remains enabled until removed. Without fairness, refresh forever can
starve the head. Under loss, after sending A's 1 repeat drop, retry forever.
Delivery is enabled intermittently, so even weakly fair delivery and retry
allow ack to stay zero. This defeats eventual acknowledgement. Strong
fairness of that delivery rules out this cycle but cannot force a retry
after a final drop. Progress needs explicit service assumptions.

## Decide per claim

In the table, C → A has the stated prefix simulation. P and Q are predicates
on the indicated states or histories. Today's checks concern their own inputs.
The test column proposes discriminators for a comparison tool.

| Claim | Additional obligation and direction | Executable today | Test | Unsupported inference |
| --- | --- | --- | --- | --- |
| Universal safety | A satisfies P and P(a) implies Q(c) on related pairs, hence C satisfies Q. For prefix safety require the same implication on matched prefixes, including silent steps. | `R/spock_engine/src/lib.rs` `check` per model, `P/Constrained.lean` `verifyCK` for SafeC | Stale ack | Entire SafeC or client correctness from server safety |
| Reachability | Reachable c gives reachable related a. Excluding a region in A excludes its preimage in C. | `P/Constrained.lean` `isTraceCB`, `isTraceC_reachable` | Submit zero | Every A state or path has a C preimage |
| Existential | A C witness for Q maps to an A witness for P if Q(c) implies P(a). For infinite witnesses require a matching infinite run with required fairness. To go back lift the particular witness or prove reverse coverage. | `Session::behavior` for one matching finite log | Loss witness has no FIFO lift | Abstract counterexample automatically reproduces |
| Deadlock | To transfer deadlock freedom from A to C, each reachable nonterminal raw deadlock in C must imply one in related A. | `expand_level`, `Quiet` | Only successor pruned versus no successor | Stutter closure preserves enabledness |
| Fairness | Fair C run implies fair A image, per target instance, strength and change view. Check admitted starts and fair extension of every finite prefix for a machine-closed claim. | `P/RefineVerify.lean` `verifyRefineK` for supported mappings | Starve FIFO head | Same action spelling suffices |
| Universal liveness | Match each fair C run to a fair A run and pull A's formula back to imply C's. Justify stutter invariance for reindexing or prove exact timing and divergence conditions. | `P/FxLive.lean` `verifyFxPropsK` for its fragment | Drop and retry cycle | Finite matches establish eventual delivery |
| Quantitative upper bound | For corresponding intervals prove costC ≤ k × costA + b with k ≥ 0, including hidden work. An A bound B then gives kB + b on C. Lower bounds need the opposite comparison. | Separate search counts and `DriveReport` samples | Insert arbitrary refreshes | A step bound, latency, probability or state count transfers unchanged |

### Proof boundary

* [F0013](../../F0013-composed-semantics.md), `C/Act.lean` `toTransition`
  and `C/System.lean` `Spec.next`, `ErrFree`, `Deadlocked` separate successful
  steps, errors and deadlock. In [TypedTLA](../../../formal/TypedTLA/TypedTLA/Refinement.lean),
  `RefinementMapping` requires all steps. `refinement_preserves_reachable`,
  `refinement_safety`, `refinement_temporal` and `RefinementMapping.comp`
  supply state transfer, fair pullback and composition once instantiated.
  Use an invariant for the queue argument (`C/LentilTLA.lean`
  `spec_refines_inv`). Its `wf_refine` and `sf_refine` need abstract enabledness
  to imply concrete enabledness and concrete nonstuttering action steps to
  map to corresponding nonstuttering steps. Lossy non-head delivery fails
  the first premise.
* Both transfer theorems in `P/FxLive.lean` require the modeled behavior,
  handler conformance, a compatible view (`Sees`), `Served` relative to model
  capability and **`FxFair F`**. The fairness actions must be well formed
  (`F.fwfB = true`, `P/FxModel.lean`) and satisfy `F.subst.FairSub`. At every
  reachable state of the substituted model, **every** fairness-action step
  must be a `next` step. Machine closure alone is insufficient. If a fairness
  action offers 0 → 1 and 0 → 2 but `next` permits only 0 → 1, a fair
  continuation through 1 cannot justify the edge to 2.
  `FxRefines.transfers_fair` takes `FxRefines F A f` (`P/FxVerify.lean`) and
  `FxFair F` as separate premises. `FxProps.transfers` takes `FxProps F`,
  which packages model well-formedness, `FxFair F`, guardedness and satisfaction
  of the lifted properties on every fair behavior of `F.subst`. Sampling
  cannot establish these universal hypotheses.
* `P/Refine.lean` `ClosedRefines` combines source safety, machine closure
  and fair refinement. `P/RefineVerify.lean` `verifyRefineK_sound` and
  `verifyRefineK_imagesOk` cover successful checks. `P/Surface/Verify.lean`
  `ElabRefines` requires plain models and `ImagesOk`. A target property
  still needs its own evidence.
* In `P/Constrained.lean`, `ConstrainedRefines` uses `RefinesC` with
  **unconstrained target**. `ConstrainedRefines.nonvacuous` additionally
  needs `∃ s, M.InitC s`. SafeC alone allows every raw start to be filtered.
  `Fair.onC` restricts fairness steps, while `Model.EngineBehavior` uses
  unconstrained enabledness. `engineBehavior_fairC` goes from engine-fair
  to constrained-fair only. `P/ProofCert.lean` `LiveCertC.constrainedRefines`
  uses simulation, sub-action and exit evidence. `RefCertC.simOut` needs
  extra all-successor premises. `P/Surface/Verify.lean` `ElabRefinesC`
  requires that extra `SimOut` and a plain target. For constrained A prove
  admission and target fairness separately or remain unsupported.

## Proposed scope report

Example for an approved server baseline and a **proposed** growth. Assume a
bounded server invariant result is on file. No new run is implied.

```text
server → system (edit)     system → server (required simulation)
retained     server exact_tally, bounded at original identity only
pending      system exact_tally, missing simulation and pullback check
invalidated  reuse of server input coverage and reset evidence for system
new          consistent_clients, display_never_falls, system deadlock check
environment  arbitrary submit replaced by pending-only delivery, loss and retry
fairness     none → none, no progress claim
observations add local, sent, ack, display, net.pending
still hidden delivered, peak
no evidence  independent server readback or persistence
rerun        system model checks, directed comparison, six-action drive,
             stale sequence from reset, approved seed suite and field gates
approval     required before adopting the new scope
```

On shrink mark the client claims **out of scope**, list the five lost fields
and stale-ack detection, and require direct server input coverage, including
zero and duplicates. Preserve old failures under their original identities.
For each row include old/new keys and digests, evidence kind (theorem with
hypotheses, bounded with domain and completion, or empirical with schedules),
dependencies, changed assumptions, witness or missing premise and rerun
command. Only carry a theorem through proved premises. A completed finite
comparison can at most support a conclusion within the checked domain.
Replaying projected samples gives empirical evidence for those samples.
A failed obligation blocks reuse. Distinguish a refuted claim from
a missing proof, an unsupported request and an interrupted search.

## Smallest implementation sequence

1. Resolve the existing models and record both contracts. Keep the first
   PR to one opt-in offline comparison, `system → server`, with the fixed
   typed map above. Use a pinned demo fixture and existing lowering.
   No general mapping language or changes to ordinary search.
2. In that PR enumerate both finite graphs to closure with full typed
   state equality. Add a dedicated collector using `R/spock_engine/src/vm.rs`
   `Vm::run`, `Emitted` and the argument conventions of `args_of` in
   `R/spock_engine/src/trace.rs`. Keep self-loops, labels, arguments and
   every successor. Decode typed values before comparing across VM heaps.
   Check both start sets, then for each source state check its image,
   observations, predicate implication and every edge against the exact
   mapped target edge or specified equality. Record counts, bounds, map
   version and a shortest failing prefix with both endpoints. Require
   separate model verdicts. Report bounded evidence only. Refuse unsupported
   maps, reductions, constraints, fairness, hidden closure, split actions
   and non-finite domains. Abort incomplete enumeration without a pass.
   Add the FIFO map next, with the uniqueness invariant checked explicitly.
3. Later instantiate the state theorems on the actual elaborated inputs,
   proving initialization, reachable invariants, checked evaluation, image
   safety and property transport. Connect resolved names and projections
   to those terms. Label and refusal preservation, multi-step matching,
   constrained targets and driver fidelity need additional arguments.
   A kernel theorem about terms requires a separate link to the executed
   binary and observation adapter.

**First PR acceptance.** In separate clean checkouts pin the positive demo
and each negative control. Use the same comparator and record limits,
SHAs, mutant diffs, commands, exit status and first mismatching prefix.
Require the intended assertion to fail on each mutant and pass on the
original. A parser error, missing fixture or timeout proves nothing.

* Accept the original, including stale delivery as a labelled self-loop on
  the server. In a separate target fixture disable only submissions below
  the retained count. After 2, submitting 2 still reaches the right state
  but cannot match delivery of 1. Require a missing `submit(A,1)` edge
  on that prefix. An endpoint-only comparison would pass.
* In a source variant make drop change the store. Detect the silent-edge
  violation even if another server step could explain the new value. Use
  the delivery body for drop so the endpoint still satisfies invariants. Add
  a second unmatched initial state and separately an extra bad successor
  alongside a good one. Reject each even when the first candidate matches.
* Exercise empty initialization, missing observation paths, a later branch
  overflowing i64 after a match, and a forced exploration limit. Expect a
  start failure, projection error, arithmetic error and incomplete result
  respectively. A constrained or fair variant must report unsupported.
  Once constraints are supported, distinguish no raw starts from all
  starts filtered and reject a target that prunes a mapped step.

Josh still decides which future contracts require refusal preservation,
independent readback, service guarantees or quantitative budgets, and which
claims require proof before reuse. Default to reporting gaps.

## Shortcuts

Keep F0024's composition shortcut open through implementation and its
acceptance evidence, including the negative controls. This note supplies
design only. No additional shortcut is proposed.
