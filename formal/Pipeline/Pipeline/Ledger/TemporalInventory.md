# Temporal requests left in the F0023 translation backlog

At `0628767029a3af0f3288552207af23d4deeb4760`, 33 of the 264 accepted
[model rows][ledger] have `properties` in `ignored`. Joining those keys to
**all** effective [temporal requests][requests] gives 42 requests, 41 with
translator refusals. The other one is a sibling on `internal_memory.live`.
The counts include inherited settings and expected violations. They exclude
generated refinement obligations. This inventory describes the ordinary
Spock 0.18 explicit check after base search succeeds, not a new run of 33
searches or a claim that each property passes.

## Ranked by applicability to universal safety

1. **9 models, 12 requests.** A bad finite prefix suffices. Use one history
   bit per past subformula and keep the user state in the product key.
2. **2 models, 2 requests.** A response deadline fails at a finite path of
   changes or a non-goal dead end. This uses Spock's progress paths and
   requires checking enabledness. Infinite arbitrary stuttering would give
   a different interpretation.
3. **11 models, 13 requests.** Other branching queries need a witness,
   information about alternative futures, a fair suffix or an unbounded
   path. Even a bounded existential is not universal trace safety.
4. **6 models, 7 requests.** Linear liveness and fairness require reasoning
   about infinite behavior.
5. **5 models, 8 requests.** Qualitative probabilities require reasoning
   about schedulers and random outcomes.

The table uses paths relative to `spock/`. Every name has owner `State::`.
Each row takes the route indicated in the last column. Ranks 3–5 stay
outside this experimental safety translation.

| Source | Effective model | Property | Shape | Route |
| --- | --- | --- | --- | --- |
| examples/signed_release | reviewed_release | review_precedes_release | always(published ⇒ once(reviewed)) | past |
| examples/signed_release | unsigned_release | review_precedes_release | always(published ⇒ once(reviewed)) | past |
| specs/shipping_history | signed_orders | signed_before_shipping | always(shipped ⇒ once(signed)) | past |
| specs/shipping_history | missing_signoff | signed_before_shipping | always(shipped ⇒ once(signed)) | past |
| specs/history_idioms | clean_native | p_once | always(shipped ⇒ once(signed)) | past |
| specs/history_idioms | clean_native | p_hist | always(cancelled ⇒ historically(not_ready)) | past |
| specs/history_idioms | clean_native | p_since | always(shipped ⇒ since(not_open, signed)) | past |
| specs/history_idioms | clean_native | p_pd | always(held ⇒ prev_distinct(not_held)) | past |
| specs/history_idioms | revise_ready_native | p_hist | always(cancelled ⇒ historically(not_ready)) | past |
| specs/history_idioms | skip_native | p_since | always(shipped ⇒ since(not_open, signed)) | past |
| specs/history_idioms | ship_held_native | p_pd | always(held ⇒ prev_distinct(not_held)) | past |
| specs/history_idioms | unhold_ship_native | p_pd | always(held ⇒ prev_distinct(not_held)) | past |
| examples/lease_deadline | one_change | respond_in_one | within(1) leads_to(requested, released) | deadline |
| examples/lease_deadline | two_changes | respond_in_time | within(2) leads_to(requested, released) | deadline |
| examples/snapshot_order | both_orders_reachable | both_orders | within(2) (possibly(captured_first) ∧ possibly(published_first)) | branch |
| examples/reset_cause | same_open_reader | two_ways_to_close | possibly(listening ∧ possibly_next(completed) ∧ possibly_next(withdrew)) | branch |
| examples/recovery_routes | every_site_recoverable | routes_exist | always_branch(possibly(serving)) | branch |
| examples/recovery_routes | can_wait_forever | can_wait | potentially_always(offline) | branch |
| examples/recovery_routes | recovery_not_inevitable | must_recover | inevitably(serving) | branch |
| specs/recovery_choices | recoverable | both_exits | always(pending ⇒ possibly(settled) ∧ possibly(cancelled)) | branch |
| specs/recovery_choices | recoverable | can_settle_in_one | within(1) possibly(settled) | branch |
| specs/recovery_choices | no_rollback | both_exits | always(pending ⇒ possibly(settled) ∧ possibly(cancelled)) | branch |
| specs/recovery_choices | no_rollback | can_settle_in_one | within(1) possibly(settled) | branch |
| specs/recovery_choices | may_retry_forever | must_settle | inevitably(settled) | branch |
| specs/fair_recovery | ordinary | can_park | possibly(parked) | branch |
| specs/fair_recovery | fair | fair_repair | within(1) possibly_fair(repaired) | fair branch |
| specs/fair_recovery | unfair_parking | fair_park | possibly_fair(parked) | fair branch |
| specs/internal_memory | live | liveness_property | all processors, leads_to(busy, ready) | live |
| specs/internal_memory | live | liveness | weak fairness of do and rsp per processor, as a formula | live |
| specs/crdt | mc | convergence | eventually(always(gossips)) ⇒ always(eventually(in_sync)) | live |
| specs/replicated_log | mc | convergence_if_only_writes | every node and transaction eventually always writes or stutters ⇒ always(eventually(executed_all)) | live |
| specs/replicated_log | effectively_false_a | convergence_if_only_writes | same quantified writes implication | live |
| specs/replicated_log | exec_fair | convergence_if_only_executions | every node eventually always executes or stutters ⇒ always(eventually(executed_all)) | live |
| specs/replicated_log | effectively_false_b | convergence_if_only_executions | same quantified execution implication | live |
| examples/retry_delivery | fair_coin | delivery_guaranteed | almost_surely(eventually(arrived)) | probability |
| examples/retry_delivery | scheduler_can_refuse | delivery_guaranteed | almost_surely(eventually(arrived)) | probability |
| specs/retrying_delivery | retry | arrives | almost_surely(eventually(delivered)) | probability |
| specs/retrying_delivery | retry | has_a_chance | positively_all(eventually(delivered)) | probability |
| specs/retrying_delivery | may_lose | has_a_chance | positively_all(eventually(delivered)) | probability |
| specs/retrying_delivery | may_lose | arrives | almost_surely(eventually(delivered)) | probability |
| specs/retrying_delivery | may_park | can_arrive | positively_exists(eventually(delivered)) | probability |
| specs/retrying_delivery | may_park | has_a_chance | positively_all(eventually(delivered)) | probability |

## Dispatch in the vendored engine

[Classification][class] separates past, branching and probability from
initial, invariant, step and liveness parts. [Search][dispatch] runs graph
checks after exploration. No row is a plain state invariant or step
predicate. None is discharged by SMT's [temporal safety extraction][smt].
A proof of the model's other invariants does not earn temporal credit.

* **past** uses [product safety][product] over the full reachable graph,
  evaluating [monitor recurrences][bits] on initialization and each edge,
  including stutters. [Settings][settings] rule out constraints, fairness,
  symmetry and views. The [product limit][product] is separate from the
  base exploration budget.
* **deadline** [lowers][deadline] to unbounded AG(trigger ⇒ AF≤k goal).
  [Universal predecessor ranks][ranks] count changes. A dead end outside
  the goal never receives a finite rank. Only the response has a deadline.
* **branch** uses [graph labeling][ranks] and [initial checks][branch],
  including existential reachability and universal or existential path
  operators. **fair branch** also requires a [fair continuation][fair]
  from the target, even when reaching it has a deadline.
* **live** uses [linear liveness search][live] after [named expansion][calls]
  or [fairness conversion][fairness]. The [existing comparison][requests]
  blocks the constrained CRDT and four conditional log searches. That is a
  comparison policy, distinct from the engine's [refusals][settings].
  It already reports `liveness_property` as established. The other request
  on that model still prevents full translation.
* **probability** [replays choices][prob] as a Markov decision process
  and checks qualitative reachability. Treating each random successor as
  adversarial loses the probability semantics.

[ledger]: ../../../../research/translation-gaps/inventory.jsonl
[requests]: ../../../../ci/props_expected.txt
[class]: ../../../../spock/crates/spock_engine/src/properties.rs#L351-L407
[dispatch]: ../../../../spock/crates/spock_engine/src/search.rs#L1958-L1967
[settings]: ../../../../spock/crates/spock_engine/src/properties.rs#L177-L202
[product]: ../../../../spock/crates/spock_engine/src/past/product.rs#L28-L80
[bits]: ../../../../spock/crates/spock_engine/src/past.rs#L161-L199
[deadline]: ../../../../spock/crates/spock_types/src/lower.rs#L8152-L8161
[ranks]: ../../../../spock/crates/spock_engine/src/branch.rs#L160-L242
[branch]: ../../../../spock/crates/spock_engine/src/branch.rs#L262-L289
[fair]: ../../../../spock/crates/spock_engine/src/branch.rs#L143-L157
[live]: ../../../../spock/crates/spock_engine/src/search.rs#L2744-L2786
[calls]: ../../../../spock/crates/spock_types/src/lower.rs#L8173-L8204
[fairness]: ../../../../spock/crates/spock_types/src/lower.rs#L8339-L8344
[prob]: ../../../../spock/crates/spock_engine/src/search/probability_check.rs#L19-L51
[smt]: ../../../../spock/crates/spock_smt/src/encode.rs#L1653-L1739

## Experimental Lean check

[TemporalRequests](TemporalRequests.lean) reads the effective property list
alongside the existing translation. It keeps the order, duplicates and
refusals. It recognizes the five shapes in ranks 1 and 2 on unrestricted
graphs. A batch requires a nonempty list and success for every request.
The original translation and ignored keys are unchanged.

[TemporalSafety](TemporalSafety.lean) proves equivalence to indexed past
formulas or bounded response on progress paths. [TemporalCover](TemporalCover.lean)
checks initial nodes, every successor and stuttering. [TemporalCheck](TemporalCheck.lean)
also requires defined initial, step and atom evaluation. The proposal depth
limits discovery only. An incomplete cover earns no credit. The theorem
`read_sound` relates success to the recognized source shapes interpreted
through the existing state predicate translation. It does not establish
general source translation correctness, equivalence to the Rust binary or
whole-model safety.

[Kernel controls](TemporalControls.lean) pair good and broken examples for
each shape. [Replay](TemporalReplay.lean) takes the 14 complete source graphs
from the table, including model siblings. Eight checks succeed on five
models. Six have a bad node in a closed, evaluable product, matching the
recorded violations on `unsigned_release`, `missing_signoff`, `skip_native`,
`revise_ready_native`, `ship_held_native` and `one_change`. The remaining
28 requests stay outside this check, including the already translated
liveness sibling. A negative checker result alone is never a counterexample.
