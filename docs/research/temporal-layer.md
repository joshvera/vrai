# Temporal properties across the Spock pipeline

Use one contract for source, Typed TLA and the exported intermediate
representation (IR). Prove preservation of fair traces once. Check ranks for
positive results and replay loops for violations. Keep search untrusted.

## 1. Which semantics and which checker?

Adopt [`Temp.Holds`][holds] on total, unconstrained models. Use linear
temporal logic without the next-time operator. Every fair infinite path
from an admitted start must satisfy the formula. Paths take `next` steps
or stutter anywhere. The [engine][engine] adds no implicit weak fairness
of `next`.

* Retire [`verifyLeadsIR_sound`][oldIR] from this design. Its conclusion
  uses [`LeadsTo`][legacy], which, like `Stab`, assumes `WF(next)` and
  ignores declared fairness. Even plain models go through `Temp.Holds`.
  With no fairness an enabled move can wait forever.
* Run Pipeline's [`exitB`][exit] on submitted ranks. [`LGraph.check_iff`][rank]
  proves existence of passing ranks for Cert's closed graphs exactly when
  they have no fair bad path. Pipeline has no such completeness bridge for
  `exitB`. [PR #24][pr24] converted [flat ranks to lexicographic ranks][flat]
  and added [chunked LiveOracle checks][chunk] with recombination.
* Reserve a generalized Büchi product for formulas left after proved
  decompositions. As in [Rust][engine], combine the graph with a monitor
  for the negation. Prove monitor equivalence including stutters. A reachable
  fair loop meeting every acceptance set refutes the goal. Success needs
  full product coverage and exclusion of all such cycles.

The [ledger][ledger] describes `0e5269a3`. Across 106 models, 110 of 151
temporal requests translated and 41 were refused. Of 113 under declared
fairness, 105 translated. The [CLI census][census] established 55.

| Static classification of the 110 [translated occurrences][inventory] | Count |
|---|---:|
| Direct [`Temp.shape`][shape] match | 70 |
| Additional matches after [`Temp.goals`][goals] splits conjunctions and universal binders | 30 |
| Unmatched even after splitting | 10 |

These are syntax counts from matching source bodies against [`trTemp`][tr]
and the shape rules, assuming binder domains evaluate. Direct matches
comprise 35 `ev`, 24 `leads`, six `invFrom`, four `stab` and one `inf`.

| CLI outcome | Ten misses by file and property |
|---|---|
| Shape (5) | `sensor_trace.starts_empty`, `real_time_hour_clock.error_temporal`, `coffee_can.termination_hypothesis` (`hundred_beans`), `sync_termination_detection.quiescence`, `nbacg_guer01.termination_ltl` |
| Slow (3) | `coffee_can.termination_hypothesis` (`thousand_beans`, `three_thousand_beans`), `bcast_folklore.reliable_chan` |
| Constraints (2) | `async_termination_detection.quiescence`, `huang.safe` |

Try [`reliable_chan`][channel] for the product. It nests an existential
under `always`. A bare initial predicate needs only a start check.

## 2. From a request to a path (#248 and #249)

Extend the [independent source judgment][fragment] with a temporal profile.
Resolve inheritance, names, signatures, binder domains and step placement.
Bound expanded bodies and derive fuel. Prove [translation][full] yields
typed formulas from validity without property errors or ignored fairness.
Index requests by model, declaration and occurrence, retaining duplicates.
Link split goals to that identity and account for siblings on refusal.
Keep bounded, past, branching and probabilistic operators outside this profile.

Expand [fairness][fair] per binder assignment. Keep strength, action,
arguments and view. A fairness property stays a goal. A step counts when
`A(s,t) ∧ v(s) ≠ v(t)`, with full state as the default view. Enabled means
some such successor exists, even off path. Taken tests the actual pair.
Weak fairness requires infinitely many takes if continuously enabled from
some point. Strong fairness requires them if enabled infinitely often.
Block [`changes:`][views] until both tests respect the projection.

At source, [count every emitted successor][emitted] before pruning, even
a return of the current state. Implicit temporal stutters do not count.
After an error-free expansion with no emissions, [deadlock checking][deadlock]
requires a true `terminal` predicate. With `deadlock = false` skip that check.
Neither setting removes moves, ends time or waives fairness.

**Dependency.** #249 needs general safety correspondence. The [named IR
proof][named] covers a demo family. Extend the independent [source
evaluator][source]. At each boundary match starts and steps both ways,
retaining order, multiplicity, errors and constraint decisions before
projection. Preserve state equality, binder values, enabledness and takes.

In the first milestone, prove equivalent satisfaction at matching suffixes
by induction over **all [`Temp` constructors][temp]**, parameterized by
agreement of the formula's state and step atoms. Handle both [step polarities][polarity]
through negation and implication. Stutters satisfy boxed steps and cannot
witness diamond steps. Refuse unguarded steps. The first source instances
use only state atoms. Later cases supply their own atom proofs.

* For success, represent **every fair source path** in IR.
* For a violation, lift **the reported fair IR path** to a legal fair source
  path falsifying the same request. Prove full-state loop closure or an
  infinite lift.

Start in lockstep. Later reductions need [guarded stutter invariance][stutter]
and separate [fair simulation][obs] with progress for each counting action.

## 3. What #273 must check

Bind [one invocation][capture] to source, imports, graph, settings, bounds,
binaries, cache inputs, Rust IR, request identities, raw verdict, JSON and
exit status. Keep `expect` separate. Parsing, export and execution remain
trusted. The [current cover][cover] excludes fairness, properties and terminals.

**Validate the actual export.** [`liftModel`][lift] and [`modelEq`][eq]
cover safety including terminal and step checks, but omit fairness and
temporal properties. Factor out the `Init` and `Next` equalities proved
inside `safeC_iff`. Its conclusion exposes only safety equivalence.
[`AgreeV`][agree] relates outcome membership, so prove order and multiplicity
separately. [`LowersFair`][generated] is a premise for a particular context.
Its generated-program proof cannot certify a Rust export.

Extend the lift and comparison with strictly decoded [`model.fair`][json]
and [property trees][trees]. Malformed fairness can decode as empty.
Check raw entries before expansion, then match each instance, strength,
action body, arguments and optional view. Lift state and step functions
under their actual binder environments. Prove label agreement with the
IR evaluator. Reject a missing condition or a changed predicate even when
the capture hashes have been recomputed.

**Check totality before using labels.** If evaluating `p` fails,
[`Temp.Sat`][sat] can satisfy `¬p`. [`succs`][legacy] drops error flags.
Guard defaults as in Cert's [`World.total`][total]. Check initialization
and every state in the cover or replayed lasso. Require successful successor
enumeration, domains, arguments, predicates, full fairness expansions and
views of all their outcomes, including off-path successors.
An error beside a valid branch blocks reuse.

* **Success.** Check safety, a nonempty start set, coverage of all starts,
  successor closure and [machine closure][verify] (every legal prefix has
  a fair continuation). For each liveness goal derive [`Goal.exit`][goal].
  Apply `exitB_sound` to checked regions, depths and rank vectors on the
  validated typed model. Check safety goals directly. Missing evidence or
  a failed rank leaves the claim open.
* **Violation.** Replay the stem from a start and a nonempty cycle including
  its closing edge via [`fairLassoB_iff`][lasso]. Skip the extra
  `WF(next)` test in `refuteLeads`. An untaken condition must be disabled
  somewhere on the cycle for weak fairness, everywhere for strong. Check
  formula failure separately. [A fair violation stands][priority] even if
  another prefix has no fair continuation.

**Open for 19 constrained requests.** [`EngineBehavior`][constraints] prunes
edges but tests enabledness before pruning. [`MachineClosedC`][pruned] uses
pruned enabledness, so its sub-action shortcut cannot justify success.
Require a checked path to a fair cycle from every reachable state. Prove
that appending it extends any prefix under engine labels. Adapt rank and
replay checks to admitted edges too.

For [alternating bit][ab], even a full queue permits a fair continuation.
Drain both queues using loss. Resend if unacknowledged, otherwise send
a fresh value. Receive it, send the acknowledgment and receive that.
Repeat fresh rounds. Each queue needs one slot. Both receives and ack
sends recur, and resend is disabled after each round. This establishes
closure on paper. The response and general Lean bridge remain open.

## 4. First milestone and the next case

Target **two requests** in [`tide_ferry.spock`][ferry]. The single-`Int`
[family][int] contributes zero in scope. Generalize to finite nullary tags,
one field, guarded receiver calls, conditional updates, ordered choice,
terminal tests and inherited settings. Prove response for total state
predicates. Seed `¬Q` at every `P ∧ ¬Q` for `leads_to(P,Q)`, or at initial
`¬Q` states for `eventually(Q)`. A violation stays in `¬Q` from a seed.

Require the same theorem on both captured exports, from parsed validity
through typed actions and IR to the named source result. Discharge all
local premises, including safety correspondence. The inventory's safety
comparisons and one established verdict cannot substitute.

* In `recurring_windows`, avoiding Across forces infinitely many turns by
  weak fairness. Infinitely many Open states then force a sail by strong fairness.
  Check [ranks][tags] `Open ↦ [2]`, `Closed ↦ [2,1]`. The outer class
  uses strong `sail`, the inner one weak `turn`. Across permits fair stuttering.
* In `windows_missed`, replay `Closed → Open → Closed` forever. Weak
  `sail` permits this because it is disabled at Closed. Reject that loop
  under strong fairness and reject the strong-case ranks here.

**Extensibility test.** Add two new test models using the ferry declarations.
Both set `init = State::init`, `terminal = State::across`,
`fairness = [weakly_fair(State::turn)]` and `properties = [State::turn_progress]`.
Define `turn_progress() -> Temporal` with the body
`always(eventually(|s: State, t: State| s.phase == t.phase || t.phase == Open))`.

* `turn_only` sets `next = State::turn`. Weak fairness forces infinitely
  many turns from Closed to Open, so the property holds.
* `turn_or_sail` sets `next = State::next`. Replay Closed → Open → Across,
  then stutter forever. Both actions are disabled at Across. Counting
  stutters as takes hides the violation.

Prove step-atom agreement through IR and instantiate the existing induction.
Use `inf` as in [`always_tick`][tick] to exclude counting edges from the
bad suffix.

Compare this addition with the same case on the pre-milestone base.
Score one obligation per fresh proof across six claims, regardless of
lemma count. They are request retention, atom agreement, the two fair-path
directions, rank soundness and lasso characterization. Require a lower
score, reuse of both path proofs and no edits to existing code or proofs.

[holds]: ../../formal/Pipeline/Pipeline/Props.lean#L74
[sat]: ../../formal/Pipeline/Pipeline/Props.lean#L55
[engine]: ../../spock/crates/spock_engine/src/live.rs#L1
[legacy]: ../../formal/Pipeline/Pipeline/Live.lean#L363
[oldIR]: ../../formal/Pipeline/Pipeline/IR/Live.lean#L144
[exit]: ../../formal/Pipeline/Pipeline/Props.lean#L313
[rank]: ../../formal/Cert/Cert/Live.lean#L938
[pr24]: https://github.com/vrai-lang/vrai/pull/24
[flat]: ../../formal/Cert/Cert/Flat.lean#L29
[chunk]: ../../formal/Cert/Cert/LiveChunk.lean#L31
[ledger]: scope-ledger.md
[census]: ../../research/translation-gaps/README.md
[inventory]: ../../research/translation-gaps/inventory.jsonl
[shape]: ../../formal/Pipeline/Pipeline/Props.lean#L98
[goals]: ../../formal/Pipeline/Pipeline/Props.lean#L131
[tr]: ../../formal/Pipeline/Pipeline/Surface/Tr/Props.lean#L44
[channel]: ../../spock/specs/bcast_folklore.spock#L133
[fragment]: ../../formal/Pipeline/Pipeline/Surface/Tr/Fragment.lean#L351
[full]: ../../formal/Pipeline/Pipeline/Surface/Tr/Full.lean#L150
[fair]: ../../formal/Pipeline/Pipeline/Surface/Tr/Model.lean#L143
[views]: fairness-views.md
[emitted]: ../../spock/crates/spock_engine/src/search.rs#L3847
[deadlock]: ../../spock/crates/spock_engine/src/search.rs#L3918
[named]: ../../formal/Pipeline/Pipeline/Surface/Tr/Preservation/ScalarIRNamed.lean#L63
[source]: ../../formal/Pipeline/Pipeline/Surface/Tr/Preservation/Source.lean
[temp]: ../../formal/Pipeline/Pipeline/Temp.lean#L18
[polarity]: ../../spock/crates/spock_engine/src/live.rs#L715
[stutter]: ../../formal/Pipeline/Pipeline/FxLive.lean#L236
[obs]: ../../formal/Cert/Cert/ObsFair.lean#L252
[capture]: ../../formal/experimental/scalar/README.md
[cover]: ../../formal/experimental/invocation/Proof.lean#L120
[lift]: ../../formal/Pipeline/Pipeline/Lowering/Verdict.lean#L78
[eq]: ../../formal/Pipeline/Pipeline/Lowering/Transfer.lean#L64
[agree]: ../../formal/Pipeline/Pipeline/Lowering/SimS.lean#L61
[generated]: ../../formal/Pipeline/Pipeline/IR/Model.lean#L211
[json]: ../../formal/SpockIR/SpockIR/Json.lean#L274
[trees]: ../../formal/Pipeline/Pipeline/Surface/Diff.lean#L232
[total]: ../../formal/Cert/Cert/Spock.lean#L226
[verify]: ../../formal/Pipeline/Pipeline/Surface/Verify.lean#L518
[goal]: ../../formal/Pipeline/Pipeline/Props.lean#L416
[lasso]: ../../formal/Pipeline/Pipeline/LiveRefute.lean#L78
[priority]: ../../spock/crates/spock_engine/src/search.rs#L1887
[ferry]: ../../spock/examples/tide_ferry.spock
[int]: ../../spock/specs/fair_recovery.spock
[tags]: ../../formal/Pipeline/Pipeline/Refine.lean#L132
[tick]: ../../spock/specs/hour_clock.spock#L30
[constraints]: ../../formal/Pipeline/Pipeline/Constrained.lean#L623
[pruned]: ../../formal/Pipeline/Pipeline/Constrained.lean#L505
[ab]: ../../spock/specs/alternating_bit.spock#L95
