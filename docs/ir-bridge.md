# The effects theorems, on what Spock emits

## Purpose

The theorems of `formal/Composed` (driver theorem, substitution, commit, contract soundness,
conservativity) are about Lean terms: a `Prog`, a `Handler`, an `EModel`. A Spock model reaches
Lean as IR (`formal/SpockIR`), where the front end has already lowered each operation to a
`bind` of the handler's action on the carrier field. This document maps each headline theorem
to its corollary about an IR model, with the hypotheses the corollary asks and how each is
discharged. The Lean is in `formal/Discipline/Discipline/Bridge*.lean`; the `discipline`
workflow builds it and checks its axioms.

`docs/discipline.md` covers the layer below: translating one IR action to a source term and
proving the term means the action (`Discipline.faithful`). The bridge composes that, per
action, into a model.

## The construction

`EModel.ofIR L c fuel labels` (`Bridge.lean`) is the model with effects of an IR model. `L` is
the layout (program, carrier field `L.cf`, handler actions), `c`/`fuel` the evaluator context,
and a label is an action id with its arguments other than the state.

* Data state: the IR state with the placeholder `P` in the carrier field. Handler state: the
  carrier. `split L.cf s = (plug L.cf s P, t)` and `join` are inverse on states with a carrier
  (`join_split`).
* Action of label `l`: `translate L l.1` if `labelB L l` holds (the discipline checker accepts
  the term with reads, `disciplineRB`; the action is not `init`; the call is well-formed), run on the frame of the data
  state; a label the check refuses has no run. Nothing in the definition mentions the IR's
  denotation: the action is the translator's output.
* The IR side is the denotation alone: `IRInit`, `IRStep c fuel l s s'` (a good run of
  `SpockIR.actionProg`), `IRErrs`, `IRBehavior` (`Init ∧ □[∃ l ∈ labels. Step l]`).
* Both sides are stated within a guard `G` (`BridgeGuard.lean`: a Boolean predicate of initial
  states and one of steps): `IRBehaviorG`, `IRReachG`, `SafeG`, and the bound model `irSpecG`.
  `IRBehavior`, `IRReach`, `Safe` are these at `Guard.top`, which keeps everything, and the
  guard of a model's constraints is `conGuard` (Constraints, below).

## Hypotheses on the IR model

Two, both decided by Boolean checkers with soundness proofs (`BridgeCheck.lean`):

| Hypothesis | Meaning | Checker |
|---|---|---|
| `Emitted L c fuel labels t₀` | `c.prog = L.prog`; operations and handler actions pair (`OpsPair`); every label passes `labelB`; every initial state carries the handle `t₀` | `emittedB`, `emitted_of_check` |
| `SafeG c fuel labels G` (`Safe` at `Guard.top`, `SafeC` at `conGuard`) | no label has a failing run from a state the IR reaches by steps the guard keeps | `invariantGB` on a listed set of states closed under `init` and the labels' steps that the guard keeps, `safe_of_check` |

`Safe` is needed because `Discipline.faithful` is stated where the IR action cannot fail; a
failing run of the term is a failing run of the IR action (`ir_errs_of_ofIR`), not conversely.
`invariantGB` needs a finite closed set; for a model with infinitely many states within its
guard `SafeG` is a proof obligation.

**The labels are a parameter, and `labels = []` meets both hypotheses**: every statement is
then about a model with no step. A statement says something of a Spock model when its labels
cover the model's steps. The one label for which that needs no argument is `next`
(`[(L.prog.model.next, [])]`): `IRBehavior` over it is the model's `Init ∧ □[Next]`
(`irBehavior_next_iff`). Prefer the `next` statements. A finer label set (one label per
action and argument, as a harness logs them) has a hand-listed argument domain, and nothing
here proves that those labels' steps are exactly the steps of `next`.

`fuel` is the evaluator's depth bound. The engine and the certificates use `maxDepth`, and so
do the token ring instance and the corpus check.

## Theorems

Driver-side hypotheses (`HSim`, `FSim`, `Total`, `Reflects`, `ESimW`) are those of the original
theorems and are obligations on the driver, not on the IR model. "About the IR" says whether
the conclusion names the IR denotation (`IRStep`, `IRBehavior`, `IRErrs`) or only the model
with effects the translator builds.

| Theorem (`formal/Composed`) | IR corollary | About the IR | Asked of the IR model | Asked of the driver |
|---|---|---|---|---|
| (bridge) | `ofIR_step_iff`: a step of the bound action from `split s` is `IRStep` | yes | `c.prog = L.prog`, `OpsPair`, `labelB l`, `s` has a carrier, no failing run at `s` | none (handler is the IR's `hd`) |
| (bridge) | `ofIR_behaviour_iff`, `ofIR_behaviour_checked`: behaviours of `irSpec` = `split` of `IRBehavior` | yes | `Emitted`, `Safe` (or the two checks) | none |
| (bridge) | `ofIR_errFree` | yes | `Emitted`, `Safe` | none |
| (bridge, within a guard) | `ofIR_behaviourG_iff`, `ofIR_behaviourC_iff`, `ofIR_behaviourC_checked`: behaviours of `irSpecG` = `split` of `IRBehaviorG`; `ofIR_errFree` at a state reached within the guard | yes | `Emitted`, `SafeG` (or the checks) | none |
| `EModel.behaviour_subst`, up to the bound | `ir_within_prefix`, `ir_behaviour_subst_within`, `ir_behaviour_subst_data` (Constraints) | yes | `Emitted`, `SafeG` | `HSim`, initial handler states related to `t₀`; the prefix is within the guard |
| `Prog.attempts_sim`, `Prog.acheck_exact`, up to the bound | `ir_linesG`, `ir_attempts_pathG`, `ir_explains_pathG`, `ir_acheck_soundG`: a path within the guard, or `LeavesAt` | yes | `Emitted`, `SafeG`, start or frontier reached within the guard | as the unguarded rows |
| `Source.source_handle`, `Source.source_fail` | `irConservative_handle`: successors of the IR action = good outcomes of `Prog.handle` on the translated term; a failing run of the handled term is a failing run of the IR action (`ir_fail_of_handle`, one direction) | yes | `c.prog = L.prog`, `OpsPair`; per label and state as `ofIR_step_iff` | none |
| `Prog.driver_commitR` | `ir_driver_commitR`: as below, or every operation of the prefix is a read | yes | `c.prog = L.prog`, `OpsPair`, carrier at `s`, no failing run at `s` | `HSim R h₁ hd`, `Total h₁`, `h₁` without loops |
| `Prog.driver_commit` | `ir_driver_commit` | yes | as above, and the label passes the strict check (`strictB`: a read counts as an operation) | as above |
| `Prog.attempts_sim` | `ir_attempts_path`: the lines of an execution are a path of `IRStep`s | yes | `Emitted`, `Safe`, lines' labels in `labels` | `HSim`, `FSim keep R Eq h₁` |
| `Prog.acheck_exact` | `ir_acheck_sound`: an end the validator's answer allows is reached by an `IRLine` path of the log's lines from a state of the frontier; a live end is `split` of the path's end. `ir_not_rejected_path`: a log that is not rejected is an IR path | yes | `Emitted`, `Safe`, frontier = `split` of reachable states, lines' labels in `labels` | none (no driver) |
| `Prog.checkLines_sound`, `Prog.verdict_exact` | `ir_checkLines_sound`, `ir_verdict_sound`: the same for logs of lines. `ir_lines_complete`, `ir_verdict_complete`: an IR path is accepted on the log with its actions, its observations and the operations its terms perform | yes | `Emitted`; soundness also `Safe` | none |
| `Prog.acheck_attempts`, `acheck_answers_id` | `ir_attempts_answered`: the validator answers, does not reject, allows the driver's end | **no**: about the model with effects; holds for any `c` | none | `HSim`, `FSim` |
| `Prog.safeF_iff_never_rejected` | `ir_safeF_iff_never_rejected` | **no**: as above | none | none |
| (the two rows above, read on the IR) | `ir_safeF_path`, `ir_never_rejected_path`: under either side of the iff, the lines of every execution of the driver are an `IRLine` path from a state of the frontier | yes | `Emitted`, `Safe`, frontier of reachable states, lines' labels in `labels` | none beyond the side assumed |
| `EModel.behaviour_subst` | `ir_behaviour_subst`, `ir_obs_subst` | yes | `Emitted`, `Safe` | `HSim`, initial handler states related to `t₀` |
| `EModel.errFree_subst` | `ir_errFree_subst`: no action of the workload over the driver fails on any of its behaviours | conclusion is about the driver; uses `Safe` of the IR | `Emitted`, `Safe` | `HSim`, `ESimW` |
| `EModel.fair_subst` | `ir_fair_subst`: fairness read on `IRStep`; `ofIR_fair` for the model's own handler | yes | `Emitted`, `Safe`, fair labels in `labels` | `HSim`, `Reflects` per fair label, an invariant of the behaviour |
| `Prog.soundness` | `ir_soundness`: a `wlp` postcondition holds of every `IRStep` successor | yes | `c.prog = L.prog`, `OpsPair`, `labelB l`, carrier at `s` | none; `Refines hd sp` for the contract |

The shape hypotheses of the originals (`Committed`, `NoLoop`, `Listed`, `Searchable`) are not
hypotheses here: they hold of every `EModel.ofIR` (`committedR_irAct`, `noLoop_irAct`,
`listed_irAct`, `searchable_ofIR`), because the translator emits no loop and `labelB` decided
the commit rule with reads; `Committed` itself holds of a label that passes `strictB`
(`committed_irAct`).

### What "never rejected" says of the IR

`ir_attempts_answered` and `ir_safeF_iff_never_rejected` are `Prog.acheck_attempts` and
`Prog.safeF_iff_never_rejected_id` at `searchable_ofIR`. They have no hypothesis tying `c` to
`L` and no `IRStep` in the conclusion: they are true of whatever the translator outputs. The
statement about the IR is `BridgeValidator.lean`: with `Emitted` and `Safe`, **a log the
validator does not reject is a path of the IR model** (`ir_acheck_sound`,
`ir_not_rejected_path`), so a driver none of whose logs is rejected writes only IR paths
(`ir_never_rejected_path`; `ir_safeF_path` from the other side of the iff).

The iff itself is not restated as an equivalence with a statement on `IRStep` alone, because
none holds. `IRLine` has no operations (the IR denotation has no log), so two logs that differ
only in operations have one IR reading and the validator may reject one. A partial line is a
prefix of a run of the term, and the IR denotation has no prefixes. What holds in the converse
direction is `ir_lines_complete`: an IR path is accepted on the log that carries the
operations its terms perform.

## Constraints

A model may bound its search with `constraints` (`fn(self) -> Bool`) and `step_constraints`
(`fn(self, next: State) -> Bool`). The bridge of the sections above ignores them; this section
gives them a meaning and restates the bridge within it. The unconstrained statements are the
case without constraints (`conGuard_top`).

### What the engine does

Read from `spock/crates/spock_engine` at this commit; the engine follows TLC's `CONSTRAINT`
and `ACTION_CONSTRAINT` (`spock/docs/rfds/RFD0001-spock-language.md:601-605`).

* **A step is in the model** when its successor holds the state constraints and the step holds
  the step constraints: `constrained_in`, `src/search.rs:314-326`. The state constraints are
  evaluated first, and the step constraints only if they hold (`&&`, also at
  `src/search.rs:3121-3124`).
* **A successor is checked whether or not the constraints keep it, and stored only if they
  do**: `Work::look`, `src/search.rs:3118-3139`. An excluded successor has its types, the
  invariants and the step properties of the step into it checked (`:3125-3132`), and is not
  inserted in the seen set, so it is never expanded. A kept successor is inserted (`:3133-3139`).
  "Reached, checked, not counted or explored": `tests/constraints.rs:1-5`, and the tests
  `a_state_outside_the_constraints_is_checked_but_not_counted`,
  `a_step_outside_the_step_constraints_has_its_successor_checked`.
* **A step constraint excludes the step, not the state.** The successor of an excluded step is
  not stored through that step; if a kept step reaches it, it is stored then.
* **Initial states are treated the same way** with the state constraints: an initial state that
  fails one is checked and not stored (`src/search.rs:2861-2872`; test
  `an_initial_state_outside_the_constraints_is_checked`). Step constraints do not apply to
  initial states.
* **Evaluation order and errors**: the constraints of a list run in order and the first that
  answers `false` ends the list; an error of a constraint that runs is an error of the search
  (`failing_among`, `src/search.rs:343-359`, the `?`). A step predicate reads the state and its
  successor (`[Src::Cur, Src::Next]`, `src/compile.rs:457-458`).
* Deadlock is judged before the constraints (`tests/constraints.rs:133`). A goal is looked for
  only at expanded states while invariants are also checked at excluded ones
  (`spock/docs/review-findings.md` row 50, RFD0016).
* `spock walk` and `reach` refuse a model with constraints (`src/search.rs:2293`, `:2387`;
  `src/walk.rs:16-17`: "a replay of the inputs outside the search can't tell which steps the
  constraints allow"). `spock_trace` has no reference to constraints.

So the engine expands exactly the states reached from an initial state that holds the state
constraints by steps that are in the model, and it runs `next` at no other state.

### In Lean

`formal/SpockIR/SpockIR/Constraint.lean`:

* `Ctx.stateIn c s : M Bool`, `Ctx.inModel c s s' : M Bool`: the two evaluations above, with
  the engine's order and errors (`holdAll`; `Ctx.stepPredicate` puts the state in local 0 and
  the successor in local 1), at `maxDepth` like `Ctx.predicate`.
* `Ctx.stateOk c s`, `Ctx.stepOk c s s' : Bool`: the answer is `true`, without an error.
  `inModel_ok_true`: `inModel c s s' = .ok true ↔ stateOk c s' ∧ stepOk c s s'`.

`formal/Discipline/Discipline/BridgeConstraint.lean`:

* `conGuard c`: initial states with `stateOk`; steps with `stateOk` of the successor and
  `stepOk` of the step (`conGuard_step_iff_inModel`).
* `IRStepC c fuel l s s' := IRStep c fuel l s s' ∧ stateOk c s' ∧ stepOk c s s'`;
  `IRReachC` (the states the engine expands), `IRBehaviorC` (`irBehaviorC_iff`: an initial
  state with `stateOk`, then `IRStepC` steps or stutters), `SafeC` (no failing run of a label
  from a state of `IRReachC`), `IRChecked` (initial states and successors of expanded states,
  kept or not: where the engine evaluates invariants).
* `irSpecC`: the bound model within the constraints. The guard is applied to the bound action
  in the world (`Act.guard`, `Spec.guard` in `BridgeGuard.lean`): the action keeps its good runs
  whose step, read on the IR states the worlds stand for (`join`), the guard keeps, so it is
  disabled where the constraints exclude every successor. It is not inside the workload's
  `Prog`: a constraint reads the whole state, carrier included, and the workload reads the
  carrier only through operations. So `irSpecC` is a `Spec`, not an `EModel.toSpec`.
* **`ofIR_behaviourC_iff`**: under `Emitted` and `SafeC`, the behaviours of `irSpecC` are
  `split` of `IRBehaviorC`. `ofIR_behaviourC_checked`: from `emittedB` and `invariantGB` at
  `conGuard`, whose closure expands only kept states.
* `ConDefined`, `conDefinedB`, `conDefined_of_check`: no constraint the engine evaluates (the
  state constraints at initial states, `inModel` at the successors of expanded states) fails
  with an error. `stateOk` and `stepOk` read an error as `false`, where the engine stops with
  an error; under `ConDefined` the two agree (`ConDefined.excluded`). The theorems do not need
  it; the corpus check reports it.
* Without constraints: `conGuard_top`, `irStepC_iff`, `irBehaviorC_eq`, `irReachC_eq`,
  `safeC_iff`, `irSpecC_isBehavior_iff`. On the token ring, `next_behavioursC` is
  `next_behaviours`.

### Beyond the bound

Nothing is claimed there. No `IRStepC` step enters a state the constraints exclude, no
behaviour of `irSpecC` or `IRBehaviorC` visits one, and `SafeC` allows `next` to fail at it.
In particular the unconstrained `Safe` and `ofIR_behaviour_iff` can be false of
a model that meets `SafeC` (`Bounded.bounded_not_safe`).

A driver, and the model with effects a validator replays, are not constrained: they step
wherever the actions do. What `SafeC` gives of them is the prefix up to the first step that
leaves the constraints, stated for any guard `G`:

* **Behaviours** (`BridgeBounds.lean`). `Within cf G b n`: the behaviour `b` of worlds starts
  in a state `G` keeps and each of its first `n` steps is a stutter or a step `G` keeps.
  `ir_within_prefix`: a behaviour of the unguarded `irSpec` that is `Within` for `n` steps
  agrees up to `n` with an `IRBehaviorG` (which stutters from `n` on), and its step `n` is a
  stutter or an `IRStep` from that behaviour's state: the first step that leaves is a step of
  the IR, to a state the engine checks and does not expand.
  `ir_behaviour_subst_within`: for a driver with `HSim`, every behaviour is matched by a
  behaviour `b₂` of `irSpec` with the same data states and related handles, and for each `n`
  with `Within cf G b₂ n` the driver's first `n` steps are those of an `IRBehaviorG`.
  `ir_behaviour_subst_data`: if the guard does not read the carrier (`Guard.OnData`), the bound
  is read on the driver's own data states.
* **Logs** (`BridgeDriver.lean`, `BridgeValidator.lean`). `LeavesAt`: a proper prefix of the
  lines is a path within the guard (`IRLineG`), and the next line is an `IRLine` whose step the
  guard excludes. `ir_linesG`, `ir_attempts_pathG` (driver), `ir_explains_pathG`,
  `ir_acheck_soundG` (validator): from a state reached within the guard, the lines are a path
  within the guard to the end the theorem names, or `LeavesAt`. The unguarded `ir_lines`,
  `ir_attempts_path`, `ir_explains_path` are these at `Guard.top` (`not_leavesAt_top`).
* **The validator does not report a log that leaves the constraints.** `acheck` replays the
  unguarded model and has no notion of a guard; it accepts such a log like any other, and
  `LeavesAt` in the conclusion is what distinguishes it. To reject, evaluate `conGuard` on the
  states of the path the validator found. The engine's own replays (`walk`, `reach`) refuse a
  constrained model instead (above).

### Instance: a bounded counter

`BridgeBounded.lean`, every check by `decide +kernel` at `maxDepth`. The model is a fixture,
`formal/Discipline/examples/bounded.spock`, not a corpus model: `huang`, the corpus model
that needs its constraint, is too large for the kernel. `next` adds 1 or 2 to a counter and
reports to a log that is an effect; the constraint keeps `x < 3`; at `x = 3` `next` divides by
zero. The IR in the file is the decoder's print of the IR `ci/discipline.sh` exports for the
fixture, on which CI also runs the compiled check.

* `bounded_emitted`, `bounded_safeC`, `bounded_defined`, `bounded_behaviours`: the hypotheses
  and the bridge within the constraint, on the 4 states the engine expands (`states_length`;
  `spock check` reports 4 distinct states).
* `bounded_not_safe`: `Safe` is false. `bounded_excluded`: `x = 3` is checked by the engine
  (`IRChecked`), excluded by the constraint, not in `IRReachC`, and `next` fails there.
* `bounded_within`: `ir_within_prefix` at the instance.

The fixture has no step constraint: a function of two states has a `State` parameter, which
the front end refuses for a state that holds an interface ("State holds a Log in log, so it
can't be a parameter's type"), so no effect model has one. `stepOk` is defined and carried
through every statement; no instance exercises a non-trivial one.

## Mutants of `handle`

`IRConservative L c fuel H` (`BridgeConservative.lean`) states conservativity for an arbitrary
interpreter `H` against the IR denotation, in two clauses over every accepted label and state
with a carrier: *outcomes* (where the IR action has no failing run, its successors are the good
outcomes of `H` on the term) and *failures* (a failing run of `H` is a failing run of the IR
action). `handle` meets both (`irConservative_handle`). The converse of the failures clause is
false of `handle` (`faithful_err`: the evaluator gives a called action a smaller budget than
the term's inlined body), so it is not asked.

The IR reading is not independent of the term in every respect; see Trusted for what the two
sides share. On wrong interpreters (`BridgeMutants.lean`, `BridgeTokenRing.lean`):

| Mutant | Verdict | Theorem | Why |
|---|---|---|---|
| `handle2` (handler twice per operation) | refuted on the ring's `deliver`, outcomes clause | `TokenRingBag.handle2_refuted` | `pass` would not refute it: the bag's flight is a set |
| `handleSpurious` (a failing run added) | refuted on the ring's `deliver`, failures clause | `TokenRingBag.handleSpurious_refuted`; passes the outcomes clause, `handleSpurious_outcomes` | the reason the failures clause exists |
| `handleShape` (wrong at a loop whose round is not a `bind`) | **passes** on every IR model | `handleShape_irConservative`, `handleShape_irAct` | the translator emits no loop (`ITm` has no `iter`; `handleShape_noLoop`). `Prog.run_handle` refutes it, on programs Spock does not emit |
| `handleA2` (every `Prog.act` runs twice; wrong, `handleA2_wrong`) | **passes** on every IR model | `handleA2_irConservative` | translated terms are over the workload state `Unit`: the data state is in the term's variables, so a workload step has no state to change twice. `Source.Conservative` refutes it on a term over a state |
| `handleJunk` (handler state overwritten on failure) | **passes** on every IR model, both clauses | `handleJunk_irConservative` | it fails exactly where `handle` does, and the IR's failing run is an error with no state of the model. `Source.ConservativeFail` refutes it, on the term |

So `IRConservative` tests `handle` at operations and their sequencing, and at the existence of
failures. Loops, workload steps over a state, and the state a failure leaves are outside what a
statement about IR models can refute; the first two because Spock's lowering produces no such
program, the third because the IR denotation does not carry it. `TokenRingBag.ring_unrefuted`
states the three passes at the instance.

## Instance: the token ring

`BridgeTokenRing.lean` and `BridgeTokenRingSlot.lean`, on the IR snapshot of
`examples/token-ring-bag`, every check by `decide +kernel`, at `fuel = maxDepth`:

* `next_emitted`, `next_safe`, `next_behaviours` for the single action `next`;
  `next_behaviours_cert` states the equation in the shape `formal/Cert`'s `RunBehavior` had
  (deleted with the checker of spock's certificates, F0018 M12).
* `ring_emitted`, `ring_safe`, `ring_behaviours` for the labels `pass(0..2)`, `deliver`;
  `ring_behaviour` (a behaviour with two state-changing steps exists).
* Fairness: `next_fair_subst_self` is `ir_fair_subst` with the IR's own handler as the driver,
  where `Reflects` holds (`reflects_self`); `next_fair_behaviour` is a behaviour that is weakly
  fair for `next` and steps at every index.
* Over the one-slot network of `TokenRingSlot.lean`, which is not the model's handler
  (`slot_refuses`): `slot_behaviour_subst_next` and `slot_behaviour_subst`, `slot_step`,
  `slot_attempts_path_next` and `slot_attempts_path`, `slot_attempts_answered`, `slot_commit`.
  `slot_one_line_path`: an execution with one line exists and its line is the IR's `pass(0)`
  from `s₀`, so the driver theorem is not instantiated on empty logs only.
  `ring_acheck_sound`, `slot_log_path`: what the validator accepts from `s₀`, and every log of
  the network whichever way it ends, is a path of the IR model.
* Mutants: see above.

## Corpus

`Discipline.BridgeCorpus.bridgeCheck` runs the checks on a model's IR for `next` at
`maxDepth`, within the model's constraints: the handle is the carrier of the first initial
state, and the states are those the engine expands (the closure of the initial states the
constraints keep under the steps of `next` they keep), given up beyond a cap (2000). The
`discipline` executable reports it per model and `ci/discipline.sh` pins the result.
`bridgeCheck_pass`: a pass is `emittedB`, `invariantGB` at `conGuard` and `conDefinedB`, the
hypotheses of `ofIR_behaviourC_checked` and `conDefined_of_check`. For a model without
constraints (21 of the 23) that is the unconstrained statement. The executable evaluates the
checks with compiled code, not in the kernel.

On the 23 corpus models (spock at this commit, `dc8032b`): **12 pass** (the token ring over
bag, fifo, lossy and the live variant; `chang_roberts::three`, 137 states;
`echo::three_nodes`, 75; `two_phase::three_rms`, 288; `keyed_log::mem`, 103, and `::tail`, 83,
which have per-key carriers), **11 too big** (the engine expands more than 2000 states:
`SafeC` not decided), **none fails**. The fixture `bounded::m` is a 24th row and passes with 4
states.

The two corpus models with constraints are among the too big: `huang::five` (81,256 distinct
states by `spock check`) and `lamport_mutex::three_procs` (724,274). `huang::five` failed
before this section: without its constraint `next` overflows an integer in a dyadic weight at
a state the constraint excludes. Within the constraint the closure meets no failing run in the
first 20,000 states it expands (`--bridge-cap=20000`), and is not run to the end: the closure
and `invariantGB` compare states in lists, quadratic in their number.

## Limits

* **One initial handle.** `toSpec`'s initial states are a product of data states and handler
  states, so `Emitted.init` asks every initial state to carry the same handle. A model whose
  `init` chooses among handles is outside.
* **`init` is not re-derived.** The model's initial data states are the IR's (`IRInit`), not
  runs of the translated `init`; `Discipline.faithful_init` covers that and is not composed in.
* **Constraints.** Stated (Constraints), with these gaps. No corpus model with a constraint
  has a passing verdict: both are over the cap. No instance has a non-trivial step constraint.
  `irSpecC` is a guarded `Spec`, not an `EModel`, so the theorems of `formal/Composed` about an
  `EModel` apply to the unguarded model and reach the constrained one through the prefix
  theorems. Fairness (`ofIR_fair`, `ir_fair_subst`) is not restated within a guard, and of the
  validator's corollaries only `ir_explains_path` and `ir_acheck_sound` are; the others
  (`ir_checkLines_sound`, `ir_verdict_sound`, `ir_safeF_path`, `ir_never_rejected_path`) follow
  from `ir_linesG` the same way and are stated for `Safe` only. `Guard.OnData` of `conGuard`
  is a hypothesis: the executable lists the properties that read the handler
  (`properties_reading_handler`), and no theorem derives `OnData` from that syntactic check.
  `formal/Cert`'s `World.ofIR` still refuses a constrained model.
* **Per-key carriers.** Two keyed models pass the corpus check, with compiled code. No keyed
  model has kernel-checked hypotheses, and the keyed driver theorem (`EffectKeyed.lean`) is
  not restated.
* **Operations in lines.** `IRLine` compares action and observation only. The IR denotation has
  no log; operations are compared on the term (`step_seval`). Hence no equivalence for "never
  rejected" on the IR (above).
* **`Reflects`.** `ir_fair_subst` is instantiated only with the IR's own handler as the driver.
  For another driver (the one-slot network) `Reflects` asks that the bound action be enabled
  under the driver wherever it is under the model, at every related world; no checker decides
  enabledness of a term's run under a driver, and it was not proved by hand.
* **Label sets other than `next`.** No lemma relates the steps of `ringLabels` to the steps of
  `next`, nor `IRReach` to `Discipline.Instance`'s `ReachIn` (reachability by `next`), nor
  `invariantB` to `layersOkB`/`closedB`. The `next` instances do not need one.
* **Not restated**: the variants for handlers with hidden steps (`acheck_attemptsK`,
  `acheck_exact_gap`, `acheck_exact_in`, `behaviour_subst₂`, `fair_subst₂`, `Handler.hid`)
  since the IR's handler takes none; `driver_commit_verdict`; the frontier and closer variants
  other than `Closer.id`. They apply to `EModel.ofIR` as to any `EModel`, with the shape facts
  above, but have no corollary read on `IRStep`.
* **Contracts.** `ir_soundness` has no instance: no corpus model carries an `OpSpec`.
* **Certificates.** Retired: F0018's M12 deleted the checker of spock's certificates and
  `World.RunBehavior` with it, so the step below has no target. As written before M12:
  `irBehavior_next_iff` puts `IRBehavior c fuel [next]` in the form of
  `formal/Cert`'s `World.RunBehavior` (`RunInit`, and `RunNext` with `s' ≠ s`), and the right
  side at `maxDepth` is that definition's body for a world with context `c`. It is not a
  theorem about `World.RunBehavior`: `Discipline` does not import `Cert`. `Cert.Spock` sits on
  the whole certificate checker (`Cert.Closure` and below), so the import would add that build
  to this package; the remaining step is one `Iff.rfl`-sized lemma in a module that imports
  both.
* **The snapshot.** `TokenRing.prog` is a Lean term typed from the exported IR. CI does not
  regenerate it or compare it with the decoder's output on the model's JSON (the corpus check
  runs on the JSON, with compiled code).

## Trusted

As in `docs/discipline.md`: the JSON decoder, that the Lean evaluator is Spock's semantics,
and that the exported IR is what the engine runs. The Rust lowering from Spock source to IR is
trusted and tested, not proved; every theorem here starts at the IR.

**What the two sides of the bridge share.** The IR side is `SpockIR.actionProg`. The term
side is the translator's term run under the handler `hd`. They are not independent
definitions:

* `hd` is `opProg` over `actionProg` (`Term.lean`): the handler of the model with effects runs
  the IR's own handler action through the same evaluator. What an operation does to the
  carrier is one definition on both sides.
* A step of a term that is not an operation evaluates its expression with `K.sem.eval`
  (`Term.lean`), the IR evaluator's `eval`. Expression semantics is one definition on both
  sides.

So `ofIR_step_iff`, and `IRConservative` with it, validate what differs between the sides: the
control structure of the translated term against the IR statement (matches, binds, yields,
calls inlined), the order of operations, and the threading of the carrier through the term
(`plug`/`split`, the linear handle) against the IR's field updates. They do not validate the
meaning of expressions or of the handler's actions; an error in `eval` or in a handler action
is the same error on both sides.

**Checks.** The token ring's hypotheses, and the bounded counter's, are evaluated by the
kernel. For the other corpus models the same Boolean functions are evaluated by compiled Lean
(`discipline` executable); that adds the compiler to what is trusted for those verdicts, and
11 of 23 models have no passing verdict (Corpus).
