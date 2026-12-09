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
  the term, the action is not `init`, the call is well-formed), run on the frame of the data
  state; a label the check refuses has no run. Nothing in the definition mentions the IR's
  denotation: the action is the translator's output.
* The IR side is the denotation alone: `IRInit`, `IRStep c fuel l s s'` (a good run of
  `SpockIR.actionProg`), `IRErrs`, `IRBehavior` (`Init ∧ □[∃ l ∈ labels. Step l]`).

## Hypotheses on the IR model

Two, both decided by Boolean checkers with soundness proofs (`BridgeCheck.lean`):

| Hypothesis | Meaning | Checker |
|---|---|---|
| `Emitted L c fuel labels t₀` | `c.prog = L.prog`; operations and handler actions pair (`OpsPair`); every label passes `labelB`; every initial state carries the handle `t₀` | `emittedB`, `emitted_of_check` |
| `Safe c fuel labels` | no label has a failing run from a state the IR reaches | `invariantB` on a listed set of states closed under `init` and the labels, `safe_of_check` |

`Safe` is needed because `Discipline.faithful` is stated where the IR action cannot fail; a
failing run of the term is a failing run of the IR action (`ir_errs_of_ofIR`), not conversely.
`invariantB` needs a finite closed set; for an unbounded model `Safe` is a proof obligation.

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
| `Source.source_handle`, `Source.source_fail` | `irConservative_handle`: successors of the IR action = good outcomes of `Prog.handle` on the translated term; a failing run of the handled term is a failing run of the IR action (`ir_fail_of_handle`, one direction) | yes | `c.prog = L.prog`, `OpsPair`; per label and state as `ofIR_step_iff` | none |
| `Prog.driver_commit` | `ir_driver_commit` | yes | `c.prog = L.prog`, `OpsPair`, carrier at `s`, no failing run at `s` | `HSim R h₁ hd`, `Total h₁`, `h₁` without loops |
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
hypotheses here: they hold of every `EModel.ofIR` (`committed_irAct`, `noLoop_irAct`,
`listed_irAct`, `searchable_ofIR`), because the translator emits no loop and `labelB` decided
the commit rule.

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
  `next_behaviours_cert` states the equation in the shape of `formal/Cert`'s `RunBehavior`.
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

`Discipline.BridgeCorpus.bridgeCheck` runs the two checks on a model's IR for `next` at
`maxDepth`: the handle is the carrier of the first initial state, and the states are the
closure of the initial states under `next`, given up beyond a cap (2000). The `discipline`
executable reports it per model and `ci/discipline.sh` pins the result. `bridgeCheck_pass`: a
pass is `emittedB` and `invariantB`, the hypotheses of `ofIR_behaviour_checked`. The
executable evaluates the checks with compiled code, not in the kernel.

On the 23 corpus models (spock at this commit): **12 pass** (the token ring over bag, fifo,
lossy and the live variant; `chang_roberts::three`, 137 states; `echo::three_nodes`, 75;
`two_phase::three_rms`, 288; `keyed_log::mem`, 103, and `::tail`, 83, which have per-key
carriers), **10 too big** (more than 2000 reachable states: `Safe` not decided), **1 fails**:
`huang::five`, where `next` has a failing run at a reachable state (an integer overflow in a
dyadic weight). The model bounds its exploration with a state constraint, which `IRReach` and
the closure do not apply, so `Safe` as stated is false of it.

## Limits

* **One initial handle.** `toSpec`'s initial states are a product of data states and handler
  states, so `Emitted.init` asks every initial state to carry the same handle. A model whose
  `init` chooses among handles is outside.
* **`init` is not re-derived.** The model's initial data states are the IR's (`IRInit`), not
  runs of the translated `init`; `Discipline.faithful_init` covers that and is not composed in.
* **State constraints.** `IRReach` and `Safe` are over all states `next` reaches. A model
  that relies on a constraint to stay within the evaluator's domain (`huang`) does not meet
  `Safe`; a version of `Safe` relative to an invariant is not stated.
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
* **Certificates.** `irBehavior_next_iff` puts `IRBehavior c fuel [next]` in the form of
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

**Checks.** The token ring's hypotheses are evaluated by the kernel. For the other corpus
models the same Boolean functions are evaluated by compiled Lean (`discipline` executable);
that adds the compiler to what is trusted for those verdicts, and 11 of 23 models have no
passing verdict (Corpus).
