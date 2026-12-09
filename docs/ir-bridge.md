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

## Theorems

Driver-side hypotheses (`HSim`, `FSim`, `Total`, `Reflects`) are those of the original
theorems and are obligations on the driver, not on the IR model.

| Theorem (`formal/Composed`) | IR corollary | Asked of the IR model | Asked of the driver |
|---|---|---|---|
| (bridge) | `ofIR_step_iff`: a step of the bound action from `split s` is `IRStep` | `c.prog = L.prog`, `OpsPair`, `labelB l`, `s` has a carrier, no failing run at `s` | none (handler is the IR's `hd`) |
| (bridge) | `ofIR_behaviour_iff`, `ofIR_behaviour_checked`: behaviours of `irSpec` = `split` of `IRBehavior` | `Emitted`, `Safe` (or the two checks) | none |
| (bridge) | `ofIR_errFree` | `Emitted`, `Safe` | none |
| `Source.source_handle` | `irConservative_handle`: successors of the IR action = good outcomes of `Prog.handle` on the translated term | `c.prog = L.prog`, `OpsPair`; per label and state as `ofIR_step_iff` | none |
| `Source.source_fail` | `ir_fail_of_handle` (one direction) | same | none |
| `Prog.driver_commit` | `ir_driver_commit` | `c.prog = L.prog`, `OpsPair`, carrier at `s`, no failing run at `s` | `HSim R h₁ hd`, `Total h₁`, `h₁` without loops |
| `Prog.attempts_sim` | `ir_attempts_path`: the lines of an execution are a path of `IRStep`s | `Emitted`, `Safe`, lines' labels in `labels` | `HSim`, `FSim keep R Eq h₁` |
| `Prog.acheck_attempts`, `acheck_answers_id` | `ir_attempts_answered`: the validator answers, does not reject, allows the driver's end | none | `HSim`, `FSim` |
| `Prog.safeF_iff_never_rejected` | `ir_safeF_iff_never_rejected` | none | none |
| `EModel.behaviour_subst` | `ir_behaviour_subst`, `ir_obs_subst` | `Emitted`, `Safe` | `HSim`, initial handler states related to `t₀` |
| `EModel.fair_subst` | `ir_fair_subst`: fairness read on `IRStep` | `Emitted`, `Safe`, fair labels in `labels` | `HSim`, `Reflects` per fair label, an invariant of the behaviour |
| `Prog.soundness` | `ir_soundness`: a `wlp` postcondition holds of every `IRStep` successor | `c.prog = L.prog`, `OpsPair`, `labelB l`, carrier at `s` | none; `Refines hd sp` for the contract |

The shape hypotheses of the originals (`Committed`, `NoLoop`, `Listed`, `Searchable`) are not
hypotheses here: they hold of every `EModel.ofIR` (`committed_irAct`, `noLoop_irAct`,
`listed_irAct`, `searchable_ofIR`), because the translator emits no loop and `labelB` decided
the commit rule.

## Mutants of `handle`

`IRConservative L c fuel H` states conservativity for an arbitrary interpreter `H` against the
IR denotation, a reading neither `SEval` nor `handle` was built from.

* `handle2` (runs the handler twice per operation): refuted on the token ring's `deliver`,
  `TokenRingBag.handle2_refuted`. `pass` would not refute it: the bag's flight is a set.
* `handleShape`: `handleShape_irConservative`, `handleShape_irAct`. It agrees with `handle` on
  every program an IR model gives. It differs from `handle` only at a `Prog.loop`, and the
  translator emits none (`Discipline.ITm` has no `iter`; `handleShape_noLoop`). No statement
  about IR models can refute it; `Prog.run_handle` does, on programs Spock does not emit.

## Instance: the token ring

`BridgeTokenRing.lean`, on the IR snapshot of `examples/token-ring-bag`, every check by
`decide +kernel`:

* `ring_emitted`, `ring_safe` for the labels `pass(0..2)`, `deliver`; `ring_behaviours`;
  `ring_behaviour` (a behaviour with two state-changing steps exists).
* `next_behaviours`: the same equation for the single action `next`.
* Over the one-slot network of `TokenRingSlot.lean`, which is not the model's handler
  (`slot_refuses`): `slot_behaviour_subst`, `slot_step`, `slot_attempts_path`,
  `slot_attempts_answered`, `slot_commit`.

## Limits

* **One initial handle.** `toSpec`'s initial states are a product of data states and handler
  states, so `Emitted.init` asks every initial state to carry the same handle. A model whose
  `init` chooses among handles is outside.
* **`init` is not re-derived.** The model's initial data states are the IR's (`IRInit`), not
  runs of the translated `init`; `Discipline.faithful_init` covers that and is not composed in.
* **Per-key carriers.** The definitions are over `OpE`, which has keyed operations, but no
  keyed model is instantiated and the bridge has not been exercised on one. The keyed driver
  theorem (`EffectKeyed.lean`) is not restated.
* **Operations in lines.** `IRLine` compares action and observation only. The IR denotation has
  no log; operations are compared on the term (`step_seval`).
* **Not restated**: the variants for handlers with hidden steps (`acheck_attemptsK`,
  `behaviour_subst₂`, `fair_subst₂`, `Handler.hid`) since the IR's handler takes none;
  `driver_commit_verdict`; the frontier and closer variants other than `Closer.id`. They apply
  to `EModel.ofIR` as to any `EModel`, with the shape facts above, but have no corollary read
  on `IRStep`.
* **Contracts.** `ir_soundness` has no instance: no corpus model carries an `OpSpec`.
* **Certificates.** `formal/Cert`'s `World.RunBehavior` is the same shape as `IRBehavior` for
  the label `next` (its step adds `s' ≠ s`, absorbed by stuttering) but is a separate
  definition at `maxDepth`; `Discipline` does not import `Cert`, and no theorem connects them.

## Trusted

As in `docs/discipline.md`: the JSON decoder, that the Lean evaluator is Spock's semantics,
and that the exported IR is what the engine runs. The Rust lowering from Spock source to IR is
trusted and tested, not proved; every theorem here starts at the IR. For a model other than
the token ring, `Emitted` and `Safe` have to be decided on its IR; CI does not yet do so per
model.
