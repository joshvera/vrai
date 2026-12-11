import Discipline.BridgeStep
import Discipline.BridgeShape
import Composed.Examples.ConservativeMutants

/-!
# Conservativity on IR actions

`Composed.Source.source_handle` (`EffectConservative.lean`) compares `Prog.handle` with the
source semantics `SEval` on well-typed terms. `SEval` and `handle` are both Lean definitions of
this repository. For a Spock model there is a third reading, which neither of them built: the
IR action itself, in which the front end has already lowered the handler (an operation is a
`bind` of the handler's action on the carrier field), denoted by `SpockIR.actionProg`. This
file states conservativity against that reading.

* `IRConservative L c fuel H`, for every label the discipline check accepts and every state
  with a carrier. *Outcomes*: where the IR action has no failing run, its successors are
  exactly the good outcomes of `H` on the term's translation in the world, the returned handle
  put back into the carrier field. *Failures*: a failing run of `H` is a failing run of the IR
  action. `H` stands for `Prog.handle (Handler.at (Lens.snd Unit Val) (hd ..))`.
* `irConservative_handle`: `handle` meets it. The proof is `Discipline.faithful` (IR action =
  `SEval`) composed with `Source.adequacy` (`SEval` = `RunL` of the translation) and
  `Prog.run_handle`; the failure clause is `ir_fail_of_handle` (`Source.source_fail` with
  `Discipline.faithful_err`, whose converse does not hold).

## Mutants

`Examples/ConservativeMutants.lean` has wrong variants of `handle`; `Discipline.BridgeMutants`
adds two. What the statement refutes and what it cannot, with the reason for each:

* **Refuted on a corpus action**, by the outcomes clause: `handle2` (an operation runs its
  handler twice), `Discipline.TokenRingBag.handle2_refuted`, on `State::deliver` of the token
  ring over a bag.
* **Refuted on a corpus action**, by the failures clause: `handleSpurious` (a failing run
  added to every program), `Discipline.TokenRingBag.handleSpurious_refuted`. It meets the
  outcomes clause (`handleSpurious_outcomes`), so the clause is needed.
* **Not refuted, loops**: `handleShape` agrees with `handle` on every program an IR model
  gives: `handleShape_irConservative`, `handleShape_irAct`. It differs from `handle` only at a
  `Prog.loop` whose round is not a `bind`, and the translator emits no loop at all
  (`noLoop_irAct`; `Discipline.ITm` has no `iter`). `handleShape_noLoop` is the general fact.
  What refutes it stays `Prog.run_handle`, on a program no Spock model lowers to.
* **Not refuted, workload steps over state**: `handleA2` (every `Prog.act` runs twice) is wrong
  on any workload with state (`handleA2_wrong`) and passes for every layout
  (`handleA2_irConservative`). The translated term is over the workload state `Unit`: Spock's
  lowering keeps the data state in the term's variables, so a workload step has no state to
  change twice. `Source.Conservative` refutes it on a term over a state.
* **Not refuted, the state a failure leaves**: `handleJunk` (the handler's state overwritten on
  failure) passes both clauses (`handleJunk_irConservative`). The IR denotation of a failing
  run carries no handler state: `IRErrs` says that the action fails, and the state of a failed
  `actionProg` run is the evaluator's, not a successor. `Source.ConservativeFail` refutes it
  (`handleJunk_refuted`), on the term.
-/

namespace Discipline

open SpockIR
open Composed
open Composed.Prog (inWorld handle)
open Composed.Source (trans worldH)
open Composed.Examples.ConservativeMutants (handleShape handleShape_trans)

variable {L : Layout} {c : Ctx} {fuel : Nat}

/-- The translated term of a label on the frame of `s`, as a program in the world over no
workload state: what an interpreter is given. -/
abbrev irTerm (L : Layout) (c : Ctx) (fuel : Nat) (l : Label) (t : Translated) (s : Val) :
    Prog OpE (Unit × Val) Err Val :=
  inWorld Val (trans (t.term.toTm (L.den c fuel)) fun _ => frame0 L l.1 s l.2)

/-- **Conservativity against the IR**, about an interpreter `H` in place of
`handle (worldH Unit (hd ..))`, on every accepted label and every state with a carrier:

* *outcomes*: where the IR action has no failing run, its successors are exactly the good
  outcomes of `H` on the term;
* *failures*: a failing run of `H` on the term is a failing run of the IR action. The converse
  is false of `handle` itself (`Discipline.faithful_err`), so it is not asked. -/
def IRConservative (L : Layout) (c : Ctx) (fuel : Nat)
    (H : Prog OpE (Unit × Val) Err Val → Act (Unit × Val) Err Val) : Prop :=
  ∀ (l : Label) (t : Translated) (s t₀ : Val), translate L l.1 = .ok t → labelB L l = true →
    carrierL L.cf s = some t₀ →
    (¬ IRErrs c fuel l s → ∀ s', IRStep c fuel l s s' ↔ ∃ d t',
      (H (irTerm L c fuel l t s)).Run ((), t₀) (.ok d ((), t')) ∧ s' = plugL L.cf d t') ∧
    ∀ e w', (H (irTerm L c fuel l t s)).Run ((), t₀) (.err e w') → IRErrs c fuel l s

/-- **A failing run of the handled translation is a failing run of the IR action.** -/
theorem ir_fail_of_handle (hc : c.prog = L.prog) (hp : OpsPair (L.den c fuel)) {l : Label}
    {t : Translated} (ht : translate L l.1 = .ok t) (hl : labelB L l = true) {s t₀ : Val}
    (hs : carrierL L.cf s = some t₀) {e : Err} {w' : Unit × Val}
    (hr : (handle (worldH Unit (hd (L.den c fuel))) (irTerm L c fuel l t s)).Run
        ((), t₀) (.err e w')) : IRErrs c fuel l s := by
  obtain ⟨t₂, ht₂, -, hok, -, hnot⟩ := labelB_spec hl
  cases ht₂.symm.trans ht
  obtain ⟨tr, htr⟩ := (Prog.run_handle _ _ _ _).1 hr
  obtain ⟨⟨⟩, t'⟩ := w'
  have hse := (Source.adequacy_err id (disciplineRB_sound (L.den c fuel) hok).1
    (Source.rel_initEnv (τ := Val) (fun _ => frame0 L l.1 s l.2) t₀ hnot) _ _ _ _).2 ⟨t', htr⟩
  rcases (ir_seval hc hp ht hl hs id).2 tr _ hse with he | ⟨_, _, ho, -⟩
  · exact he
  · cases ho

/-- **`handle` is conservative against the IR**: on every accepted action, the handled
translation has exactly the IR action's successors, and fails only where the IR action does. -/
theorem irConservative_handle (hc : c.prog = L.prog) (hp : OpsPair (L.den c fuel)) :
    IRConservative L c fuel (handle (worldH Unit (hd (L.den c fuel)))) := by
  intro l t s t₀ ht hl hs
  refine ⟨fun hsafe s' => ?_, fun e w' hr => ir_fail_of_handle hc hp ht hl hs hr⟩
  obtain ⟨t₂, ht₂, -, hok, -, hnot⟩ := labelB_spec hl
  cases ht₂.symm.trans ht
  have hwt := (disciplineRB_sound (L.den c fuel) hok).1
  have hrel := Source.rel_initEnv (τ := Val) (fun _ => frame0 L l.1 s l.2) t₀ hnot
  constructor
  · intro hst
    obtain ⟨log, d, t', hse, he, -⟩ := (ir_seval hc hp ht hl hs id).1 s' hst
    exact ⟨d, t', Prog.run_of_runL ((Source.adequacy_ok id hwt hrel _ _ _ _ _).1 hse), he⟩
  · rintro ⟨d, t', hr, rfl⟩
    obtain ⟨tr, htr⟩ := (Prog.run_handle _ _ _ _).1 hr
    have hse := (Source.adequacy_ok id hwt hrel _ _ _ _ _).2 htr
    rcases (ir_seval hc hp ht hl hs id).2 tr _ hse with he | ⟨_, _, ho, hst, -⟩
    · exact (hsafe he).elim
    · cases ho; exact hst

/-! ## `handleShape` -/

/-- **`handleShape` is `handle` on a program with no loop.** -/
theorem handleShape_noLoop {E : Type → Type} {σ ε : Type} (h : Handler E σ ε) :
    ∀ {α : Type} (x : Prog E σ ε α), Prog.NoLoop x → handleShape h x = handle h x
  | _, .act _, _ => rfl
  | _, .op _, _ => rfl
  | _, .bind x f, hn => by
      simp only [handleShape, handle, handleShape_noLoop h x hn.1]
      congr 1
      funext a
      exact handleShape_noLoop h (f a) (hn.2 a)
  | _, .loop _ _, hn => hn.elim

/-- **`handleShape` is `handle` on every action of an IR model**, under any handler. -/
theorem handleShape_irAct {τ : Type} (h : Handler OpE (Val × τ) Err) (L : Layout) (K : Den)
    (l : Label) : handleShape h (inWorld τ (irAct L K l)) = handle h (inWorld τ (irAct L K l)) :=
  handleShape_noLoop h _ (Prog.noLoop_lift _ _ (noLoop_irAct L K l))

/-- **`handleShape` passes the statement against the IR.** -/
theorem handleShape_irConservative (hc : c.prog = L.prog) (hp : OpsPair (L.den c fuel)) :
    IRConservative L c fuel (handleShape (worldH Unit (hd (L.den c fuel)))) := by
  intro l t s t₀ ht hl hs
  rw [irTerm, handleShape_trans]
  exact irConservative_handle hc hp l t s t₀ ht hl hs

end Discipline
