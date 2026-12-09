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

* `IRConservative L c fuel H`: for every label the discipline check accepts and every state
  with a carrier from which the IR action has no failing run, the successors of the IR action
  are exactly the good outcomes of `H` on the term's translation in the world, the returned
  handle put back into the carrier field. `H` stands for
  `Prog.handle (Handler.at (Lens.snd Unit Val) (hd ..))`.
* `irConservative_handle`: `handle` meets it. The proof is `Discipline.faithful` (IR action =
  `SEval`) composed with `Source.adequacy` (`SEval` = `RunL` of the translation) and
  `Prog.run_handle`.
* `ir_fail_of_handle`: a failing run of the handled translation is a failing run of the IR
  action. It is `Source.source_fail` with `Discipline.faithful_err`; the converse does not
  hold (`faithful_err`).

## Mutants

`Examples/ConservativeMutants.lean` has wrong variants of `handle`. On IR actions:

* `handle2` (an operation runs its handler twice) is **refuted on a corpus action**:
  `Discipline.TokenRingBag.handle2_refuted` in `Discipline.BridgeTokenRing`, on
  `State::deliver` of the token ring over a bag.
* `handleShape` **agrees with `handle` on every program an IR model gives**, so no statement
  about IR models refutes it: `handleShape_irConservative`, and `handleShape_irAct` for the
  whole action of `EModel.ofIR`. The reason is exact: `handleShape` differs from `handle` only
  at a `Prog.loop` whose round is not a `bind`, and the translator emits no loop at all
  (`noLoop_irAct`; `Discipline.ITm` has no `iter`). `handleShape_noLoop` is the general fact.
  What refutes it stays `Prog.run_handle`, on a program no Spock model lowers to.
-/

namespace Discipline

open SpockIR
open Composed
open Composed.Prog (inWorld handle)
open Composed.Source (trans worldH)
open Composed.Examples.ConservativeMutants (handle2 handleShape handleShape_trans)

variable {L : Layout} {c : Ctx} {fuel : Nat}

/-- **Conservativity against the IR**, about an interpreter `H` in place of
`handle (worldH Unit (hd ..))`. -/
def IRConservative (L : Layout) (c : Ctx) (fuel : Nat)
    (H : Prog OpE (Unit × Val) Err Val → Act (Unit × Val) Err Val) : Prop :=
  ∀ (l : Label) (t : Translated) (s t₀ : Val), translate L l.1 = .ok t → labelB L l = true →
    carrier L.cf s = some t₀ → ¬ IRErrs c fuel l s →
    ∀ s', IRStep c fuel l s s' ↔ ∃ d t',
      (H (inWorld Val (trans (t.term.toTm (L.den c fuel)) fun _ => frame0 L l.1 s l.2))).Run
        ((), t₀) (.ok d ((), t')) ∧ s' = plug L.cf d t'

/-- **`handle` is conservative against the IR**: on every accepted action, the handled
translation has exactly the IR action's successors. -/
theorem irConservative_handle (hc : c.prog = L.prog) (hp : OpsPair (L.den c fuel)) :
    IRConservative L c fuel (handle (worldH Unit (hd (L.den c fuel)))) := by
  intro l t s t₀ ht hl hs hsafe s'
  obtain ⟨t₂, ht₂, -, hok, -, hnot⟩ := labelB_spec hl
  cases ht₂.symm.trans ht
  have hwt := (disciplineB_sound (L.den c fuel) hok).1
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

/-- **A failing run of the handled translation is a failing run of the IR action.** -/
theorem ir_fail_of_handle (hc : c.prog = L.prog) (hp : OpsPair (L.den c fuel)) {l : Label}
    {t : Translated} (ht : translate L l.1 = .ok t) (hl : labelB L l = true) {s t₀ : Val}
    (hs : carrier L.cf s = some t₀) {e : Err} {w' : Unit × Val}
    (hr : (handle (worldH Unit (hd (L.den c fuel)))
      (inWorld Val (trans (t.term.toTm (L.den c fuel)) fun _ => frame0 L l.1 s l.2))).Run
        ((), t₀) (.err e w')) : IRErrs c fuel l s := by
  obtain ⟨t₂, ht₂, -, hok, -, hnot⟩ := labelB_spec hl
  cases ht₂.symm.trans ht
  obtain ⟨tr, htr⟩ := (Prog.run_handle _ _ _ _).1 hr
  obtain ⟨⟨⟩, t'⟩ := w'
  have hse := (Source.adequacy_err id (disciplineB_sound (L.den c fuel) hok).1
    (Source.rel_initEnv (τ := Val) (fun _ => frame0 L l.1 s l.2) t₀ hnot) _ _ _ _).2 ⟨t', htr⟩
  rcases (ir_seval hc hp ht hl hs id).2 tr _ hse with he | ⟨_, _, ho, -⟩
  · exact he
  · cases ho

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
  intro l t s t₀ ht hl hs hsafe s'
  rw [handleShape_trans]
  exact irConservative_handle hc hp l t s t₀ ht hl hs hsafe s'

end Discipline
