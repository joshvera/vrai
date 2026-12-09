import Pipeline.Model

/-!
# One soundness theorem for every checker

A checker explores a set `T` of representations `X` of states and checks something at each.
`Rep M X` packages what it must establish: the global facts, every initial state represented
in `T`, the local facts at every state represented by a checked element, and successors of such
states represented again. `rep_sound` turns that into `Safe M`.

The checkers are instances: on Typed TLA values with `R` equality (`checkTree`); on IR values
with `R s x := enc s = x` (`checkIR`); and on orbit representatives with
`R s x := enc s = x.rename g` for some allowed renaming `g` (`checkIRSym`). `R` need not be
functional, so a state may have several representations.
-/

namespace Pipeline

open TypedTLA

structure Rep (M : Model) (X : Type) where
  R : Val → X → Prop
  T : X → Prop
  checks : X → Prop
  global : M.Global
  init : ∀ s, M.Init s → ∃ x, R s x ∧ T x
  local_ : ∀ s x, R s x → T x → checks x → M.Local s
  step : ∀ s x s', R s x → T x → checks x → M.Next s s' → ∃ x', R s' x' ∧ T x'

/-- Every reachable state is represented in the checked set. -/
theorem rep_reach {M : Model} {X : Type} (r : Rep M X) (hc : ∀ x, r.T x → r.checks x) :
    ∀ s, Reachable M.Init M.Next s → ∃ x, r.R s x ∧ r.T x := by
  intro s hs
  induction hs with
  | init h => exact r.init _ h
  | step _ hstep ih =>
    obtain ⟨x, hx, hT⟩ := ih
    rcases hstep with h | rfl
    · exact r.step _ _ _ hx hT (hc x hT) h
    · exact ⟨x, hx, hT⟩

theorem rep_sound {M : Model} {X : Type} (r : Rep M X) (hc : ∀ x, r.T x → r.checks x) :
    Safe M := by
  refine ⟨r.global, fun s hs => ?_⟩
  obtain ⟨x, hx, hT⟩ := rep_reach r hc s hs
  exact r.local_ s x hx hT (hc x hT)

end Pipeline
