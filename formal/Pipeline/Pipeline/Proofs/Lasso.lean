import Pipeline.FindLasso
import Pipeline.Proofs.Kernel
import Pipeline.Proofs.Refine

/-!
# Kernel-checked liveness violations

Each theorem is `refute… = true` (the search for a fair lasso and its check in one term)
closed by `decide +kernel`; `refuteStabK_sound`, `refuteLeadsK_sound` and
`refuteRefineK_sound` give the negated verdict. Where the lasso is written out, the check
alone runs. Axioms: Lean's three.
-/

namespace Pipeline.Proofs

open TypedTLA

/-! ## `Stab` and `LeadsTo` -/

/-- **The token ring where node 0 may create a token without holding one never stabilizes**
(`tokenRingMutant`, which `verifyStabK` only rejects): some behaviour that is weakly fair for
`next` has more than one token infinitely often. The search finds a cycle of 9 states. -/
theorem tokenRingMutant_notStab : ¬ Stab tokenRingMutant (TokenRing.uniqueToken 3 3) :=
  refuteStabK_sound (fuel := 100) (by decide +kernel)

/-- **A false property of the token ring itself**: `◇□(c[0] = 0)`. -/
theorem tokenRing33_notStabZero :
    ¬ Stab (TokenRing.model 3 3) (.eq (TokenRing.c (TokenRing.int 0)) (TokenRing.int 0)) :=
  refuteStabK_sound (fuel := 100) (by decide +kernel)

/-- **A false leads-to of the token ring**: `unique_token ~> ¬unique_token`. The ring
stabilizes (`tokenRingStab33`), so it keeps its one token. -/
theorem tokenRing33_notLeads : ¬ LeadsTo (TokenRing.model 3 3) (TokenRing.uniqueToken 3 3)
    (.not (TokenRing.uniqueToken 3 3)) :=
  refuteLeadsK_sound (fuel := 100) (by decide +kernel)

/-- Negative tests: the search finds no lasso against the verdicts of `Proofs/Kernel`. -/
theorem cacheControl : refuteStabK (TokenRing.model 3 3) (TokenRing.uniqueToken 3 3) 100 = false := by
  decide +kernel

example : refuteLeadsK (TokenRing.model 3 3) (TokenRing.atZero 3) (.not (TokenRing.atZero 3))
    100 = false := by decide +kernel

/-- The lasso the search finds for `tokenRingMutant_notStab`, changed by `g`. -/
def mutantLasso (g : Lasso Val → Lasso Val) : Option (Lasso Val) :=
  (FindLasso.stab tokenRingMutant (TokenRing.uniqueToken 3 3) (statesK tokenRingMutant 100)).map g

/-- Negative test, **an unfair lasso**: stuttering for ever at the first state of that cycle is
a behaviour of the mutant on which `unique_token` fails for ever, and it is no refutation:
`next` is enabled there, so `WF(next)` fails. -/
example : (mutantLasso fun l => { l with tail := [] }).any (fun l =>
    behaviorB tokenRingMutant l &&
    l.cycEdges.all (fun e => !holdsB tokenRingMutant (TokenRing.uniqueToken 3 3) e.1) &&
    !fairB tokenRingMutant tokenRingMutant.nextFair l.cycEdges &&
    !refuteStab tokenRingMutant (TokenRing.uniqueToken 3 3) l) = true := by decide +kernel

/-- Negative test, **a cycle that is not closed**: without its last state, the cycle's last
step back to its first state is no step of the model. -/
example : (mutantLasso fun l => { l with tail := l.tail.dropLast }).any (fun l =>
    !behaviorB tokenRingMutant l &&
    !refuteStab tokenRingMutant (TokenRing.uniqueToken 3 3) l) = true := by decide +kernel

/-! ## `Refines` -/

/-- The flip model's behaviour that toggles for ever: `(flag, done)` is `(false, false)`, then
`(true, false)`, and back. -/
def toggling : Lasso Val :=
  ⟨[], .pair (.bool false) (.bool false), [.pair (.bool true) (.bool false)]⟩

/-- **A weakened fairness breaks the refinement** (`flip_refines`): with `fire` only weakly
fair, toggling for ever is fair, since `fire` is disabled at every other state, and its image
never takes `finish`, which stays enabled. The lasso is given; only the check runs. -/
theorem flip_weakFire_notRefines :
    ¬ Refines (Flip.model (fire_strong := false)) Flip.spec Flip.done :=
  refuteRefine_sound (l := toggling) (by decide +kernel)

/-- The same, with the lasso found by the search. -/
example : refuteRefineK (Flip.model (fire_strong := false)) Flip.spec Flip.done 100 = true := by
  decide +kernel

/-- **A dropped fairness breaks the refinement**: without `WF(toggle)` the model may stay
with the flag down for ever. -/
theorem flip_noToggle_notRefines :
    ¬ Refines (Flip.model (toggle_fair := false)) Flip.spec Flip.done :=
  refuteRefineK_sound (fuel := 100) (by decide +kernel)

/-- **A wrong mapping breaks the refinement**, by a step and not by fairness: `flag` for
`done`. The second `toggle` maps to a step from `true` to `false`, which the spec does not
have. The lasso goes through that step and on to a fair cycle of the model. -/
theorem flip_wrongMap_notRefines : ¬ Refines Flip.model Flip.spec Flip.flag :=
  refuteRefineK_sound (fuel := 100) (by decide +kernel)

/-- Negative test, **an unfair lasso**: under `SF(fire)` toggling for ever is not fair, so it
does not refute the refinement that holds. -/
example : fairLassoB Flip.model toggling = false ∧
    refuteRefine Flip.model Flip.spec Flip.done toggling = false := by decide +kernel

/-- Negative test, **a cycle that is not closed**: `(true, true)` after the two states does
not step back to `(false, false)`. -/
example : refuteRefine (Flip.model (fire_strong := false)) Flip.spec Flip.done
    { toggling with tail := toggling.tail ++ [.pair (.bool true) (.bool true)] } = false := by
  decide +kernel

/-- Negative tests: the search finds no lasso against `flip_refines` and
`flip_refines_strong`. -/
example : refuteRefineK Flip.model Flip.spec Flip.done 100 = false := by decide +kernel

example : refuteRefineK Flip.model (Flip.spec true) Flip.done 100 = false := by decide +kernel

end Pipeline.Proofs

#print axioms Pipeline.Proofs.tokenRingMutant_notStab
#print axioms Pipeline.Proofs.tokenRing33_notStabZero
#print axioms Pipeline.Proofs.tokenRing33_notLeads
#print axioms Pipeline.Proofs.flip_weakFire_notRefines
#print axioms Pipeline.Proofs.flip_noToggle_notRefines
#print axioms Pipeline.Proofs.flip_wrongMap_notRefines
