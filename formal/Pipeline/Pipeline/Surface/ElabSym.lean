import Pipeline.Surface.Verify
import Pipeline.IR.RefineSymVerify

/-!
# Verdicts on the orbit representatives of a model's declared symmetry

A front end's `symModel` and `symRefined` read the model's `symmetry` (each type of the setting
in an atom block of its own) and hoist the literals that hold the permuted atoms into constants
(`Surface/Hoist.lean`). `ElabRefinesSym fe model k` is `ClosedRefines` of that refinement's
closed model, spec and mapping, which bind the constants around every part. It differs from
what `ElabRefines` speaks about in the numbering of the atoms and in the constants' names, not
in the states up to that numbering (`scripts/counts.lean` compares the counts).
-/

namespace Pipeline.Surface

open Pipeline.IR (SymRefine verifyRefineSym verifyRefineSym_sound verifyIRSym verifyIRSym_sound)

/-- **A spock model without constraints, step properties or a terminal predicate is safe**,
proved on the orbit representatives of its declared symmetry: what the front end's `symModel` gives is
`Model.plain`, and its closed model is `Safe`. -/
def ElabSafeSym (fe : Frontend) (name : String) : Prop :=
  ∃ S, fe.symModel name = .ok S ∧ S.model.plain = true ∧ Safe S.closed

/-- Run a checker on what the front end's `symModel` gives. -/
def checkElabSym (fe : Frontend) (name : String) (check : SymModel → Bool) : Bool :=
  match fe.symModel name with
  | .ok S => check S
  | .error _ => false

/-- **Refinement `k` of a spock model holds**, the model is safe and its fairness is machine
closed, proved on the orbit representatives of the model's declared symmetry: `ClosedRefines`
of what the front end's `symRefined` gives, a model and a spec without constraints, step properties or a
terminal predicate. -/
def ElabRefinesSym (fe : Frontend) (name : String) (k : Nat := 0) :
    Prop :=
  ∃ S, fe.symRefined name k = .ok S ∧ S.model.plain = true ∧ S.spec.plain = true ∧
    ClosedRefines S.sm.closed S.sa.closed S.f

/-- Run a refinement checker on what the front end's `symRefined` gives. -/
def checkElabRefineSym (fe : Frontend) (name : String) (k : Nat)
    (check : SymRefine → Bool) : Bool :=
  match fe.symRefined name k with
  | .ok S => check S
  | .error _ => false

/-- The frame of locals that the lowered corpus models run in. -/
def symFrame : Nat := 96

/-- **The safety verdict on representatives.** -/
theorem elabSafeSym {fe : Frontend} {name : String} {fuel : Nat}
    (h : checkElabSym fe name (fun S =>
      S.model.plain && verifyIRSym S (frame := symFrame) (fuel := fuel)) = true) :
    ElabSafeSym fe name := by
  unfold checkElabSym at h
  split at h
  · next S hS =>
    simp only [Bool.and_eq_true] at h
    exact ⟨S, hS, h.1, verifyIRSym_sound h.2⟩
  · cases h

/-- **The refinement verdict on representatives.** -/
theorem elabRefinesSym {fe : Frontend} {name : String}
    {k fuel : Nat}
    (h : checkElabRefineSym fe name k (fun S => S.model.plain && S.spec.plain &&
      verifyRefineSym S (frame := symFrame) (fuel := fuel)) = true) :
    ElabRefinesSym fe name k := by
  unfold checkElabRefineSym at h
  split at h
  · next S hS =>
    simp only [Bool.and_eq_true] at h
    exact ⟨S, hS, h.1.1, h.1.2, verifyRefineSym_sound h.2⟩
  · cases h

end Pipeline.Surface
