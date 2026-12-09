import Pipeline.RefineVerify

/-!
# Refinement under fairness: a model that needs strong fairness, and its mutants

`Flip.model`: a flag toggles for ever (`toggle`), and `fire` ends the run when the flag is up.
`Flip.spec`: `done` becomes true (`finish`), weakly fair. `fire` is enabled only every other
state, so the refinement holds with `fire` strongly fair and `toggle` weakly fair, and fails
when `fire` is only weakly fair or `toggle` is not fair. Kernel-checked; axioms: Lean's three.
-/

namespace Pipeline.Flip

open TypedTLA

def self : Expr := .var "self"
def flag : Expr := .fst self
def done : Expr := .snd self

def toggle : Action := .req (.not done) (.ret (.pair (.not flag) done))
def fire : Action := .req (.and flag (.not done)) (.ret (.pair flag (.boolLit true)))

/-- State `(flag, done)`. -/
def model (fire_strong : Bool := true) (toggle_fair : Bool := true) : Model where
  init := .ret (.pair (.boolLit false) (.boolLit false))
  next := .any [toggle, fire]
  invs := []
  deadlock := false
  fairness := (if toggle_fair then [⟨false, toggle⟩] else []) ++ [⟨fire_strong, fire⟩]

def finish : Action := .req (.not self) (.ret (.boolLit true))

/-- State `done`, with `finish` weakly or strongly fair. -/
def spec (strong : Bool := false) : Model where
  init := .ret (.boolLit false)
  next := finish
  invs := []
  deadlock := false
  fairness := [⟨strong, finish⟩]

end Pipeline.Flip

namespace Pipeline.Proofs

open TypedTLA

/-- **Strong fairness is used**: with `WF(toggle)` and `SF(fire)`, every fair behaviour of the
flip model, read through `done`, is a behaviour of the spec in which `finish` is weakly fair. -/
theorem flip_refines : Safe (Flip.model) ∧ Refines (Flip.model) (Flip.spec) Flip.done :=
  verifyRefineK_sound (fuel := 100) (by decide +kernel)

/-- The same against `SF(finish)`. -/
theorem flip_refines_strong :
    Safe (Flip.model) ∧ Refines (Flip.model) (Flip.spec true) Flip.done :=
  verifyRefineK_sound (fuel := 100) (by decide +kernel)

/-- Negative test, a weakened fairness: `fire` only weakly fair. The behaviour that toggles
for ever is fair and never finishes. -/
example : verifyRefineK (Flip.model (fire_strong := false)) Flip.spec Flip.done 100 = false := by
  decide +kernel

/-- Negative test, a dropped fairness: without `WF(toggle)` the model may stay with the flag
down. -/
example : verifyRefineK (Flip.model (toggle_fair := false)) Flip.spec Flip.done 100 = false := by
  decide +kernel

/-- Negative test, a wrong mapping: `flag` for `done`. The first `toggle` maps to `finish`,
the second to no step of the spec. -/
example : verifyRefineK Flip.model Flip.spec Flip.flag 100 = false := by decide +kernel

/-- Negative test: the safety half alone passes for the two fairness mutants, so their
rejection is the liveness half's. -/
example : verifyRefineK (Flip.model (fire_strong := false)) { Flip.spec with fairness := [] }
    Flip.done 100 = true := by decide +kernel

end Pipeline.Proofs

#print axioms Pipeline.Proofs.flip_refines
