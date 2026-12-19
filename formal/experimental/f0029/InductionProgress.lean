import InductionSteps

namespace F0029.Induction
open TypedTLA Machine Pipeline Pipeline.SymEval

/-- Existence is independent of the all-successors proof. Even a
disabled branch with a fault would have to pass the latter. -/
def can (r : Outcomes) := r.1 ≠ []

theorem canEither (a b : Outcomes) :
    can (together a b) ↔ can a ∨ can b := by
  by_cases h : a.1 = [] <;> simp [can,together,h]

theorem canGuard (b : Bool) (out : Outcomes) :
    can (reqR (.ok (.bool b)) out) ↔ b = true ∧ can out := by
  cases b <;> simp [can, reqR]

theorem canReturn (v : Val) : can (retR (.ok v)) := by simp [can,retR]
theorem cannot : ¬ can ([],false) := by simp [can]

theorem canCollect {xs : List Val} (f : Val → Outcomes) :
    can (collect f xs) ↔ ∃ v ∈ xs, can (f v) := by
  induction xs with
  | nil => simp [collect, cannot]
  | cons a xs ih => simp [collect, canEither, ih]

end F0029.Induction
