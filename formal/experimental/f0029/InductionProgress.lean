import InductionSteps

namespace F0029.Induction
open TypedTLA Machine Pipeline Pipeline.SymEval

/-- Existence is independent of the all-successors proof. Even a
disabled branch with a fault would have to pass the latter. -/
def can (r : Outcomes) := r.1 ≠ []

/-- A return is enabled even if evaluation could fail. Only the separate
fault-freedom proof turns this into existence of a successor. -/
def enabled (r : Outcomes) := can r ∨ r.2 = true

theorem can_of_enabled {P : Val → Prop} {r : Outcomes}
    (safe : AllResults P r) (h : enabled r) : can r :=
  h.resolve_right (by simp [safe.1])

theorem canEither (a b : Outcomes) :
    can (together a b) ↔ can a ∨ can b := by
  by_cases h : a.1 = [] <;> simp [can,together,h]

theorem canGuard (b : Bool) (out : Outcomes) :
    can (reqR (.ok (.bool b)) out) ↔ b = true ∧ can out := by
  cases b <;> simp [can, reqR]

theorem canReturn (v : Val) : can (retR (.ok v)) := by simp [can,retR]
theorem cannot : ¬ can ([],false) := by simp [can]

theorem enabledEither (a b : Outcomes) :
    enabled (together a b) ↔ enabled a ∨ enabled b := by
  simp only [enabled, canEither]
  simp [together, or_assoc, or_left_comm, or_comm]

theorem enabledGuard (b : Bool) (out : Outcomes) :
    enabled (reqR (.ok (.bool b)) out) ↔ b = true ∧ enabled out := by
  cases b <;> simp [enabled, reqR, cannot]

theorem enabledReturn (r : EvalRes) : enabled (retR r) := by
  cases r <;> simp [enabled, retR, can]

theorem disabledEmpty : ¬ enabled ([],false) := by simp [enabled, cannot]

theorem enabledCollect {xs : List Val} (f : Val → Outcomes) :
    enabled (collect f xs) ↔ ∃ v ∈ xs, enabled (f v) := by
  induction xs with
  | nil => simp [collect, disabledEmpty]
  | cons a xs ih => simp [collect, enabledEither, ih]

theorem emptyDraw {xs : List Val} {f : Val → Outcomes} (ok : enabled (f (.set []))) :
    enabled (collect f (sortVals (powersetVals xs))) :=
  (enabledCollect _).mpr ⟨_, mem_sortVals.mpr (mem_powersetVals.mpr
    ⟨[],rfl,List.nil_sublist _⟩), ok⟩

theorem existsDraw (xs : List Val) : (∃ v, v ∈ xs) ↔ ¬ xs = [] := by
  cases xs <;> simp

theorem canCollect {xs : List Val} (f : Val → Outcomes) :
    can (collect f xs) ↔ ∃ v ∈ xs, can (f v) := by
  induction xs with
  | nil => simp [collect, cannot]
  | cons a xs ih => simp [collect, canEither, ih]

end F0029.Induction
