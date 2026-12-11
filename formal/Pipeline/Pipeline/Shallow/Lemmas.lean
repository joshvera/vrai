import Pipeline.SymEval

/-!
# Rewrite rules for generated shallow models (F0017 M2b)

A sum with a Boolean tag is laid out as `if p then .inr r else .inl l`. The evaluator reaches
nested conditionals over such values; these rules bring both to one conditional, whose
condition `simp` then normalizes on both sides of an equation.
-/

namespace Pipeline.Shallow

open TypedTLA

variable {α : Type} (p q : Prop) [Decidable p] [Decidable q] (l r : α)

theorem tag_or : (if p then r else if q then r else l) = if p ∨ q then r else l := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

theorem tag_andNot : (if p then l else if q then r else l) = if ¬p ∧ q then r else l := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

theorem tag_orNot : (if p then (if q then r else l) else r) = if ¬p ∨ q then r else l := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

theorem tag_and : (if p then (if q then r else l) else l) = if p ∧ q then r else l := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

end Pipeline.Shallow
