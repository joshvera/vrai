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

/-! A witness in a list of successors under guards, as a disjunction of the guarded ones. -/

section
variable {α : Type} (P : α → Prop) (a : α) (l m : List α)

theorem exists_mem_ite_nil (p : Prop) [Decidable p] :
    (∃ y ∈ (if p then l else []), P y) ↔ (p ∧ ∃ y ∈ l, P y) := by
  split <;> simp [*]

theorem exists_mem_append : (∃ y ∈ l ++ m, P y) ↔ (∃ y ∈ l, P y) ∨ ∃ y ∈ m, P y := by
  simp only [List.mem_append, or_and_right, exists_or]

theorem exists_mem_cons : (∃ y ∈ a :: l, P y) ↔ P a ∨ ∃ y ∈ l, P y := by simp

theorem exists_mem_nil : (∃ y ∈ ([] : List α), P y) ↔ False := by simp

/-- A choice from two Booleans that may differ (`SymEval.evalOneOfList_bool2`), as the
generator writes it: two guarded lists. -/
theorem ite_nil_append_not (p : Prop) [Decidable p] (a b : List α) :
    (if p then a else []) ++ (if p then [] else b) = if p then a else b := by
  split <;> simp [*]

theorem ite_nil_append_not_assoc (p : Prop) [Decidable p] (a b c : List α) :
    (if p then a else []) ++ ((if p then [] else b) ++ c) = (if p then a else b) ++ c := by
  split <;> simp [*]

/-- Consecutive successors under the same guard, in one conditional, as the generator writes
them. -/
theorem ite_nil_append_same (p : Prop) [Decidable p] (a b : List α) :
    (if p then a else []) ++ (if p then b else []) = if p then a ++ b else [] := by
  split <;> simp

theorem ite_nil_append_same_assoc (p : Prop) [Decidable p] (a b c : List α) :
    (if p then a else []) ++ ((if p then b else []) ++ c) = (if p then a ++ b else []) ++ c := by
  split <;> simp

theorem map_nil_ite {β : Type} (f : α → β) (p : Prop) [Decidable p] :
    List.map f (if p then [] else l) = if p then [] else List.map f l := by
  split <;> rfl

theorem mem_ite_nil (p : Prop) [Decidable p] (y : α) : y ∈ (if p then l else []) ↔ p ∧ y ∈ l := by
  split <;> simp [*]

end

/-- An equation with a value under a condition, as a case split: for a variant's value
compared with a constructor. -/
theorem ite_eq_iff {β : Type} (p : Prop) [Decidable p] (a b c : β) :
    (if p then a else b) = c ↔ (p ∧ a = c) ∨ (¬ p ∧ b = c) := by
  split <;> simp [*]

end Pipeline.Shallow
