import Pipeline.Surface.Tr.Cx

/-! # Experimental F0019 / #249, ordered choice shapes -/

namespace Pipeline.Surface.Tr.Fragment.Preservation.ChoiceShape

/-- A flat list threads a context from left to right. Each item contributes
one value to the result, including disabled or failing actions. -/
inductive Arms {C A B : Type} (item : C → SExpr → A → Prop)
    (next : C → SExpr → C) (zero : B) (push : A → B → B) :
    C → List SExpr → B → Prop where
  | nil (c) : Arms item next zero push c [] zero
  | cons {c e a es b} : item c e a → Arms item next zero push (next c e) es b →
      Arms item next zero push c (e :: es) (push a b)

/-- Consume one leaf or one nested choice, always followed by its siblings.
The caller supplies the leaf syntax and the source constructor for a nest. -/
inductive Forest {F : Type} (leaf : SExpr → Prop) (wrap : F → List SExpr → SExpr) :
    List SExpr → Prop where
  | nil : Forest leaf wrap []
  | cons {e es} : leaf e → Forest leaf wrap es → Forest leaf wrap (e :: es)
  | fork {cs es} (f : F) : Forest leaf wrap cs → Forest leaf wrap es →
      Forest leaf wrap (wrap f cs :: es)

theorem Forest.append {F : Type} {leaf : SExpr → Prop} {wrap : F → List SExpr → SExpr}
    {xs ys} (left : Forest leaf wrap xs) (right : Forest leaf wrap ys) :
    Forest leaf wrap (xs ++ ys) := by
  induction left with
  | nil => exact right
  | cons head _ ih => exact .cons head ih
  | fork f children _ _ ih => exact .fork f children ih

/-- Lift a property of individual expressions through nested choices. -/
theorem Forest.all {F : Type} {leaf : SExpr → Prop} {wrap : F → List SExpr → SExpr}
    {es} (shape : Forest leaf wrap es) {P : SExpr → Prop}
    (one : ∀ {e}, leaf e → P e)
    (nest : ∀ f xs, (∀ e ∈ xs, P e) → P (wrap f xs)) : ∀ e ∈ es, P e := by
  induction shape with
  | nil => simp
  | cons head _ ih => exact List.forall_mem_cons.mpr ⟨one head, ih⟩
  | fork f _ _ inner ih => exact List.forall_mem_cons.mpr ⟨nest f _ inner, ih⟩

end Pipeline.Surface.Tr.Fragment.Preservation.ChoiceShape
