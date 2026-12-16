import Pipeline.Surface.Tr.Families.Boolean
import Pipeline.Surface.Tr.Whole.Extension
import Pipeline.Surface.Tr.Whole.Census

/-! F0019, #248. Extend the constraint and invariant positions independently.
The scalar builder checks source syntax and recordings, without invoking tr. -/

namespace Pipeline.Surface.Tr.Fragment.Families.Boolean
open _root_.Surface TypedTLA Preservation

def Leaf (id : Nat) (cx : Cx) (e : SExpr) : Nat → Prop
  | 0 => False
  | k+1 => (Builder.scalar id "n" cx Γ [] .bool 16 k e).isSome = true

theorem leafSound {s id cx e n} (layout : Preservation.Layout s id cx "n")
    (h : Leaf id cx e n) :
    ∃ t, ∀ fuel ≥ n, trAt fuel .empty Γ cx .bool e = .ok t := by
  cases n with
  | zero => exact False.elim h
  | succ k =>
    obtain ⟨t,guard⟩ := ((Builder.scalar id "n" cx Γ [] .bool 16 k e).get h).down
    refine ⟨t,fun fuel enough => ?_⟩
    obtain ⟨extra,rfl⟩ := Nat.exists_eq_add_of_le enough
    rw [Nat.add_comm, ← Nat.add_assoc, trAt.eq_def]
    change (do let u ← tr (extra+k) .empty Γ cx e; u.at .bool "an expression") = _
    rw [ScalarAt.translate guard layout extra]
    rfl

/-- Give both children the entire remaining budget. Refuse an internal
coercion or a leaf outside the scalar grammar. -/
def certify (id : Nat) (cx : Cx) : (fuel : Nat) → (e : SExpr) →
    Builder.Checked (Formula cx (Leaf id cx) e fuel)
  | k+3, .mk (.binary .or x y) sp =>
    if plain : cx.wantAtRec cx.unit sp = none then
      match certify id cx k x, certify id cx k y with
      | some a, some b => some ⟨by simpa only [Nat.max_self] using Formula.disj plain a.down b.down⟩
      | _, _ => none
    else none
  | k+3, .mk (.binary .implies x y) sp =>
    if plain : cx.wantAtRec cx.unit sp = none then
      match certify id cx k x, certify id cx k y with
      | some a, some b => some ⟨by simpa only [Nat.max_self] using Formula.impl plain a.down b.down⟩
      | _, _ => none
    else none
  | k+1, e =>
    if h : (Builder.scalar id "n" cx Γ [] .bool 16 k e).isSome = true then some ⟨.atom h⟩
    else none
  | 0, _ => none

def Tests : Whole.Grammar := fun p b e =>
  Whole.Tests p b e ∨ (certify p.id (Whole.context p b) 999 e).isSome = true

theorem sound : Whole.TestsSound Tests := by
  intro g m p b e v h
  rcases h with old | accepted
  · exact Whole.testsSound v old
  have tree := ((certify p.id (Whole.context p b) 999 e).get accepted).down
  obtain ⟨t,hit⟩ := tree.translate (fun _ _ => leafSound (v.layout b))
  exact ⟨t,hit 999 (Nat.le_refl _)⟩

theorem complete {g m p} (v : Whole.Valid g m p) (h : Whole.Covered Whole.Actions Tests p) :
    Whole.Translates g m p.src :=
  Whole.complete Whole.actionsSound sound v h

/-- A comparison of these two grammars needs no body search on a graph
rejected by the common necessary condition. -/
theorem excluded {g m} (refused : Whole.firstRefusal g m ≠ none) :
    ¬ ∃ p, Whole.Valid g m p ∧
      (Whole.Covered Whole.Actions Whole.Tests p ∨ Whole.Covered Whole.Actions Tests p) := by
  rintro ⟨_,v,_⟩
  exact refused (Whole.necessary v)

end Pipeline.Surface.Tr.Fragment.Families.Boolean
