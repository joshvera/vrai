import Pipeline.Surface.Tr.Expr
import Std.Do
import Std.Tactic.Do

/-! F0019, #248. Ordinary Boolean expressions, including guards.
The checker may flatten a disjunction, so no intermediate type recording
is required. Neither operator selects a bit-vector overload. -/

namespace Pipeline.Surface.Tr.Fragment.Families.Boolean
open _root_.Surface TypedTLA Std.Do

variable {Φ : FnTyEnv} {Δ : TyEnv} {cx : Cx} {k : Nat} {l r : SExpr} {sp : Span}
  {a b : Tm Φ Δ .bool}

private theorem spec {α : Type} {p : E α} {y : α} (hit : p = .ok y)
    (Q : PostCond α (.except String .pure)) : Triple p (Q.1 y) Q := by
  rw [hit]
  exact fun h => h

private theorem success {α : Type} {p : E α} {y : α}
    (wp : ⦃⌜True⌝⦄ p ⦃⇓ z => ⌜z = y⌝⦄) : p = .ok y := by
  cases p with
  | ok t => exact congrArg Except.ok (show t = y from wp trivial)
  | error _ => exact False.elim (wp trivial)

set_option linter.deprecated.syntax false in
theorem disjunction (plain : cx.wantAtRec cx.unit sp = none)
    (left : trAt k Φ Δ cx .bool l = .ok a) (right : trAt k Φ Δ cx .bool r = .ok b) :
    tr (k+2) Φ Δ cx (.mk (.binary .or l r) sp) = .ok ⟨.bool,Tm.or a b⟩ := by
  have hl := spec left
  have hr := spec right
  rw [tr,plain,trBinary]
  cases (bvAt cx l.sp <|> bvAt cx r.sp) with
  | none => apply success; mvcgen [hl,hr] <;> rfl
  | some w => cases w; apply success; mvcgen [hl,hr] <;> rfl

set_option linter.deprecated.syntax false in
theorem implication (plain : cx.wantAtRec cx.unit sp = none)
    (left : trAt k Φ Δ cx .bool l = .ok a) (right : trAt k Φ Δ cx .bool r = .ok b) :
    tr (k+2) Φ Δ cx (.mk (.binary .implies l r) sp) = .ok ⟨.bool,Tm.imp a b⟩ := by
  have hl := spec left
  have hr := spec right
  rw [tr,plain,trBinary]
  cases (bvAt cx l.sp <|> bvAt cx r.sp) with
  | none => apply success; mvcgen [hl,hr] <;> rfl
  | some w => cases w; apply success; mvcgen [hl,hr] <;> rfl

/-- A source tree parameterized by the caller's leaf judgment and its
trAt budget. Each internal edge descends through trAt, tr and trBinary. -/
inductive Formula (cx : Cx) (leaf : SExpr → Nat → Prop) : SExpr → Nat → Prop where
  | atom {e n} : leaf e n → Formula cx leaf e n
  | disj {s x y i j} : cx.wantAtRec cx.unit s = none →
      Formula cx leaf x i → Formula cx leaf y j →
      Formula cx leaf (.mk (.binary .or x y) s) (max i j + 3)
  | impl {s x y i j} : cx.wantAtRec cx.unit s = none →
      Formula cx leaf x i → Formula cx leaf y j →
      Formula cx leaf (.mk (.binary .implies x y) s) (max i j + 3)

private theorem above {i j} {e : SExpr} {t : Tm Φ Δ .bool}
    (ha : ∀ fuel ≥ i, trAt fuel Φ Δ cx .bool l = .ok a)
    (hb : ∀ fuel ≥ j, trAt fuel Φ Δ cx .bool r = .ok b)
    (rule : ∀ k, trAt k Φ Δ cx .bool l = .ok a → trAt k Φ Δ cx .bool r = .ok b →
      tr (k+2) Φ Δ cx e = .ok ⟨.bool,t⟩) :
    ∀ fuel ≥ max i j + 3, trAt fuel Φ Δ cx .bool e = .ok t := by
  intro fuel bound
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ fuel by omega)
  rw [Nat.add_comm 3]
  simp only [trAt.eq_def, rule k (ha k (by omega)) (hb k (by omega))]
  rfl

theorem Formula.translate {leaf : SExpr → Nat → Prop} {e n}
    (tree : Formula cx leaf e n)
    (atoms : ∀ x i, leaf x i → ∃ t, ∀ fuel ≥ i, trAt fuel Φ Δ cx .bool x = .ok t) :
    ∃ t, ∀ fuel ≥ n, trAt fuel Φ Δ cx .bool e = .ok t := by
  induction tree with
  | atom h => exact atoms _ _ h
  | disj plain _ _ il ir =>
    obtain ⟨a,ha⟩ := il
    obtain ⟨b,hb⟩ := ir
    exact ⟨Tm.or a b,above ha hb fun _ => disjunction plain⟩
  | impl plain _ _ il ir =>
    obtain ⟨a,ha⟩ := il
    obtain ⟨b,hb⟩ := ir
    exact ⟨Tm.imp a b,above ha hb fun _ => implication plain⟩

end Pipeline.Surface.Tr.Fragment.Families.Boolean
