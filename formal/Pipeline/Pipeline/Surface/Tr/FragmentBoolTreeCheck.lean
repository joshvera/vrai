import Pipeline.Surface.Tr.FragmentBoolTree
import Pipeline.Surface.Tr.FragmentAndChain

/-! # Experimental F0019 / #248, actual Boolean pair checking -/

namespace Pipeline.Surface.Tr.Fragment.BoolFormula
open _root_.Surface _root_.Surface.Check

variable {e : _root_.Surface.Expr} {ps qs : List Span} {n : Nat}

theorem context_free (tree : BoolFormula e ps qs n) {d : Nat} (depth : n ≤ d) (st : St) :
    (needsContextAt d e).run st = .ok (false, st) := by
  induction tree generalizing d with
  | group _ _ _ ih =>
    cases d with
    | zero => contradiction
    | succ d => exact ih (Nat.le_of_succ_le_succ depth)
  | _ => cases d <;> first | contradiction | rfl

private theorem ok_bind {α β : Type} {x : α} {k : α → Except Check.Diag β} :
    (Except.ok x >>= k) = k x := rfl

private theorem rhs {d : Nat} {st t : St}
    (inner : (exprInnerAt (d+2) e (some .bool)).run st = .ok ({ty := .bool}, t)) :
    (pairRhsAt (d+3) {ty := .bool} e).run st =
      .ok (({ty := .bool}, {ty := .bool}), t) := by
  have sib : siblingTy .bool = .bool := by rw [siblingTy.eq_def]
  have no : needsCoerce .bool .bool = false := by
    rw [needsCoerce.eq_def, ite_eq_left bool_refl.1]
  rw [pairRhsAt]
  simp only [sib, StateT.run_bind, inner, ok_bind, pairCheckedV, expectTy,
    compatible_self, no, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  rfl

private theorem equality {d : Nat} {l r : _root_.Surface.Expr} {st t : St}
    (sp : Span) {want} (context : want = none ∨ want = some Check.Ty.bool)
    (both : (pairAt (d+4) l r).run st = .ok (({ty := .bool}, {ty := .bool}), t)) :
    (exprBodyAt (d+7) (.mk (.binary .eq l r) sp) want).run st = .ok ({ty := .bool}, t) := by
  rw [exprBodyAt] <;> try solve | rcases context with rfl | rfl <;> simp
  simp only [Expr.k]
  simp only [binaryAt.eq_def, defaultBinaryAt.eq_def]
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, both, ok_bind]
  rw [binaryValuesAt]
  rfl

theorem equality_of_checks {d : Nat} {l r : _root_.Surface.Expr} {st mid t : St}
    (sp : Span) {want} (context : want = none ∨ want = some Check.Ty.bool)
    (lit : untypedLiteral l = false)
    (ctx : (needsContextAt checkDepth l).run st = .ok (false, st))
    (other : (needsContextAt checkDepth r).run st = .ok (false, st))
    (a : (exprAt (d+3) l none).run st = .ok ({ty := .bool}, mid))
    (b : (exprInnerAt (d+2) r (some .bool)).run mid = .ok ({ty := .bool}, t)) :
    (exprBodyAt (d+7) (.mk (.binary .eq l r) sp) want).run st = .ok ({ty := .bool}, t) := by
  apply equality sp context
  rw [pairAt]
  simp only [lit, Check.needsContext, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    StateT.run_bind, ctx, other, ok_bind, a, rhs b]

/-- Both entry points produce the same trace. Six extra layers per
level suffice even when the checker descends through pairRhsAt. -/
theorem runs (tree : BoolFormula e ps qs n) (small : n ≤ 16) :
    Direct e ps n ∧ Flat e qs n := by
  induction tree with
  | lit b sp =>
    apply terminal (by intro tail; rw [chain.go.eq_def] <;> rfl)
    intro st key d want slots fuel context
    apply BoolSlot.step (spans := []) (slots sp (by simp)) (by simp) context
    rw [exprBodyAt] <;> try solve | rcases context with rfl | rfl <;> simp
    rfl
  | neg sp _ ih =>
    apply terminal (by intro tail; rw [chain.go.eq_def] <;> rfl)
    intro st key d want slots fuel context
    obtain ⟨d,rfl⟩ : ∃ j, d = j+3 := ⟨d-3, by omega⟩
    obtain ⟨here,rest⟩ := List.forall_mem_cons.mp slots
    apply here.step (by simp) context
    have sub := ((ih (by omega)).1 (d := d) rest (by omega) (.inl rfl)).1
    rw [exprBodyAt] <;> try solve | rcases context with rfl | rfl <;> simp
    simp only [Expr.k, show (_root_.Surface.UnaryOp.not == .neg) = false by decide,
      Bool.false_eq_true, ↓reduceIte, StateT.run_bind, sub, ok_bind, expectTy,
      bool_refl.2, isBv]
    rfl
  | group sp outer _ ih =>
    apply terminal (by intro tail; rw [chain.go.eq_def] <;> rfl)
    intro st key d want slots fuel context
    obtain ⟨d,rfl⟩ : ∃ j, d = j+4 := ⟨d-4, by omega⟩
    obtain ⟨here,rest⟩ := List.forall_mem_cons.mp slots
    apply here.step (by simp) context
    rw [exprBodyAt] <;> try solve | rcases context with rfl | rfl <;> simp
    simp only [Expr.k]
    exact bool_group outer (fun _ h => ((ih (by omega)).1 (d := d) h (by omega) context).1) rest
  | @equal l r ls rs lf rf a b sp left right il ir =>
    apply terminal (by intro tail; rw [chain.go.eq_def] <;> rfl)
    intro st key d want slots fuel context
    obtain ⟨d,rfl⟩ : ∃ j, d = j+6 := ⟨d-6, by omega⟩
    obtain ⟨here,rest⟩ := List.forall_mem_cons.mp slots
    obtain ⟨sr,sl⟩ := List.forall_mem_append.mp rest
    have first := ((il (by omega)).1 (d := d) sl (by omega) (.inl rfl)).1
    have second := ((ir (by omega)).1 (d := d) (fun p hp => (sr p hp).after ls)
      (by omega) (.inr rfl)).2
    apply here.step (by simp) context
    have run := equality_of_checks sp context (by cases left <;> rfl)
      (left.context_free (by unfold checkDepth; omega) st)
      (right.context_free (by unfold checkDepth; omega) st) first second
    simpa only [saveBools, List.foldr_append] using run
  | conj sp _ _ il ir =>
    exact conjunction (il (by omega)).2 (ir (by omega)).1 sp

end Pipeline.Surface.Tr.Fragment.BoolFormula

namespace Pipeline.Surface.Tr.Fragment.BoolTree
open _root_.Surface _root_.Surface.Check

variable {e : _root_.Surface.Expr} {ps : List Span} {n : Nat}

theorem context_free (tree : BoolTree e ps n) {d : Nat} (depth : n ≤ d) (st : St) :
    (needsContextAt d e).run st = .ok (false, st) := by
  exact tree.formula.context_free depth st

theorem check (tree : BoolTree e ps n) (small : n ≤ 16) {st key d want}
    (slots : ∀ p ∈ ps, BoolSlot st key p) (fuel : 6 * n ≤ d)
    (context : want = none ∨ want = some Check.Ty.bool) :
    (exprAt (d+3) e want).run st = .ok ({ty := .bool}, saveBools st key ps) ∧
    (exprInnerAt (d+2) e want).run st = .ok ({ty := .bool}, saveBools st key ps) := by
  exact (tree.formula.runs small).1 slots fuel context

end Pipeline.Surface.Tr.Fragment.BoolTree
