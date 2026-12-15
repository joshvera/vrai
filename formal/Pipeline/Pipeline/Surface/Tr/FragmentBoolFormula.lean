import Pipeline.Surface.Tr.FragmentRecording

/-! # Experimental F0019 / #248, Boolean formulas with conjunction -/

namespace Pipeline.Surface.Tr.Fragment
open _root_.Surface _root_.Surface.Check

/-- The lists index recordings in reverse execution order, first for a
standalone expression, then for its use as the left operand of &&.
Only a conjunction loses its root in that second position. -/
inductive BoolFormula : _root_.Surface.Expr → List Span → List Span → Nat → Prop where
  | lit (b : Bool) (sp : Span) : BoolFormula (.mk (.bool b) sp) [sp] [sp] 1
  | neg {e ps qs n} (sp : Span) (child : BoolFormula e ps qs n) :
      BoolFormula (.mk (.unary .not e) sp) (sp :: ps) (sp :: ps) (n+1)
  | group {e ps qs n} (sp outer : Span) (child : BoolFormula e ps qs n) :
      BoolFormula (.mk (.block (.mk [] e outer)) sp) (sp :: ps) (sp :: ps) (n+1)
  | equal {l r ls rs lf rf a b} (sp : Span)
      (left : BoolFormula l ls lf a) (right : BoolFormula r rs rf b) :
      BoolFormula (.mk (.binary .eq l r) sp) (sp :: (rs ++ ls)) (sp :: (rs ++ ls)) (max a b + 1)
  | conj {l r ls rs lf rf a b} (sp : Span)
      (left : BoolFormula l ls lf a) (right : BoolFormula r rs rf b) :
      BoolFormula (.mk (.binary .and l r) sp) (sp :: (rs ++ lf)) (rs ++ lf) (max a b + 1)

namespace BoolFormula
variable {e : _root_.Surface.Expr} {ps qs : List Span} {n : Nat}

theorem inside (tree : BoolFormula e ps qs n) {outer} (ok : Syntax.Located outer e) :
    (∀ p ∈ ps, Syntax.Inside outer p) ∧ (∀ p ∈ qs, Syntax.Inside outer p) := by
  induction tree with
  | lit => exact ⟨List.forall_mem_singleton.mpr ok.span, List.forall_mem_singleton.mpr ok.span⟩
  | neg _ _ ih =>
    have a := List.forall_mem_cons.mpr ⟨ok.span, (ih ok.unary).1⟩
    exact ⟨a,a⟩
  | group _ _ _ ih =>
    have a := List.forall_mem_cons.mpr ⟨ok.span, (ih ok.group).1⟩
    exact ⟨a,a⟩
  | @equal l r _ _ _ _ _ _ _ _ _ il ir =>
    cases l
    cases r
    obtain ⟨left,right,_⟩ := ok.binary
    have rest := List.forall_mem_append.mpr ⟨(ir right).1, (il left).1⟩
    exact ⟨List.forall_mem_cons.mpr ⟨ok.span, rest⟩, List.forall_mem_cons.mpr ⟨ok.span, rest⟩⟩
  | @conj l r _ _ _ _ _ _ _ _ _ il ir =>
    cases l
    cases r
    obtain ⟨left,right,_⟩ := ok.binary
    have rest := List.forall_mem_append.mpr ⟨(ir right).1, (il left).2⟩
    exact ⟨List.forall_mem_cons.mpr ⟨ok.span, rest⟩, rest⟩

theorem closed (tree : BoolFormula e ps qs n) (d : Nat) : needsContext d e = false := by
  induction tree generalizing d with
  | group _ _ _ ih => cases d with
    | zero => rfl
    | succ d => exact ih d
  | _ => cases d <;> rfl

theorem bound (tree : BoolFormula e ps qs n) {s method d env action want t}
    (typed : expr s method d env action want e = some t) : n ≤ d ∧ t.ty = .bool := by
  induction tree generalizing d action want t with
  | lit =>
    cases d with
    | zero => contradiction
    | succ d =>
      rw [expr] at typed
      cases typed
      exact ⟨Nat.succ_pos _, rfl⟩
  | neg _ _ ih =>
    cases d with
    | zero => contradiction
    | succ d =>
      rw [expr] at typed
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at typed
      obtain ⟨_, sub, _, _, rfl⟩ := typed
      exact ⟨Nat.succ_le_succ (ih sub).1, rfl⟩
  | group _ _ _ ih =>
    cases d with
    | zero => contradiction
    | succ d =>
      rw [expr] at typed
      simp only [block, List.forIn_nil, pure, Option.bind_eq_bind, Option.bind_some,
        Option.bind_eq_some_iff, Option.some.injEq] at typed
      obtain ⟨_, ⟨_, sub, rfl⟩, rfl⟩ := typed
      exact ⟨Nat.succ_le_succ (ih sub).1, (ih sub).2⟩
  | equal _ left _ il ir | conj _ left _ il ir =>
    cases d with
    | zero => contradiction
    | succ d =>
      rw [expr] at typed
      simp only [left.closed, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at typed
      obtain ⟨l, hl, r, hr, _, rfl, _, op, rfl⟩ := typed
      have a := il hl
      have b := ir hr
      simp only [a.2, b.2] at op
      cases op
      exact ⟨Nat.succ_le_succ (Nat.max_le.mpr ⟨a.1, b.1⟩), rfl⟩

end BoolFormula
end Pipeline.Surface.Tr.Fragment
