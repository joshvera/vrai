import Pipeline.Surface.Tr.FragmentRecording

/-! # Experimental F0019 / #248, branching Boolean expressions

The index bounds recursion by height. The recording list is in reverse
execution order because saveBools folds from the right.
-/

namespace Pipeline.Surface.Tr.Fragment
open _root_.Surface _root_.Surface.Check

inductive BoolTree : _root_.Surface.Expr → List Span → Nat → Prop where
  | lit (b : Bool) (sp : Span) : BoolTree (.mk (.bool b) sp) [sp] 1
  | neg {e ps n} (sp : Span) (child : BoolTree e ps n) :
      BoolTree (.mk (.unary .not e) sp) (sp :: ps) (n+1)
  | group {e ps n} (sp outer : Span) (child : BoolTree e ps n) :
      BoolTree (.mk (.block (.mk [] e outer)) sp) (sp :: ps) (n+1)
  | equal {l r ls rs a b} (sp : Span) (left : BoolTree l ls a) (right : BoolTree r rs b) :
      BoolTree (.mk (.binary .eq l r) sp) (sp :: (rs ++ ls)) (max a b + 1)

namespace BoolTree
variable {e : _root_.Surface.Expr} {ps : List Span} {n : Nat}

theorem inside (tree : BoolTree e ps n) {outer} (ok : Syntax.Located outer e) :
    ∀ p ∈ ps, Syntax.Inside outer p := by
  induction tree with
  | lit => exact List.forall_mem_singleton.mpr ok.span
  | neg _ _ ih => exact List.forall_mem_cons.mpr ⟨ok.span, ih ok.unary⟩
  | group _ _ _ ih => exact List.forall_mem_cons.mpr ⟨ok.span, ih ok.group⟩
  | @equal l r _ _ _ _ _ _ _ il ir =>
    cases l
    cases r
    obtain ⟨left,right,_⟩ := ok.binary
    exact List.forall_mem_cons.mpr ⟨ok.span, List.forall_mem_append.mpr ⟨ir right, il left⟩⟩

theorem closed (tree : BoolTree e ps n) (d : Nat) : needsContext d e = false := by
  induction tree generalizing d with
  | group _ _ _ ih => cases d with
    | zero => rfl
    | succ d => exact ih d
  | _ => cases d <;> rfl

theorem bound (tree : BoolTree e ps n) {s method d env action want t}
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
  | equal _ left _ il ir =>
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

end BoolTree
end Pipeline.Surface.Tr.Fragment
