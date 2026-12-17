import Pipeline.Surface.Tr.Whole.Records.BodyHistory

/-! F0019, #440. Eliminate the checker's bounded else-if loop.
The depth on a sibling check stays fixed. Each branch has its own
intermediate states, including the effects of checking its condition. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory (bindRun)

private def chain (d : Nat) (state : Check.Ty) (e : Expr) (rounds : List Nat) : Check.M Unit := do
  let mut cur := e
  let mut loopDone := false
  for _ in rounds do
    match cur.k with
    | .if_ c t o =>
      let _ ← Check.exprAt d c (some .bool)
      Check.stepBlockAt d t state
      let some o := o | Check.err cur.sp "an action's `if` needs an `else`; for a guard, write `require`"
      cur := o
    | _ => do loopDone := true; break
  unless loopDone do throw { span := default, msg := "check: a loop ran past checkDepth rounds" }
  Check.stepBranchAt d cur state

variable {d : Nat} {state : Check.Ty} {b z : St}
  {c : Expr} {yes : Block} {o : Option Expr} {sp : Span}

private theorem stepChain :
    Check.stepAt (d+1) (.mk (.if_ c yes o) sp) state =
      chain d state (.mk (.if_ c yes o) sp) (List.range' 0 checkDepth) := by
  rw [Check.stepAt.eq_def]
  dsimp only [Expr.k]
  erw [Std.Legacy.Range.forIn_eq_forIn_range']
  rfl

def NonIf (e : Expr) : Prop := match e.k with
  | .if_ .. => False
  | _ => True

private theorem chainInduction {P : St → Expr → Prop} {e : Expr} {rounds : List Nat}
    (run : (chain d state e rounds).run b = .ok ((),z))
    (last : ∀ u x, NonIf x → (Check.stepBranchAt d x state).run u = .ok ((),z) → P u x)
    (branch : ∀ u t no (block : Block) sp v m a,
      (Check.exprAt d t (some .bool)).run u = .ok (v,m) →
      (Check.stepBlockAt d block state).run m = .ok ((),a) →
      P a no → P u (.mk (.if_ t block (some no)) sp)) : P b e := by
  induction rounds generalizing b e with
  | nil =>
    simp only [chain,List.forIn_nil,pure_bind] at run
    contradiction
  | cons i is ih =>
    simp only [chain,List.forIn_cons,bind_assoc] at run
    obtain ⟨a,m,h,rest⟩ := bindRun run
    split at h
    · rename_i t block opt he
      obtain ⟨v,u,test,h⟩ := bindRun h
      obtain ⟨_,w,body,h⟩ := bindRun h
      cases opt with
      | none => contradiction
      | some no =>
        cases h
        cases e
        cases he
        exact branch _ _ _ _ _ v u _ test body (ih rest)
    · rename_i other
      cases h
      apply last _ _ _ rest
      unfold NonIf
      split
      · rename_i eq
        exact other _ _ _ eq
      · trivial

theorem stepIfInduction {P : St → Expr → Prop}
    (run : (Check.stepAt (d+1) (.mk (.if_ c yes o) sp) state).run b = .ok ((),z))
    (last : ∀ u x, NonIf x → (Check.stepBranchAt d x state).run u = .ok ((),z) → P u x)
    (branch : ∀ u t no (block : Block) pos v m a,
      (Check.exprAt d t (some .bool)).run u = .ok (v,m) →
      (Check.stepBlockAt d block state).run m = .ok ((),a) →
      P a no → P u (.mk (.if_ t block (some no)) pos)) : P b (.mk (.if_ c yes o) sp) := by
  rw [stepChain] at run
  exact chainInduction run last branch

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
