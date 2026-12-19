import Pipeline.Surface.Tr.Whole.Records.BodySlotCore

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Slots
open _root_.Surface
open BodyLimits.Occurrence
open _root_.Surface.Check (St M)

set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

private theorem deadInner {a : Expr} {n b} {ρ : SlotRole} {k : FocusFor ρ} (bad : a.k = .hole) :
    Safe k (Check.exprInnerAt n a b) := by
  intro s _ v t h
  cases n with
  | zero => rw [Check.exprInnerAt] at h; contradiction
  | succ n =>
    rw [Check.exprInnerAt] at h
    obtain ⟨_,_,r,_⟩ := bindRun h
    cases n with
    | zero => rw [Check.exprBodyAt] at r; contradiction
    | succ n => rw [Check.exprBodyAt.eq_def] at r; dsimp only at r; rw [bad] at r; contradiction

private theorem deadExpr {a : Expr} {n b} {ρ : SlotRole} {k : FocusFor ρ} (bad : a.k = .hole) :
    Safe k (Check.exprAt n a b) := by
  intro s hs v t h
  cases n with
  | zero => rw [Check.exprAt] at h; contradiction
  | succ n =>
    rw [Check.exprAt] at h
    obtain ⟨_,_,r,_⟩ := bindRun h
    cases n with
    | zero => rw [Check.exprInnerAt] at r; contradiction
    | succ n =>
      rw [Check.exprInnerAt] at r
      obtain ⟨_,_,r,_⟩ := bindRun r
      cases n with
      | zero => rw [Check.exprBodyAt] at r; contradiction
      | succ n => rw [Check.exprBodyAt.eq_def] at r; dsimp only at r; rw [bad] at r; contradiction

theorem advance_exprAt {n} {ρ : SlotRole} {k : FocusFor ρ} (_ih : Step n) a b (_a : Good k a) :
    Safe k (Check.exprAt (n+1) a b) := by
  by_cases bad : a.k = .hole
  · exact deadExpr bad
  have clear := _a.span bad
  rw [Check.exprAt.eq_def]
  try dsimp -zeta only
  checker_slots

theorem advance_exprInnerAt {n} {ρ : SlotRole} {k : FocusFor ρ} (_ih : Step n) a b (_a : Good k a) :
    Safe k (Check.exprInnerAt (n+1) a b) := by
  by_cases bad : a.k = .hole
  · exact deadInner bad
  have clear := _a.span bad
  rw [Check.exprInnerAt.eq_def]
  try dsimp -zeta only
  checker_slots

theorem advance_exprBodyAt {n} {ρ : SlotRole} {k : FocusFor ρ} (_ih : Step n) a b (_a : Good k a) :
    Safe k (Check.exprBodyAt (n+1) a b) := by
  rw [Check.exprBodyAt.eq_def]
  try dsimp -zeta only
  checker_slots

theorem advance_sameTypeAt {n} {ρ : SlotRole} {k : FocusFor ρ} (_ih : Step n) a b (_a : Good k a) :
    Safe k (Check.sameTypeAt (n+1) a b) := by
  rw [Check.sameTypeAt.eq_def]
  try dsimp -zeta only
  checker_slots

theorem advance_pathExprAt {n} {ρ : SlotRole} {k : FocusFor ρ} (_ih : Step n) a b
    (_name : k.named (Path.span a)) :
    Safe k (Check.pathExprAt (n+1) a b) := by
  rw [Check.pathExprAt.eq_def]
  try dsimp -zeta only
  checker_slots

theorem advance_resolveCtorAt {n} {ρ : SlotRole} {k : FocusFor ρ} (_ih : Step n) a b :
    Safe k (Check.resolveCtorAt (n+1) a b) := by
  rw [Check.resolveCtorAt.eq_def]
  try dsimp -zeta only
  checker_slots

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Slots
