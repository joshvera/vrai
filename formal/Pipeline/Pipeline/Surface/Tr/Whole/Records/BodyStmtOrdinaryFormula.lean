import Pipeline.Surface.Tr.Whole.Records.BodyStmtOrdinaryStep

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Ordinary
open _root_.Surface
open BodyHistory (bindRun bindResult okBind)
open BodyHistory.Slots (Mode)
open _root_.Surface.Check (St M)

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

variable {k : Focus} {u : Nat}

theorem Safe.stateFormulaAt n t sp : Safe k (Check.stateFormulaAt n t sp) := by
  induction n generalizing t k <;> rw [Check.stateFormulaAt.eq_def] <;> dsimp only <;> ordinary_writes

theorem Safe.historyPredicateAt n t sp : Safe k (Check.historyPredicateAt n t sp) := by
  induction n generalizing t k <;> rw [Check.historyPredicateAt.eq_def] <;> dsimp only <;> ordinary_writes

theorem Safe.stateFormula a b : Safe k (Check.stateFormula a b) := by
  unfold Check.stateFormula
  ordinary_writes

theorem Safe.historyPredicate a b : Safe k (Check.historyPredicate a b) := by
  unfold Check.historyPredicate
  ordinary_writes

theorem Safe.branchingOp a b c : Safe k (Check.branchingOp a b c) := by
  unfold Check.branchingOp
  ordinary_writes

theorem Safe.captures a : Safe k (Check.captures a) := by
  unfold Check.captures
  ordinary_writes

theorem Safe.liftFn a b c d e (_a : Good k a) (_b : Good k b) : Safe k (Check.liftFn a b c d e) := by
  unfold Check.liftFn
  ordinary_writes

theorem Safe.liftAction a b c (_a : Good k a) (_b : Good k b) : Safe k (Check.liftAction a b c) := by
  unfold Check.liftAction
  ordinary_writes

structure Formula (n : Nat) : Prop where
  fairnessInAt : ∀ {k : Focus} {u : Nat} a b c, Good (k.home u) a → Safe (k.home u) (Check.fairnessInAt n a b c)
  temporalAt : ∀ {k : Focus} {u : Nat} a b c d e, Good (k.home u) a → Safe (k.home u) (Check.temporalAt n a b c d e)
  fairAt : ∀ {k : Focus} {u : Nat} a b c, Good (k.home u) a → Safe (k.home u) (Check.fairAt n a b c)

private theorem advance_fairnessInAt {n} (_ih : Formula n) a b c (_a : Good (k.home u) a) : Safe (k.home u) (Check.fairnessInAt (n+1) a b c) := by
  rw [Check.fairnessInAt.eq_def]
  dsimp only
  ordinary_writes

private theorem advance_temporalAt {n} (_ih : Formula n) a b c d e (_a : Good (k.home u) a) : Safe (k.home u) (Check.temporalAt (n+1) a b c d e) := by
  rw [Check.temporalAt.eq_def]
  dsimp only
  ordinary_writes

private theorem advance_fairAt {n} (_ih : Formula n) a b c (_a : Good (k.home u) a) : Safe (k.home u) (Check.fairAt (n+1) a b c) := by
  rw [Check.fairAt.eq_def]
  dsimp only
  ordinary_writes

private theorem formula (n : Nat) : Formula n := by
  induction n with
  | zero => constructor <;> intros <;> first
      | (rw [Check.fairnessInAt.eq_def]; dsimp only; ordinary_writes)
      | (rw [Check.temporalAt.eq_def]; dsimp only; ordinary_writes)
      | (rw [Check.fairAt.eq_def]; dsimp only; ordinary_writes)
  | succ n ih => exact ⟨advance_fairnessInAt ih,advance_temporalAt ih,advance_fairAt ih⟩

theorem Safe.fairnessIn a b c (_a : Good (k.home u) a) : Safe (k.home u) (Check.fairnessIn a b c) :=
  (formula checkDepth).fairnessInAt a b c _a

theorem Safe.temporal a b c d e (_a : Good (k.home u) a) : Safe (k.home u) (Check.temporal a b c d e) :=
  (formula checkDepth).temporalAt a b c d e _a

theorem Safe.fair a b c (_a : Good (k.home u) a) : Safe (k.home u) (Check.fair a b c) :=
  (formula checkDepth).fairAt a b c _a

theorem Safe.callable a b (_a : Good k a) : Safe k (Check.callable a b) := by
  unfold Check.callable
  ordinary_writes

theorem Safe.findSpec a : Safe k (Check.findSpec a) := by
  unfold Check.findSpec
  ordinary_writes

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Ordinary
