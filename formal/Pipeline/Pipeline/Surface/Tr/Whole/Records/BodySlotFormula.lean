import Pipeline.Surface.Tr.Whole.Records.BodySlotStep
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Slots
open _root_.Surface
open _root_.Surface.Check (St M)
open BodyHistory (bindRun)

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

variable {k : Focus} {u : Nat}

theorem Safe.stateFormulaAt n t sp : Safe k (Check.stateFormulaAt n t sp) := by
  induction n generalizing t k <;> rw [Check.stateFormulaAt.eq_def] <;> dsimp only <;> checker_slots

theorem Safe.historyPredicateAt n t sp : Safe k (Check.historyPredicateAt n t sp) := by
  induction n generalizing t k <;> rw [Check.historyPredicateAt.eq_def] <;> dsimp only <;> checker_slots

theorem Safe.stateFormula a b : Safe k (Check.stateFormula a b) := by
  unfold Check.stateFormula
  checker_slots

theorem Safe.historyPredicate a b : Safe k (Check.historyPredicate a b) := by
  unfold Check.historyPredicate
  checker_slots

theorem Safe.branchingOp a b c : Safe k (Check.branchingOp a b c) := by
  unfold Check.branchingOp
  checker_slots

theorem Safe.captures a : Safe k (Check.captures a) := by
  unfold Check.captures
  checker_slots

theorem Safe.liftFn a b c d e (_a : Good k a) (_b : Good k b) : Safe k (Check.liftFn a b c d e) := by
  unfold Check.liftFn
  checker_slots

theorem Safe.liftAction a b c (_a : Good k a) (_b : Good k b) : Safe k (Check.liftAction a b c) := by
  unfold Check.liftAction
  checker_slots

structure Formula (n : Nat) : Prop where
  fairnessInAt : ∀ {k : Focus} {u : Nat} a b c, Good (k.home u) a → Safe (k.home u) (Check.fairnessInAt n a b c)
  temporalAt : ∀ {k : Focus} {u : Nat} a b c d e, Good (k.home u) a → Safe (k.home u) (Check.temporalAt n a b c d e)
  fairAt : ∀ {k : Focus} {u : Nat} a b c, Good (k.home u) a → Safe (k.home u) (Check.fairAt n a b c)

private theorem advance_fairnessInAt {n} (_ih : Formula n) a b c (_a : Good (k.home u) a) : Safe (k.home u) (Check.fairnessInAt (n+1) a b c) := by
  rw [Check.fairnessInAt.eq_def]
  dsimp only
  checker_slots

private theorem advance_temporalAt {n} (_ih : Formula n) a b c d e (_a : Good (k.home u) a) : Safe (k.home u) (Check.temporalAt (n+1) a b c d e) := by
  rw [Check.temporalAt.eq_def]
  dsimp only
  checker_slots

private theorem advance_fairAt {n} (_ih : Formula n) a b c (_a : Good (k.home u) a) : Safe (k.home u) (Check.fairAt (n+1) a b c) := by
  rw [Check.fairAt.eq_def]
  dsimp only
  checker_slots

private theorem formula (n : Nat) : Formula n := by
  induction n with
  | zero => constructor <;> intros <;> first
      | (rw [Check.fairnessInAt.eq_def]; dsimp only; checker_slots)
      | (rw [Check.temporalAt.eq_def]; dsimp only; checker_slots)
      | (rw [Check.fairAt.eq_def]; dsimp only; checker_slots)
  | succ n ih => exact ⟨advance_fairnessInAt ih,advance_temporalAt ih,advance_fairAt ih⟩

theorem Safe.fairnessIn a b c (_a : Good (k.home u) a) : Safe (k.home u) (Check.fairnessIn a b c) :=
  (formula checkDepth).fairnessInAt a b c _a

theorem Safe.temporal a b c d e (_a : Good (k.home u) a) : Safe (k.home u) (Check.temporal a b c d e) :=
  (formula checkDepth).temporalAt a b c d e _a

theorem Safe.fair a b c (_a : Good (k.home u) a) : Safe (k.home u) (Check.fair a b c) :=
  (formula checkDepth).fairAt a b c _a

theorem Safe.callable a b (_a : Good k a) : Safe k (Check.callable a b) := by
  unfold Check.callable
  checker_slots

theorem Safe.findSpec a : Safe k (Check.findSpec a) := by
  unfold Check.findSpec
  checker_slots


end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Slots
