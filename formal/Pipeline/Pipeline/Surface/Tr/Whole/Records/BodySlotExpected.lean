import Pipeline.Surface.Tr.Whole.Records.BodySlotScope

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Slots
open _root_.Surface
open BodyLimits.Occurrence

open _root_.Surface.Check (St M)
variable {ρ : SlotRole}
variable {k : FocusFor ρ}

theorem Safe.expectedV (a : Expr) b c (_sp : k.clear a.sp) :
    Safe k (Check.expectedV a b c) := by
  unfold Check.expectedV
  checker_slots
theorem Safe.expectedInt (a : Expr) b :
    Safe k (Check.expectedV a b (some (Check.probeTy .int))) := by
  have no : Check.narrowsToNat b.ty (Check.probeTy .int) = false := by
    unfold Check.narrowsToNat
    exact Bool.and_false _
  simp only [Check.expectedV, no, Bool.false_and, Bool.false_eq_true, ite_false]
  checker_slots

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Slots
