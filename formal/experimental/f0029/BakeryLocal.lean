import BakeryTest

namespace F0029.Cohort.Bakery
open Machine TypedTLA Pipeline Pipeline.SymEval
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

theorem tag_eq (a : Cell) (p : Pc) : atPc a p = B (decide (a.pc = p)) := by
  obtain ⟨n,f,x,y,h,q,c⟩ := a
  cases c <;> cases p <;> rfl

theorem single_eq (p) : single (B p) = B p := by cases p <;> rfl
theorem two_eq (p q) : two (B p) (B q) = B (p && q) := by cases p <;> cases q <;> rfl

theorem side_eq (i : Bool) (a b : Cell) : side i a b = B (localInv i a b) := by
  obtain ⟨e,f,g,h⟩ := basic i a b
  unfold side
  simp only [e,f,g,h,waiting_eq,scan_eq,cs_eq,numZero,int_eq,scanR,large,tag_eq,
    before_eq,(has_eq _ _).1,(has_eq _ _).2,negB,andB,orB,impB,single_eq,Bool.false_or]
  cases a with
  | mk n flag own pending high other pc =>
    cases other <;> cases pending <;> simp only [Bool.false_eq_true,↓reduceIte,
      andB,impB] <;> cases pc <;>
      simp [localInv,needed,waiting,choosing,scanned]

theorem filter_eq (a b : Cell) : test (state a b) =
    B (localInv false a b && localInv true b a) := by
  rw [test_eq,side_eq,side_eq,two_eq]

end F0029.Cohort.Bakery
