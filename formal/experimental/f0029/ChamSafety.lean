import ChamClosure

namespace F0029.Cohort.Cham
open Machine TypedTLA Pipeline Pipeline.SymEval
set_option maxRecDepth 32768
set_option maxHeartbeats 48000000

theorem reachable {v : Val} (h : Reachable game.source.starts game.source.follows v) :
    Valid v := by
  induction h with
  | init hi => exact starts.1.2 _ hi
  | step _ next ih =>
    rcases next with move | rfl
    · obtain ⟨w,inv,rfl⟩ := ih
      exact (closure inv).2 _ move
    · exact ih

theorem source_safe : game.source.safe := by
  have ha : game.source.assumptions = [B true] := by kernel_rfl
  have off : game.source.frame.header.deadlock = false := by kernel_rfl
  refine ⟨by simp [ha,B],starts.1.1,List.exists_mem_of_ne_nil _ starts.2,?_⟩
  intro v reach
  obtain ⟨w,h,rfl⟩ := reachable reach
  exact ⟨(closure h).1,by simp [observed h,B],by simp [off]⟩

theorem chameneos_safe :
    Prepared game ["N","M"] ["n_and_m_are_positive"] ["sum_met"] 1 false ∧
    Safe game.model ∧ game.source.safe :=
  ⟨prepared,game.safe_iff.mpr source_safe,source_safe⟩

#print axioms reachable
#print axioms chameneos_safe
end F0029.Cohort.Cham
