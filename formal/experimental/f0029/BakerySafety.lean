import BakeryClosure

namespace F0029.Cohort.Bakery
open Machine TypedTLA Pipeline Pipeline.SymEval
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def member (v : Val) := B (decide (v ∈ procs))
def inNums (z : Int) := B (decide (Val.int z ∈ nums))
def inProcs (v : Val) : EvalRes := match v with
  | .set xs => andR (B true) (every member (sortVals xs))
  | _ => .err

def checkedRanges (a b : Cell) :=
  andR (two (inNums a.num) (inNums b.num)) <| andR (B true) <|
    andR (two (inProcs (todo false a)) (inProcs (todo true b))) <|
    andR (two (inNums a.high) (inNums b.high)) <|
    andR (two (member (target false a)) (member (target true b))) (B true)

def apart (a b : Cell) := impR (B true) (notR (andR (atPc a .cs) (atPc b .cs)))
def mutex (a b : Cell) :=
  two (two (B true) (apart a b)) (two (apart b a) (B true))

theorem checks (a b : Cell) : tickets.source.observations (state a b) =
    [checkedRanges a b,mutex a b,test (state a b)] := by kernel_rfl

theorem num_ok {z} (lo : 0 ≤ z) (hi : z ≤ 2) : inNums z = B true := by
  have h : z = 0 ∨ z = 1 ∨ z = 2 := by omega
  rcases h with rfl | rfl | rfl <;> decide

theorem procs_ok (i : Bool) (a : Cell) :
    inProcs (todo i a) = B true ∧ member (target i a) = B true := by
  obtain ⟨n,f,x,y,h,q,c⟩ := a
  cases i <;> cases x <;> cases y <;> cases q <;> exact ⟨rfl,rfl⟩

variable {a b : Cell}

theorem ranges_ok (h : Inv false a b) : checkedRanges a b = B true := by
  obtain ⟨a₁,a₂,a₃,a₄⟩ := h.active
  obtain ⟨b₁,b₂,b₃,b₄⟩ := h.stationary
  simp only [checkedRanges,num_ok a₁ a₂,num_ok a₃ a₄,num_ok b₁ b₂,num_ok b₃ b₄,
    (procs_ok _ _).1,(procs_ok _ _).2,two_eq,andB]
  rfl

theorem mutex_ok (h : Inv false a b) : mutex a b = B true := by
  have left := h.here
  by_cases x : a.pc = .cs
  · have y : b.pc ≠ .cs := by
      intro e
      simp [localInv,x,before,waitsFor,e] at left
    simp [mutex,apart,tag_eq,x,y,andB,negB,impB,two_eq]
  · simp [mutex,apart,tag_eq,x,andB,negB,impB,two_eq]

theorem observed (h : Inv false a b) :
    tickets.source.observations (state a b) = [B true,B true,B true] := by
  rw [checks,ranges_ok h,mutex_ok h,filter_eq,h.here]
  have other : localInv true b a = true := h.there
  rw [other]
  rfl

theorem reachable {v : Val} (h : Reachable tickets.source.starts tickets.source.follows v) :
    Valid v := by
  induction h with
  | init hi => exact starts.2 _ hi
  | step _ next ih =>
    rcases next with step | rfl
    · obtain ⟨x,y,inv,rfl⟩ := ih
      exact (closure inv).2 _ step
    · exact ih

theorem source_safe : tickets.source.safe := by
  have ha : tickets.source.assumptions = [B true,B true] := by kernel_rfl
  have off : tickets.source.frame.header.deadlock = false := by kernel_rfl
  obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil _ bakery_draws.1
  refine ⟨by simp [ha,B],starts.1,⟨p.2,(bakery_draws.2 p hp).1⟩,?_⟩
  intro v reach
  obtain ⟨x,y,h,rfl⟩ := reachable reach
  exact ⟨(closure h).1,by simp [observed h,B],by simp [off]⟩

theorem bakery_safe : Prepared tickets
    ["N","MAX_NAT"] ["n_is_natural","max_nat_is_natural"] ["mutual_exclusion","iinv"] 1 false ∧
    Safe tickets.model ∧ tickets.source.safe :=
  ⟨tickets_prepared,tickets.safe_iff.mpr source_safe,source_safe⟩

#print axioms filter_eq
#print axioms observed
#print axioms reachable
#print axioms bakery_safe
end F0029.Cohort.Bakery
