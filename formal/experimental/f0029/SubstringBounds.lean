import SubstringPredicates

namespace F0029.Cohort.Substring.Booth
open Machine TypedTLA Pipeline Pipeline.SymEval
set_option maxRecDepth 32768
set_option maxHeartbeats 48000000

theorem finite (n : Nat) (h : n ≤ 8) :
    boxed (2 * (n : Int)) = .ok (.set (keys n)) := by
  have e : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem ban (p q : Bool) : andR (B p) (B q) = B (p && q) := by cases p <;> rfl
theorem bor (p q : Bool) : orR (B p) (B q) = B (p || q) := by cases p <;> rfl
theorem inv (p : Bool) : notR (B p) = B (!p) := rfl
theorem low (i j : Int) : lt (I i) (I j) = B (decide (i < j)) := rfl
theorem eq (i j : Int) : eqR (I i) (I j) = B (decide (Val.int i = .int j)) := rfl

theorem within_ok {i t k : Int} (h : (0 ≤ i ∧ i ≤ t) ∨ i = k) :
    within (I i) (I t) (I k) = B true := by
  simp only [within,low,inv,ban,eq,bor]
  congr 1
  simp
  omega

theorem every_ok {xs : List Val} {p : Val → EvalRes} (h : ∀ v ∈ xs, p v = B true) :
    every p xs = B true := by
  induction xs with
  | nil => rfl
  | cons v vs ih =>
    rw [every,h _ List.mem_cons_self]
    exact ih (fun x hx => h x (List.mem_cons_of_mem v hx))

theorem literal {z : Int} (a : -64 ≤ z) (b : z ≤ 64) : Raw.literal z = I z :=
  ite_eq_left (by constructor <;> omega)

variable {w : List Val} {n : Nat} {m : Rows} {s : Reg}

theorem types_ok (le : n ≤ 8) (len : w.length = n) (t : Table n m s.f)
    (a : allowed n s) : observed 1 (state w n m s) = B true := by
  obtain ⟨hi,hj,hk,_⟩ := a
  have cells : every (cell m (2*n)) (sortVals (makeRangeSet 0 (2*n))) = B true := by
    apply every_ok
    intro x hx
    obtain ⟨i,h,rfl⟩ := keys_iff.mp (mem_sortVals.mp hx)
    obtain ⟨r,b⟩ := t.read h
    rw [cell,r]
    exact within_ok (i := dec (s.f i)) (by unfold dec; omega)
  have bound : orR (andR (notR (lt (I s.k) (I 0))) (lt (I s.k) (I n)))
      (eqR (I s.k) (I 0)) = B true := by
    simp only [low,inv,ban,eq,bor]
    congr 1
    simp
    omega
  rw [bind_top,literal (by omega) (by omega)]
  change atTop _ (.int _) = _
  rw [type_body,typed,len,t.keys_eq,finite _ le,cells,
    within_ok (i := dec s.i) (by unfold dec; omega),within_ok (i := s.j) (by omega),bound]
  simp [andR,B,I,eqR]

theorem observes (le : n ≤ 8) (len : w.length = n) (t : Table n m s.f)
    (a : allowed n s) (chars : charCheck w = true)
    (fin : s.label = .done → finalCheck w n s.k = true) :
    ∀ r ∈ medium.source.observations (state w n m s), r = B true := by
  have h0 : observed 0 (state w n m s) = B true := by
    rw [first,observed,of_decide_eq_true chars]; rfl
  have h2 : observed 2 (state w n m s) = B true := by
    by_cases h : s.label = .done
    · rw [last w n m s h,observed,of_decide_eq_true (fin h)]; rfl
    · exact earlier w n m s h
  rw [three,h0,types_ok le len t a,h2]
  simp

#print axioms observes
end F0029.Cohort.Substring.Booth
