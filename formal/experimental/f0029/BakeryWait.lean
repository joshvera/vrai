import BakeryStep

namespace F0029.Cohort.Bakery
open Machine TypedTLA Pipeline Pipeline.SymEval
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

variable {i : Bool} {a b : Cell}

-- Only two facts about the changing process occur in the other
-- process's invariant. In particular, a W2 observer can rely on the
-- maximum it already forced the chooser to record.
theorem advance (h : Inv i a b) {c : Cell} (hc : bounds c) (ok : localInv i c b = true)
    (order : 0 < b.num → waitsFor (!i) b a = true → waitsFor (!i) b c = true)
    (high : scanned b a = true → scanned b c = true) : AllResults Valid (yieldCell i c b) := by
  apply AllResults.give
  apply valid
  refine ⟨hc,h.stationary,ok,?_⟩
  have keep : before (!i) b a = true → before (!i) b c = true := by
    simp only [before,Bool.and_eq_true,decide_eq_true_eq]
    exact fun ⟨pos,wait⟩ => ⟨pos,order pos wait⟩
  have here := h.there
  cases e : b.pc <;> simp only [localInv,e,Bool.and_eq_true,Bool.or_eq_true] at here ⊢
  all_goals try exact here
  · exact ⟨here.1,here.2.imp_right keep⟩
  · exact ⟨⟨here.1.1,here.1.2.imp_right keep⟩,high here.2⟩
  · exact ⟨here.1,keep here.2⟩

theorem flag_low (h : Inv i a b) (low : b.flag = false) : scanned a b = true := by
  have ok := h.there
  cases e : b.pc <;> simp [localInv,e,low,scanned] at ok ⊢

-- When W2 is allowed to leave, the other process cannot already
-- precede it. A tie can be won by only one of the two process IDs.
theorem no_reverse (guard : b.num = 0 ∨ ahead i a b = true)
    (pos : 0 < b.num) (back : ahead (!i) b a = true) : False := by
  cases i <;> simp [ahead] at guard back <;> omega

theorem passed (h : Inv i a b) (pc : a.pc = .w2)
    (guard : b.num = 0 ∨ ahead i a b = true) : before i a b = true := by
  have here := h.here
  simp only [localInv,pc,Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not] at here
  have pos : 0 < a.num := by
    have := h.active.1
    have := here.1.1.1.1
    omega
  have scannedOk := here.2
  have other := h.there
  have no : before (!i) b a ≠ true := by
    intro rev
    simp [before,waitsFor,pc] at rev
    exact no_reverse guard rev.1 rev.2.1
  rw [before,decide_eq_true pos,Bool.true_and]
  cases q : b.pc <;>
    simp [localInv,q,no,scanned,waitsFor] at other scannedOk ⊢
  · exact scannedOk
  · exact scannedOk
  · exact guard.resolve_left other
  · exact ⟨guard.resolve_left other.1.1,other.2⟩
  · exact ⟨guard.resolve_left other.1.1.1.1,other.1.2⟩

theorem finish_ok (h : Inv i a b) (pc : a.pc = .w2) : AllResults Valid (finishWait i a b) := by
  rw [finishWait,numZero,int_eq,ahead_eq,orB]
  apply AllResults.guard
  intro ok
  simp only [Bool.or_eq_true,decide_eq_true_eq] at ok
  have here := h.here
  simp [localInv,pc] at here
  apply advance h
  · exact h.active
  · simp [localInv,here]
    simpa only [before,waitsFor,ahead] using passed h pc ok
  · intro p order
    simp [waitsFor,pc] at order
    exact (no_reverse ok p order.1).elim
  · simp [scanned]

theorem wait_ok (h : Inv i a b) (pc : a.pc = .w1) : AllResults Valid (startWait i a b) := by
  have ok := h.here
  unfold startWait
  split
  · rename_i pending
    refine .both ?_ .empty
    rw [negB]
    apply AllResults.guard
    intro low
    simp [localInv,pc,pending] at ok
    apply advance h
    · exact h.active
    · simp [localInv,ok,pending]
      simpa only [scanned] using flag_low h (by simpa using low)
    · simp [waitsFor,pc,ahead]
    · simp [scanned]
  · rename_i done
    simp [localInv,pc,done] at ok
    apply advance h
    · exact h.active
    · simp [localInv,ok]
      simpa only [before,waitsFor,ahead] using ok.2
    · simp [waitsFor,pc,done]
    · simp [scanned]

end F0029.Cohort.Bakery
