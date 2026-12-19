import BakeryWait

namespace F0029.Cohort.Bakery
open Machine TypedTLA Pipeline Pipeline.SymEval
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

variable {i : Bool} {a b : Cell}

theorem read_ok (h : Inv i a b) (pc : a.pc = .e2) (other : Bool) :
    AllResults Valid (readTicket i a b other) := by
  have here := h.here
  simp [localInv,pc] at here
  have ab := h.active
  have bb := h.stationary
  unfold bounds at ab bb
  rw [read_eq]
  apply advance h
  · cases other <;> simp [bounds,raised,inspected] <;> split <;> omega
  · cases other <;> simp [raised,inspected,localInv,pc,here]
  · cases other <;> cases p : a.pending <;> simp [waitsFor,raised,inspected,pc,p] <;> split <;> omega
  · cases other <;> cases p : a.pending <;> simp [scanned,raised,inspected,pc,p] <;> split <;> omega

theorem scan_ok (h : Inv i a b) (pc : a.pc = .e2) : AllResults Valid (scan i a b) := by
  have here := h.here
  simp [localInv,pc] at here
  unfold scan
  split
  · rename_i _ done
    apply advance h
    · exact h.active
    · simp [localInv,here]
    · simp [waitsFor,pc,done]
    · simp [scanned,pc,done]
  · exact .both (read_ok h pc _) .empty
  · exact .both (read_ok h pc _) .empty
  · exact .both (read_ok h pc _) (.both (read_ok h pc _) .empty)

theorem all_tickets {f : Int → Outcomes} (h : ∀ k, 0 ≤ k → k ≤ 2 → AllResults Valid (f k)) :
    AllResults Valid (allTickets f) :=
  .both (h 0 (by decide) (by decide))
    (.both (h 1 (by decide) (by decide)) (.both (h 2 (by decide) (by decide)) .empty))

theorem choose_ok (h : Inv i a b) (pc : a.pc = .e3) :
    AllResults Valid (allTickets (nextTicket i a b)) := by
  have here := h.here
  simp [localInv,pc] at here
  apply all_tickets
  intro k lo hi
  refine .both ?_ (.guard ?_)
  · apply advance h
    · exact ⟨lo,hi,h.active.2.2⟩
    · simp [localInv,here,pc]
    · simp [waitsFor,pc]
    · simp [scanned,pc]
  · intro larger
    have := h.active.2.2.1
    simp only [decide_eq_true_eq] at larger
    apply advance h
    · exact ⟨lo,hi,h.active.2.2⟩
    · simp [localInv]; omega
    · simp [waitsFor,pc,ahead]; omega
    · simp [scanned]

theorem action_ok (h : Inv i a b) : AllResults Valid (action i a b) := by
  have here := h.here
  unfold action
  split
  · apply advance h
    · exact h.active
    · rfl
    · simp [waitsFor]
    · simp [scanned]
  · rename_i pc
    apply AllResults.both
    · apply advance h
      · exact h.active
      · simp [localInv,pc]
      · simp [waitsFor,pc]
      · simp [scanned,pc]
    · apply advance h
      · exact ⟨h.active.1,h.active.2.1,by simp [beginScan]⟩
      · rfl
      · simp [waitsFor,beginScan]
      · simp [scanned,beginScan]
  · exact scan_ok h (by assumption)
  · exact choose_ok h (by assumption)
  · rename_i pc
    simp [localInv,pc] at here
    apply AllResults.both <;> apply advance h
    · exact h.active
    · simp [localInv,pc,here]
    · simp [waitsFor,pc,ahead]
    · simp [scanned,pc]
    · exact h.active
    · simp [localInv,beginWait,here]
    · simp only [waitsFor,pc,beginWait,Bool.and_true]
      exact fun _ ok => ok
    · simp [scanned,beginWait]
  · exact wait_ok h (by assumption)
  · exact finish_ok h (by assumption)
  · apply advance h
    · exact h.active
    · rfl
    · simp [waitsFor]
    · simp [scanned]
  · rename_i pc
    apply AllResults.both
    · apply all_tickets
      intro k lo hi
      apply advance h
      · exact ⟨lo,hi,h.active.2.2⟩
      · simp [localInv,pc]
      · simp [waitsFor,pc]
      · simp [scanned,pc]
    · apply advance h
      · exact ⟨by simp,by simp,h.active.2.2⟩
      · rfl
      · simp [waitsFor]
      · simp [scanned]

theorem turn_ok (h : Inv i a b) : AllResults Valid (turn i a b) := by
  rw [turn_eq h,dispatch]
  split
  · exact action_ok h
  · exact .both (action_ok h) .empty

theorem closure (h : Inv false a b) : AllResults Valid (tickets.source.successors (state a b)) := by
  rw [next_eq]
  exact .both (turn_ok h) (.both (turn_ok h.swap) .empty)

#print axioms closure
end F0029.Cohort.Bakery
