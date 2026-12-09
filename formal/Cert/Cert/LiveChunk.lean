/-
`LiveOracle.check` split by node range, so that a large certificate is checked in chunks
(separate `decide`s, possibly separate files) and reassembled. Mirrors
`ProgressOracle.lexCheckRange`. Std only, Lean 4.36.
-/
import Cert.NodeCert

namespace LeslieSim

universe u v w x y

variable {σ : Type u} {τ : Type v} {O : Type w} {ι : Type x} {κ : Type y}
  [DecidableEq σ] [DecidableEq τ] [DecidableEq O] [DecidableEq κ]

namespace LiveOracle
variable (o : LiveOracle σ τ O ι κ) (c : LCert σ τ ι κ)

/-- Everything `check` asks of node `n`: the safety check, and for every fairness pair the
    node and edge rules of its ranking. -/
def liveNode (n : Nat) : Bool :=
  o.checkNode c n && o.idx.all fun i =>
    (o.graph c i).nodeOK o.sf (c.strong i) (c.lv i) c.depth n &&
      (List.range ((o.graph c i).deg n)).all ((o.graph c i).edgeOK (c.strong i) (c.lv i) n)

/-- Nodes `lo … lo+len-1` pass. -/
def checkRange (lo len : Nat) : Bool :=
  (List.range len).all fun d => o.liveNode c (lo + d)

variable {o c}

theorem checkRange_sound {lo len : Nat} (h : o.checkRange c lo len = true) {n : Nat}
    (h1 : lo ≤ n) (h2 : n < lo + len) : o.liveNode c n = true := by
  simp only [checkRange, List.all_eq_true, List.mem_range] at h
  have := h (n - lo) (by omega)
  rwa [show lo + (n - lo) = n by omega] at this

/-- The initial nodes and every node pass: the whole check passes. -/
theorem check_intro (hi : allIdx (o.checkInit c) o.inits 0 = true)
    (hn : ∀ n, n < c.size → o.liveNode c n = true) : o.check c = true := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.mem_range]
  refine ⟨⟨hi, fun n h => ?_⟩, fun i hi' => ?_⟩
  · have := hn n h
    simp only [liveNode, Bool.and_eq_true] at this
    exact this.1
  · simp only [LGraph.check, List.all_eq_true, List.mem_range]
    intro n h
    have := hn n h
    simp only [liveNode, Bool.and_eq_true, List.all_eq_true] at this
    simpa only [Bool.and_eq_true, List.all_eq_true] using this.2 i hi'

/-- And conversely, so chunking loses nothing. -/
theorem liveNode_of_check (h : o.check c = true) {n : Nat} (hn : n < c.size) :
    o.liveNode c n = true := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  simp only [liveNode, Bool.and_eq_true, List.all_eq_true]
  refine ⟨h.1.2 n hn, fun i hi => ?_⟩
  have := h.2 i hi
  simp only [LGraph.check, List.all_eq_true, List.mem_range] at this
  simpa only [Bool.and_eq_true, List.all_eq_true] using this n hn

end LiveOracle

/-- `tp3` again, checked in two chunks. -/
theorem tp3Live_check_chunked : tp3Live.check tp3LCert = true := by
  have h0 : allIdx (tp3Live.checkInit tp3LCert) tp3Live.inits 0 = true := by decide
  have h1 : tp3Live.checkRange tp3LCert 0 3 = true := by decide
  have h2 : tp3Live.checkRange tp3LCert 3 3 = true := by decide
  refine LiveOracle.check_intro h0 fun n hn => ?_
  rcases Nat.lt_or_ge n 3 with h | h
  · exact LiveOracle.checkRange_sound h1 (Nat.zero_le _) (by omega)
  · exact LiveOracle.checkRange_sound h2 h (by have : n < 6 := hn; omega)

end LeslieSim
