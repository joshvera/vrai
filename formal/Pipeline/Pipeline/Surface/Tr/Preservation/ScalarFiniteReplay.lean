import Pipeline.Surface.Tr.Preservation.ScalarInvariance

/-! # Experimental #249, finite scalar replay from reset

Pipeline puts the newest state first. Repeating the endpoint requires a
real self-edge. Membership tests the filtered list, while cleanliness
separately tests the raw error bit at every origin.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.ScalarDemo
open Pipeline (isTraceCB memB succsC)
open Pipeline.Witness (clean replayNamedInvC)
open TypedTLA (Val)
open SpockIR (i64max)

/-- For any past, after the first copy of x each further copy tests
the same two facts. No assumption that a self-edge exists or is clean. -/
theorem repeat_endpoint (m : Pipeline.Model) (x : Val) (past : List Val) (k : Nat) :
    let tr := List.replicate (k+2) x ++ past
    isTraceCB m tr = (isTraceCB m (x :: past) && memB x (succsC m x)) ∧
    clean m tr = (clean m (x :: past) && !(m.evA (Pipeline.Model.env x) m.next).2) := by
  have push (ys : List Val) : clean m (x :: x :: ys) =
      (clean m (x :: ys) && !(m.evA (Pipeline.Model.env x) m.next).2) := by
    simp only [clean, List.tail_cons, List.all_cons, Bool.and_assoc]
    rw [Bool.and_comm _ (List.all ys _)]
  simp only [List.replicate_succ, List.cons_append]
  induction k with
  | zero => exact ⟨rfl, push past⟩
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, isTraceCB, push, ih.1, ih.2]
    simp only [Bool.and_assoc, Bool.and_self, and_self]

variable {m : Pipeline.Model} {src : Source} {q : Int} {φ : TypedTLA.Expr}

/-- Neither replay nor a translation result is a premise. Only the readings
at reset and q and the constrained edges into q are needed from the step.
For this scalar action overflow leaves no partial candidate, so membership
and cleanliness agree. The invariant is tested only at the destination. -/
theorem finite_replay (fit : i64 q = true)
    (reset : m.evA (fun _ => none) m.init = ([.int 0], false))
    (assumes : m.assumes = []) (inv : m.invs = [φ])
    (start : Reading q src m 0) (last : Reading q src m q)
    (edges : ∀ n, n = 0 ∨ n = q → (m.NextC (.int n) (.int q) ↔ n ≤ i64max-2))
    (k : Nat) :
    let tr := List.replicate k (Val.int q) ++ [.int 0]
    let ok := decide (k ≤ 1 ∨ q ≤ i64max-2)
    isTraceCB m tr = ok ∧ clean m tr = ok ∧
      replayNamedInvC m tr 0 = (ok && decide (0 < k) && decide (¬ q < 2)) := by
  have edge (n : Int) (origin : n = 0 ∨ n = q) :
      memB (.int q) (succsC m (.int n)) = decide (n ≤ i64max-2) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Pipeline.memB_iff, succsC, List.mem_filter, beq_iff_eq, decide_eq_true_eq]
    exact edges n origin
  have raw (n : Int) (r : Reading q src m n) (bound : i64 n = true) :
      (!(m.evA (targetEnv n) m.next).2) = decide (n ≤ i64max-2) := by
    obtain ⟨_,_,_,_,_,_,_,next,_⟩ := r
    rw [next]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, ← room bound]
    cases a : i64 (n+1) <;> cases b : i64 (n+1+1) <;>
      simp [outcome, a, b, Order.typed, fit]
  have holds (n : Int) (r : Reading q src m n) :
      m.ev (targetEnv n) φ = .ok (.bool (decide (n < 2))) := by
    obtain ⟨_,_,_,_,all,_⟩ := r
    rw [inv, Pipeline.Model.allOf] at all
    split at all <;> simp only [Pipeline.Model.allOf, Option.some.injEq, reduceCtorEq] at all
    all_goals rw [← all]; assumption
  have zero : isTraceCB m [.int 0] = true := by
    simp only [isTraceCB, Pipeline.memB_iff, Pipeline.initsC, reset, List.mem_filter, beq_iff_eq]
    exact ⟨.head _, start.2.1⟩
  have first : isTraceCB m [.int q, .int 0] = true := by
    rw [isTraceCB, zero, edge 0 (.inl rfl)]
    decide
  have firstClean : clean m [.int q, .int 0] = true := by
    have good := raw 0 start rfl
    unfold targetEnv at good
    simp only [clean, assumes, reset, List.tail_cons, List.all_cons, good]
    rfl
  have checks :
      let tr := List.replicate k (Val.int q) ++ [.int 0]
      let ok := decide (k ≤ 1 ∨ q ≤ i64max-2)
      isTraceCB m tr = ok ∧ clean m tr = ok := by
    match k with
    | 0 => exact ⟨zero, by simp [clean, assumes, reset]⟩
    | 1 => exact ⟨first, firstClean⟩
    | j+2 =>
      obtain ⟨trace, errors⟩ := repeat_endpoint m (.int q) [.int 0] j
      have endClean := raw q last fit
      unfold targetEnv at endClean
      rw [first, edge q (.inr rfl)] at trace
      rw [firstClean, endClean] at errors
      simpa using And.intro trace errors
  refine ⟨checks.1, checks.2, ?_⟩
  rw [replayNamedInvC, checks.2, checks.1, Bool.and_self, inv]
  cases k with
  | zero =>
    have zeroInv := holds 0 start
    unfold targetEnv at zeroInv
    simp [zeroInv]
  | succ j =>
    have endInv := holds q last
    unfold targetEnv at endInv
    simp only [List.replicate_succ, List.cons_append, List.head?_cons, List.getElem?_cons_zero,
      endInv, decide_not]
    cases decide (q < 2) <;> simp

namespace Sites.PreservedFile
variable {a : Sites} {d : BlockAt.Outer} {o : Nat} {p : BlockAt.Surround}
  {sites : BlockAt.MethodSites} {b : _root_.Surface.Span} {t : TFull}
  (h : PreservedFile a d o p sites b q src t)
include h

/-- Applies to the actual translated model from `Sites.preserve_file`. -/
theorem finite_replay (k : Nat) :
    let tr := List.replicate k (Val.int q) ++ [.int 0]
    let ok := decide (k ≤ 1 ∨ q ≤ i64max-2)
    isTraceCB t.model.M tr = ok ∧ clean t.model.M tr = ok ∧
      replayNamedInvC t.model.M tr 0 = (ok && decide (0 < k) && decide (¬ q < 2)) := by
  apply ScalarDemo.finite_replay (φ := Capture.safeTerm.e) (fits_file h.valid) h.reset.2
    (by rw [h.exactModel]; rfl) (by rw [h.exactModel]; rfl) (h.all 0) (h.all q) _ k
  intro n origin
  simpa using (h.edges origin).2 (.int q)

/-- Failure to extend is checked overflow at q, even though the shorter
trace ending there already witnesses an invariant violation. -/
theorem replay_error (k : Nat) :
    isTraceCB t.model.M (List.replicate k (Val.int q) ++ [.int 0]) = false ↔
      2 ≤ k ∧ Failed (Export.fixtureFor d.selection.key q) q src t := by
  rw [(h.finite_replay k).1, decide_eq_false_iff_not]
  constructor
  · intro bad
    exact ⟨by omega, h.endpoint.2.1 (by omega)⟩
  · rintro ⟨many, failed⟩ (few | room)
    · omega
    · have ok := h.endpoint.1.mpr room
      rw [failed.2.1] at ok
      contradiction

end Sites.PreservedFile
end Pipeline.Surface.Tr.Fragment.Preservation.Cases.ScalarDemo
