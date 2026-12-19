import TwoPhaseTree

namespace F0029.TwoPhase
open Pipeline TypedTLA

/-- Only the traversal changes. Every successor lookup still uses the
entire certificate, including edges that cross a chunk boundary. -/
theorem checkList (m : Model) (t : VTree) (hg : checkGlobal m t = true)
    (localChecks : t.toList.all (checkAt m t) = true) : checkTree m t = true := by
  have walk (p : Val → Bool) (u : VTree) : u.all p = u.toList.all p := by
    induction u with
    | leaf => rfl
    | node l x r ihl ihr => simp [Tree.all, Tree.toList, ihl, ihr, Bool.and_assoc]
  rw [checkTree, hg, walk, localChecks]
  rfl

theorem checkParts {p : Val → Bool} {xs : List Val} (n : Nat)
    (a : (xs.take n).all p = true) (b : (xs.drop n).all p = true) :
    xs.all p = true := by
  rw [← List.take_append_drop n xs, List.all_append, a, b]
  rfl

/- P5. Kernel reduction for each block gets its own auxiliary theorem.
The last proof checks the entire remainder even if the input grows. -/
set_option maxHeartbeats 16000000 in
theorem chunked : Safe checked.model ∧ checked.source.safe := by
  have ok : checkTree checked.model certificate = true := by
    refine checkList _ _ (by decide +kernel) ?_
    iterate 7
      refine checkParts 36 (by decide +kernel) ?_
    decide +kernel
  have safe := checkTree_sound _ _ ok
  exact ⟨safe, checked.safe_iff.mp safe⟩

#print axioms chunked
end F0029.TwoPhase
