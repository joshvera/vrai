import Cert.Spock
/-!
The non-vacuity test of `certify` by parts, when the model's fairness actions are sub-actions
of its `next`.

`certify` runs the machine-closure test `LGraph.mcB` on the whole certificate graph: rounds of
backward reachability, each reading the helpers' enabledness and steps from the evaluator. In
compiled code that is cheap. In the kernel it is one declaration that cannot be split by node,
and on a graph of 302 nodes (`ewd840`) it needs more than 13 GB.

The usual sufficient condition for machine closure is per node: wherever a helper is enabled,
some step from that node is a step of it (`LGraph.machineClosed_of_subaction`). The test is
exact (`LGraph.mcB_iff`), so this condition at every node proves that the test passes without
running it. `certifySubPart` is `certifyPartRest` with that condition at the part's nodes;
`certify_of_subParts` gives `certify`, the same Boolean `certify_of_parts` gives, so every
theorem about a pass applies unchanged.

The condition is sufficient, not necessary: a model with a fair action outside `next` that is
machine closed all the same (`ci/vacuous/phantom.spock`'s `avoids`) fails it and needs
`certifyPart`.
-/
open LeslieSim SpockIR

namespace SpockCert

/-- At node `m`, every helper that is enabled has a step from `m` in the certificate graph. -/
def World.subAt (w : World) (F : File) (m : Nat) : Bool :=
  let G := w.oracle.fgraph (F.lcert w)
  (List.finRange w.helpers.size).all fun k => !G.en k m || G.takes k m

/-- Part `j` of `n` of `certify` for a model whose helpers are sub-actions of `next`: the
per-node checks and the sub-action condition at the nodes `≡ j (mod n)`, and an initial state. -/
def certifySubPart (w : World) (F : File) (n j : Nat) : Bool :=
  w.certifyPartRest F n j && !w.oracle.inits.isEmpty &&
  (List.range (F.lcert w).size).all fun m => decide (m % n ≠ j) || w.subAt F m

theorem certify_of_subParts (w : World) (F : File) {n : Nat} (hn : 0 < n)
    (h : ∀ j, j < n → certifySubPart w F n j = true) : certify w F = true := by
  simp only [certifySubPart, Bool.and_eq_true] at h
  have hrest := rest_of_parts w F hn fun j hj => (h j hj).1.1
  have hsub := (all_chunks (List.range (F.lcert w).size) id (w.subAt F) hn).1
    fun j hj => (h j hj).2
  simp only [Bool.and_eq_true] at hrest
  have hs := LiveOracle.safeOK_of_check _ _ hrest.2
  have hmc : (w.oracle.fgraph (F.lcert w)).mcB w.oracle.sf (List.finRange _) = true :=
    (LGraph.mcB_iff (LiveOracle.fgraph_closed hs) List.mem_finRange).mpr
      (LGraph.machineClosed_of_subaction (LiveOracle.fgraph_closed hs) List.mem_finRange
        fun k m hm hen => by
          have := List.all_eq_true.1 hsub m (List.mem_range.2 hm)
          simp only [World.subAt, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at this
          rcases this k (List.mem_finRange k) with h0 | h1
          · rw [h0] at hen; cases hen
          · exact h1)
  simp only [certify, Bool.and_eq_true]
  refine ⟨hrest, ?_⟩
  simp only [World.nonvacuousAt, LiveOracle.nonvacuous, Bool.and_eq_true, Bool.or_eq_true]
  exact Or.inr ⟨(h 0 hn).1.2, hmc⟩

/-- Part `j` of `n` of `certifyIR`, with the sub-action condition for non-vacuity. -/
def certifySubPartIR (prog : Program) (k : Nat) (F : File) (n j : Nat) : Bool :=
  match World.ofIR prog k with
  | .ok w => certifySubPart w F n j
  | .error _ => false

theorem certifyIR_of_subParts {prog : Program} {k : Nat} {F : File} {n : Nat} (hn : 0 < n)
    (h : ∀ j, j < n → certifySubPartIR prog k F n j = true) : certifyIR prog k F = true := by
  unfold certifyIR
  unfold certifySubPartIR at h
  split
  · next w hw =>
    simp only [hw] at h
    exact certify_of_subParts w F hn h
  · next hw => simp only [hw] at h; exact absurd (h 0 hn) (by simp)

end SpockCert
