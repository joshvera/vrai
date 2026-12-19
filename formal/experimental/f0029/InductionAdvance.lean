import InductionSafety
namespace F0029.Induction.Run
open Machine TypedTLA Pipeline Pipeline.SymEval
set_option maxRecDepth 32768
set_option maxHeartbeats 64000000
set_option Elab.async false
-- The shared normalization set covers different connectives on each input.
set_option linter.unusedSimpArgs false

macro "prove_domain " hh:ident : tactic => `(tactic| (
  simp only [dom, mem_canonSet,List.mem_append,List.mem_singleton,List.mem_filter,decide_eq_true_eq] at *
  all_goals first
  | assumption
  | solve | simp
  | solve | (revert $hh; simp only [and_imp]; intros; simp [*] <;> simp [fits])
  | (refine ⟨?_, trivial⟩
     intro j hj
     first
     | exact $hh.1 j hj.1
     | (rcases hj with hj | rfl
        · exact $hh.1 j hj
        · simp_all))))
macro "prove_invariant" : tactic => `(tactic| (
  simp only [inv,mem_canonSet,List.mem_append,List.mem_singleton, List.mem_filter, decide_eq_true_eq,
    forall_and, and_imp, _root_.and_true] at *
  -- A return that resets a flag can close the entire goal above.
  all_goals simp_all [addLiteral, Raw.literal, canon_single, int_mem_range]
  repeat' apply And.intro
  all_goals
    first
    | decide +kernel
    | omega
    | (apply subBound; · assumption
       · solve_by_elim -constructor [And.left, And.right]
       decide +kernel)
    | (apply splitOr; intro; try simp_all)
    | (intro contrary; solve | simp_all)
    | (intros; try simp_all [mem_canonSet]
       try split at * <;> simp_all)))

-- Inherit pointwise facts from the old sets and the draw's upper
-- bound. Check freshly inserted elements separately in the kernel.
macro "prove_subset " prior:ident sub:ident : tactic => `(tactic| (
  simp only [inv, mem_canonSet, List.mem_append, List.mem_singleton,
    List.mem_filter, decide_eq_true_eq, forall_and, _root_.and_true, true_and] at $prior $sub ⊢
  revert $prior $sub
  simp only [and_imp]
  intros
  repeat' apply And.intro
  all_goals first
  | assumption
  | (intro v hv
     try (apply Or.elim hv; all_goals intro member)
     all_goals first
     | (subst v; decide +kernel)
     | solve_by_elim -constructor [Or.inl]
     -- Leave the residual goal for Lean to print when no disjunct works.
     | skip)))

run_cmd do
  let (code,count) ← Lean.ofExcept (Columns.actions false checked)
  Lean.logInfo m!"{count} instantiated returns"
  Columns.elaborate code

theorem preserved : Preservation checked cols.rep :=
  cols.inductionStep advance_ok

theorem verdict : Result checked := conclude checked selected base preserved safe

#print axioms preserved
#print axioms verdict
run_cmd audit ``verdict
end F0029.Induction.Run
