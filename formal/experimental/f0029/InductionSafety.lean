import InductionBase
import InductionProgress
namespace F0029.Induction.Run
open Machine TypedTLA Pipeline Pipeline.SymEval
set_option maxRecDepth 32768
set_option maxHeartbeats 64000000
set_option Elab.async false
-- The shared normalization set covers different connectives on each input.
set_option linter.unusedSimpArgs false

theorem splitOr {a b : Prop} (h : ¬ a → b) : a ∨ b := by
  by_cases ha : a
  · exact .inl ha
  · exact .inr (h ha)

run_cmd do
  let (code,count) ← Lean.ofExcept (Columns.actions true checked)
  Lean.logInfo m!"{count} instantiated returns"
  Columns.elaborate code

theorem provided (v : Val) : can ([v],false) := by simp [can]

-- If progress is required, try an unguarded return, then a dichotomy
-- between a carrier choice and a draw from a set containing its first atom.
macro "seek_progress" : tactic => `(tactic| (
  intro x h p
  change can _
  rw [advance_eq]
  simp only [canEither, canGuard, canReturn, canCollect, cannot, mem_sortVals, pairR_ok,
    pushOk, finishOk, negateOk, Bool.not_eq_true, decide_eq_false_iff_not, _root_.and_true,
    or_false, true_or, or_true]
  all_goals
    apply splitOr
    intro disabled
    refine ⟨.atom 0, ?_, ?_⟩
    · simp at disabled
      first | assumption | exact disabled.1
    · simp [canEither,canGuard,canReturn,canCollect,cannot,provided,pushOk,finishOk,pairR_ok]))

theorem live : checked.source.frame.header.deadlock = true →
    ∀ x, dom x → inv x → (checked.source.successors (encode x)).1 ≠ [] := by
  first
  | exact False.elim ∘ (by decide +kernel : checked.source.frame.header.deadlock ≠ true)
  | (intro _ x h p
     apply can_of_enabled (advance_total x h p)
     rw [advance_eq]
     simp only [enabledEither, enabledGuard, enabledReturn, disabledEmpty, negateOk,
       _root_.and_true, or_true, true_or, or_false]
     all_goals solve | simp <;> exact Classical.em _)
  | intro; seek_progress

theorem safe : Safety checked cols.rep := cols.safety advance_total live

#print axioms safe
run_cmd audit ``safe
end F0029.Induction.Run
