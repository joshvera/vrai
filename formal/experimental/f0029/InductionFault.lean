import InductionBase
namespace F0029.Induction.Run
open Machine TypedTLA Pipeline
set_option maxRecDepth 32768
set_option maxHeartbeats 64000000

-- Localize the error so neither a false predicate nor an unrelated
-- initialization or predicate fault can stand in for a step fault.
-- Use the actual first row even when no witness was supplied. For explicit
-- witnesses the driver first proves exact singleton initialization in sample.
def atStart := checked.source.initial.1.headD (.bool false)

theorem fault :
    checked.source.starts atStart ∧ observed checked atStart = true ∧
    checked.source.successors atStart = ([],true) ∧
    checked.model.Holds atStart ∧
    checked.model.evA (Model.env atStart) checked.model.next = ([],true) ∧
    replayErr checked.model [atStart] = true := by
  have ok : observed checked atStart = true := by decide +kernel
  rw [checked.successors]
  refine ⟨?_, ok, ?_, (checked.holds _).mpr (observations checked ok), ?_⟩
  · unfold Source.starts
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem refuted : ¬ Safety checked cols.rep ∧ ¬ Safe checked.model ∧ ¬ checked.source.safe := by
  obtain ⟨startHere,ok,step,_,_,replay⟩ := fault
  have bad : ¬ Safe checked.model := replay_refutes (Or.inr (Or.inl replay))
  refine ⟨?_,bad,fun h => bad (checked.safe_iff.mpr h)⟩
  intro safe
  have clean := (safe atStart ⟨base.2 _ startHere,ok⟩).1
  simp [step] at clean

#print axioms fault
run_cmd audit ``fault
#print axioms refuted
run_cmd audit ``refuted
end F0029.Induction.Run
