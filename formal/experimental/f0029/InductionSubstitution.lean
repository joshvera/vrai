import InductionSample
namespace F0029.Induction.Run
open Machine TypedTLA Pipeline
set_option maxRecDepth 32768
set_option maxHeartbeats 64000000

-- This is a counterexample to the universal VC. No reachability premise.
def prior := samples[0]'(by decide +kernel)
def later := samples[1]'(by decide +kernel)
def failedSlot := ((List.range checked.source.frame.header.invs.length).find?
  (fun i => failsAt checked i (encode prior) (encode later))).get (by decide +kernel)

theorem substitution : samples.length = 2 ∧
    cols.rep (encode prior) ∧
    (checked.source.frame.header.invs[failedSlot]?).isSome = true ∧
    failsAt checked failedSlot (encode prior) (encode later) = true := by
  refine ⟨by decide +kernel, ⟨prior, ?_, rfl⟩, ?_⟩
  · change dom prior
    simp [dom]
  · decide +kernel

theorem noninductive : ¬ Preservation checked cols.rep :=
  (counterexample checked substitution.2.2.2).2.2.2 cols.rep substitution.2.1

#eval (failedSlot,checked.source.frame.header.invs[failedSlot]?.map Frame.Ref.key)
#print axioms noninductive
run_cmd audit ``noninductive
end F0029.Induction.Run
