import TwoPhaseControls

/- P4 only. Exercise the same compiler-based decision procedure on a
counterexample, independently of the positive compile-time measurement. -/
namespace F0029.TwoPhase
open Machine Pipeline

theorem compiledRejects :
    (produce premature "three_rms").any (fun c =>
      let tr := findBad c.model 32
      !verifyN c.model && replayInv c.model tr 0 && c.clean tr) = true := by
  native_decide

#print axioms compiledRejects
end F0029.TwoPhase
