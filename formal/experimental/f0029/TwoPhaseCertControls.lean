import TwoPhaseControls
import CertificateControls

namespace F0029.TwoPhase
open Machine Pipeline TypedTLA

-- Compare the actual sets returned by the two searches, before checking
-- mutations. State counts and order are observations, outside Safe.
#guard certificate.toList.length == 288 &&
  decide (certificate.toList = (SearchK.search checked.model 32).toList) &&
  (certificate.toList.map fun v => (checked.model.evA (Model.env v) checked.model.next).1.length).sum == 1145

#guard Certificate.inspectPlan checked.model certificate == some (1145,447)

-- P1. The wrong payload still resolves, but cannot produce evidence.
example : ((readSource wrongType "three_rms").isSome && (produce wrongType "three_rms").isNone) = true := by
  decide +kernel

-- P2. Exhaustion fails the closure check even on this safe graph.
example : verifyK checked.model 0 = false := by decide +kernel

-- P3. Omit the start or its first successor, keeping the tree sorted.
def noStart := Tree.ofList certificate.toList.tail
def noStep := Tree.ofList (certificate.toList.eraseIdx 1)

set_option maxHeartbeats 4000000

theorem rejected :
    checkGlobal checked.model noStart = false ∧ checkTree checked.model noStart = false ∧
    checkGlobal checked.model noStep = true ∧ checkTree checked.model noStep = false := by
  decide +kernel

-- P5. Preserve the original 288 checks, then append a 289th invalid
-- state. The remainder proof cannot stop after the original schedule.
def padded : VTree := Tree.ofList (certificate.toList ++ [.seq []])

#guard checkGlobal checked.model padded &&
  (padded.toList.take 288).all (checkAt checked.model padded) &&
  !(padded.toList.drop 288).all (checkAt checked.model padded)

theorem invalidTail : checkTree checked.model padded ≠ true := by
  intro h
  simp only [checkTree, Bool.and_eq_true] at h
  have mem : Val.seq [] ∈ padded.toList := by decide +kernel
  have bad : checkAt checked.model padded (.seq []) = false := by decide +kernel
  exact Bool.false_ne_true (bad.symm.trans (Tree.all_sound h.2 _ mem))

-- The previously verified tree must fail on the weakened preparation
-- rule. Both checks fail and the consistency trace replays cleanly.
#guard (produce premature "three_rms").any fun c =>
  let tr := findBad c.model 32
  !checkTree c.model certificate && !verifyK c.model 32 && !verifyN c.model &&
    replayInv c.model tr 0 && c.clean tr

#print axioms rejected
#print axioms invalidTail
end F0029.TwoPhase
