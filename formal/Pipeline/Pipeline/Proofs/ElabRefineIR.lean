import Pipeline.Proofs.ElabRefine
import Pipeline.Surface.Tr.Reading

/-!
# Compiled refinements of `.spock` files, through the IR

The refinements of `Proofs/ElabRefine`, by the IR route: each theorem runs the translator's refinement, lowers
the model with its mapping and the spec to `spock_ir` programs, searches the IR states, and
runs the refinement check on IR values, in one closed term that `native_decide` evaluates.
`elabRefinesIR` turns it into `ElabRefines`, the statement the Typed TLA route proves. Axioms:
Lean's three and that theorem's `native_decide` axiom.

The last argument but one of `verifyRefineIR` is the frame size the lowering needs: 8 or 16
locals here, 32 for `paxos`.
-/

namespace Pipeline.Proofs.ElabRefine

open Pipeline.Surface
open Pipeline.IR (verifyRefineIR lowerModel)

/-- **`increment_locked.spock`, `two_threads`, refines `increment_abstract::main`, through the
IR** (9 states). -/
theorem incrementLockedAbstractIR :
    ElabRefines (Tr.Frontend.ofJson GenG.incrementLocked) "two_threads" 0 :=
  elabRefinesIR (frame := 8) (fuel := 100) (by native_decide)

/-- **`increment_locked.spock`, `two_threads`, refines `increment_racy::main`, through the IR.** -/
theorem incrementLockedRacyIR : ElabRefines (Tr.Frontend.ofJson GenG.incrementLocked) "two_threads" 1 :=
  elabRefinesIR (frame := 8) (fuel := 100) (by native_decide)

/-- **`peterson.spock`, `two_procs`, refines `lock::main`, through the IR** (42 states). -/
theorem petersonLockIR : ElabRefines (Tr.Frontend.ofJson GenG.peterson) "two_procs" 0 :=
  elabRefinesIR (frame := 16) (fuel := 100) (by native_decide)

/-- **`lock_hs.spock`, `two_procs`, refines `lock::main`, through the IR** (28 states). -/
theorem lockHsLockIR : ElabRefines (Tr.Frontend.ofJson GenG.lockHs) "two_procs" 0 :=
  elabRefinesIR (frame := 16) (fuel := 100) (by native_decide)

/-- **`lock_hs.spock`, `two_procs`, refines `peterson::main`, through the IR.** -/
theorem lockHsPetersonIR : ElabRefines (Tr.Frontend.ofJson GenG.lockHs) "two_procs" 1 :=
  elabRefinesIR (frame := 16) (fuel := 100) (by native_decide)

/-- **`increment_seq.spock`, `seq_threads`, refines `increment_abstract::main`, through the IR**
(9 states): `elab`'s layout of a sequence, lowered. -/
theorem incrementSeqAbstractIR : ElabRefines (Tr.Frontend.ofJson GenG.incrementSeq) "seq_threads" 0 :=
  elabRefinesIR (frame := 16) (fuel := 100) (by native_decide)

/-- **`increment_seq.spock`, `seq_threads`, refines `increment_racy::main`, through the IR.** -/
theorem incrementSeqRacyIR : ElabRefines (Tr.Frontend.ofJson GenG.incrementSeq) "seq_threads" 1 :=
  elabRefinesIR (frame := 16) (fuel := 100) (by native_decide)

/-- **`examples/effects/token_ring.spock`, `live`, refines `ring_spec::main`, through the IR**
(6 states), under `weakly_fair(State::deliver)`: the lowered program's `model.fair` entry. -/
theorem effectsTokenRingLiveIR :
    ElabRefines (Tr.Frontend.ofJson GenG.effectsTokenRing) "live" 0 :=
  elabRefinesIR (frame := 16) (fuel := 100) (by native_decide)

/-- **`ci/fair/gate.spock`, `fair`, refines `gate_spec::main`, through the IR** (12 states; not
corpus): weak and strong fairness on both sides. -/
theorem gateFairIR : ElabRefines (Tr.Frontend.ofJson GenG.gate) "fair" 0 :=
  elabRefinesIR (frame := 8) (fuel := 100) (by native_decide)

/-- **`paxos.spock`, `one_acceptor`, refines `voting::main`, through the IR** (25 states;
`ci/refines_expected.txt`, without the model's symmetry). -/
theorem paxosOneAcceptorVotingIR :
    ElabRefines (Tr.Frontend.ofJson GenG.paxos) "one_acceptor" 0 :=
  elabRefinesIR (frame := 32) (fuel := 100) (by native_decide)

/-! ## Agreement with the Typed TLA route -/

/-- `verifyRefineIR` and `verifyRefineK` agree on `increment_locked`, on the effect token ring
(one weakly fair action a side) and on `gate` `fair` (weak and strong). -/
example : checkElabRefine (Tr.Frontend.ofJson GenG.incrementLocked) "two_threads" 0
    (fun M A f => verifyRefineIR M A f 8 100 == verifyRefineK M A f 100) = true := by
  native_decide

example : checkElabRefine (Tr.Frontend.ofJson GenG.effectsTokenRing) "live" 0
    (fun M A f => verifyRefineIR M A f 16 100 == verifyRefineK M A f 100) = true := by
  native_decide

example : checkElabRefine (Tr.Frontend.ofJson GenG.gate) "fair" 0
    (fun M A f => verifyRefineIR M A f 8 100 == verifyRefineK M A f 100) = true := by
  native_decide

/-! ## Negative tests, through the IR -/

/-- **A wrong mapping is rejected through the IR**: `as_racy` for `as_abstract`. -/
theorem incrementLockedWrongMap_rejectedIR :
    checkElabRefine (Tr.Frontend.ofJson GenG.incrementLocked) "two_threads" 0
      (fun M A _ => match (Tr.Frontend.ofJson GenG.incrementLocked).refined "two_threads" 1 with
        | .ok r => !verifyRefineIR M A r.map 8 100
        | .error _ => false) = true := by native_decide

/-- **A weakened fairness is rejected through the IR** (`ci/refines_expected.txt`, `starved` and `held`): `gate` with
`take` only weakly fair. -/
theorem gateStarved_rejectedIR : checkElabRefine (Tr.Frontend.ofJson GenG.gate) "starved" 0
    (fun M A f => !verifyRefineIR M A f 8 100) = true := by native_decide

/-- **A dropped fairness is rejected through the IR**: `gate` with `unlock` not fair. -/
theorem gateHeld_rejectedIR : checkElabRefine (Tr.Frontend.ofJson GenG.gate) "held" 0
    (fun M A f => !verifyRefineIR M A f 8 100) = true := by native_decide

/-- **A dropped fairness is rejected through the IR, and only by the liveness half**: the
effect token ring without `weakly_fair(State::deliver)` fails, and passes against the spec
without its fairness. -/
theorem effectsTokenRingUnfair_rejectedIR :
    checkElabRefine (Tr.Frontend.ofJson GenG.effectsTokenRing) "live" 0
      (fun M A f => !verifyRefineIR { M with fairness := [] } A f 16 100 &&
        verifyRefineIR { M with fairness := [] } { A with fairness := [] } f 16 100) = true := by
  native_decide

/-- **A fairness action outside `next` is rejected through the IR** (`ci/vacuous/phantom.spock`
`stuck`), by the sub-action condition; the control `toggles` passes. -/
theorem phantom_ir : checkElabRefine (Tr.Frontend.ofJson GenG.phantom) "stuck" 0
      (fun M A f => !verifyRefineIR M A f 8 100) = true ∧
    checkElabRefine (Tr.Frontend.ofJson GenG.phantom) "toggles" 0 (verifyRefineIR · · · 8 100) = true := by
  native_decide

/-- A frame too small for the model's binders rejects it: `paxos` needs more than 8 locals. -/
example : checkElabRefine (Tr.Frontend.ofJson GenG.paxos) "one_acceptor" 0
    (fun M _ f => (lowerModel M 8 [f]).isNone) = true := by native_decide

end Pipeline.Proofs.ElabRefine

#print axioms Pipeline.Proofs.ElabRefine.incrementLockedAbstractIR
#print axioms Pipeline.Proofs.ElabRefine.petersonLockIR
#print axioms Pipeline.Proofs.ElabRefine.effectsTokenRingLiveIR
#print axioms Pipeline.Proofs.ElabRefine.gateFairIR
#print axioms Pipeline.Proofs.ElabRefine.paxosOneAcceptorVotingIR
