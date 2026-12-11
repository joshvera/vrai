import Pipeline.Proofs.ElabRefine

/-!
# Kernel-checked refinements of `.spock` files, through the IR

The refinements of `Proofs/ElabRefine`, by the IR route: each theorem runs `elabRefine`, lowers
the model with its mapping and the spec to `spock_ir` programs, searches the IR states, and
runs the refinement check on IR values, in one closed term that `decide +kernel` evaluates.
`elabRefinesIR` turns it into `ElabRefines`, the statement the Typed TLA route proves. Axioms:
Lean's three.

The last argument but one of `verifyRefineIR` is the frame size the lowering needs: 8 or 16
locals here, 32 for `paxos`.
-/

namespace Pipeline.Proofs.ElabRefine

open Pipeline.Surface
open Pipeline.IR (verifyRefineIR lowerModel)

/-- **`increment_locked.spock`, `two_threads`, refines `increment_abstract::main`, through the
IR** (9 states). -/
theorem incrementLockedAbstractIR :
    ElabRefines (.elab Gen.incrementLocked incrementDeps) "two_threads" 0 :=
  elabRefinesIR (frame := 8) (fuel := 100) (by decide +kernel)

/-- **`increment_locked.spock`, `two_threads`, refines `increment_racy::main`, through the IR.** -/
theorem incrementLockedRacyIR : ElabRefines (.elab Gen.incrementLocked incrementDeps) "two_threads" 1 :=
  elabRefinesIR (frame := 8) (fuel := 100) (by decide +kernel)

/-- **`peterson.spock`, `two_procs`, refines `lock::main`, through the IR** (42 states). -/
theorem petersonLockIR : ElabRefines (.elab Gen.peterson [("lock", Gen.lock)]) "two_procs" 0 :=
  elabRefinesIR (frame := 16) (fuel := 100) (by decide +kernel)

/-- **`lock_hs.spock`, `two_procs`, refines `lock::main`, through the IR** (28 states). -/
theorem lockHsLockIR : ElabRefines (.elab Gen.lockHs lockHsDeps) "two_procs" 0 :=
  elabRefinesIR (frame := 16) (fuel := 100) (by decide +kernel)

/-- **`lock_hs.spock`, `two_procs`, refines `peterson::main`, through the IR.** -/
theorem lockHsPetersonIR : ElabRefines (.elab Gen.lockHs lockHsDeps) "two_procs" 1 :=
  elabRefinesIR (frame := 16) (fuel := 100) (by decide +kernel)

/-- **`increment_seq.spock`, `seq_threads`, refines `increment_abstract::main`, through the IR**
(9 states): `elab`'s layout of a sequence, lowered. -/
theorem incrementSeqAbstractIR : ElabRefines (.elab Gen.incrementSeq incrementDeps) "seq_threads" 0 :=
  elabRefinesIR (frame := 16) (fuel := 100) (by decide +kernel)

/-- **`increment_seq.spock`, `seq_threads`, refines `increment_racy::main`, through the IR.** -/
theorem incrementSeqRacyIR : ElabRefines (.elab Gen.incrementSeq incrementDeps) "seq_threads" 1 :=
  elabRefinesIR (frame := 16) (fuel := 100) (by decide +kernel)

/-- **`examples/effects/token_ring.spock`, `live`, refines `ring_spec::main`, through the IR**
(6 states), under `weakly_fair(State::deliver)`: the lowered program's `model.fair` entry. -/
theorem effectsTokenRingLiveIR :
    ElabRefines (.elab Gen.effectsTokenRing [("ring_spec", Gen.ringSpec)]) "live" 0 :=
  elabRefinesIR (frame := 16) (fuel := 100) (by decide +kernel)

/-- **`ci/fair/gate.spock`, `fair`, refines `gate_spec::main`, through the IR** (12 states; not
corpus): weak and strong fairness on both sides. -/
theorem gateFairIR : ElabRefines (.elab Gen.gate gateDeps) "fair" 0 :=
  elabRefinesIR (frame := 8) (fuel := 100) (by decide +kernel)

/-- **`paxos.spock`, `one_acceptor`, refines `voting::main`, through the IR** (25 states;
`ci/refines_expected.txt`, without the model's symmetry). -/
theorem paxosOneAcceptorVotingIR :
    ElabRefines (.elab Gen.paxos [("voting", Gen.voting)]) "one_acceptor" 0 :=
  elabRefinesIR (frame := 32) (fuel := 100) (by decide +kernel)

/-! ## Agreement with the Typed TLA route -/

/-- `verifyRefineIR` and `verifyRefineK` agree on `increment_locked`, on the effect token ring
(one weakly fair action a side) and on `gate` `fair` (weak and strong). -/
example : checkElabRefine (.elab Gen.incrementLocked incrementDeps) "two_threads" 0
    (fun M A f => verifyRefineIR M A f 8 100 == verifyRefineK M A f 100) = true := by
  decide +kernel

example : checkElabRefine (.elab Gen.effectsTokenRing [("ring_spec", Gen.ringSpec)]) "live" 0
    (fun M A f => verifyRefineIR M A f 16 100 == verifyRefineK M A f 100) = true := by
  decide +kernel

example : checkElabRefine (.elab Gen.gate gateDeps) "fair" 0
    (fun M A f => verifyRefineIR M A f 8 100 == verifyRefineK M A f 100) = true := by
  decide +kernel

/-! ## Negative tests, through the IR -/

/-- **A wrong mapping is rejected through the IR**: `as_racy` for `as_abstract`. -/
theorem incrementLockedWrongMap_rejectedIR :
    checkElabRefine (.elab Gen.incrementLocked incrementDeps) "two_threads" 0
      (fun M A _ => match elabRefine Gen.incrementLocked incrementDeps "two_threads" 1 with
        | .ok r => !verifyRefineIR M A r.map 8 100
        | .error _ => false) = true := by decide +kernel

/-- **A weakened fairness is rejected through the IR** (`ci/refines_expected.txt`, `starved` and `held`): `gate` with
`take` only weakly fair. -/
theorem gateStarved_rejectedIR : checkElabRefine (.elab Gen.gate gateDeps) "starved" 0
    (fun M A f => !verifyRefineIR M A f 8 100) = true := by decide +kernel

/-- **A dropped fairness is rejected through the IR**: `gate` with `unlock` not fair. -/
theorem gateHeld_rejectedIR : checkElabRefine (.elab Gen.gate gateDeps) "held" 0
    (fun M A f => !verifyRefineIR M A f 8 100) = true := by decide +kernel

/-- **A dropped fairness is rejected through the IR, and only by the liveness half**: the
effect token ring without `weakly_fair(State::deliver)` fails, and passes against the spec
without its fairness. -/
theorem effectsTokenRingUnfair_rejectedIR :
    checkElabRefine (.elab Gen.effectsTokenRing [("ring_spec", Gen.ringSpec)]) "live" 0
      (fun M A f => !verifyRefineIR { M with fairness := [] } A f 16 100 &&
        verifyRefineIR { M with fairness := [] } { A with fairness := [] } f 16 100) = true := by
  decide +kernel

/-- **A fairness action outside `next` is rejected through the IR** (`ci/vacuous/phantom.spock`
`stuck`), by the sub-action condition; the control `toggles` passes. -/
theorem phantom_ir : checkElabRefine (.elab Gen.phantom tickDeps) "stuck" 0
      (fun M A f => !verifyRefineIR M A f 8 100) = true ∧
    checkElabRefine (.elab Gen.phantom tickDeps) "toggles" 0 (verifyRefineIR · · · 8 100) = true := by
  decide +kernel

/-- A frame too small for the model's binders rejects it: `paxos` needs more than 8 locals. -/
example : checkElabRefine (.elab Gen.paxos [("voting", Gen.voting)]) "one_acceptor" 0
    (fun M _ f => (lowerModel M 8 [f]).isNone) = true := by decide +kernel

end Pipeline.Proofs.ElabRefine

#print axioms Pipeline.Proofs.ElabRefine.incrementLockedAbstractIR
#print axioms Pipeline.Proofs.ElabRefine.petersonLockIR
#print axioms Pipeline.Proofs.ElabRefine.effectsTokenRingLiveIR
#print axioms Pipeline.Proofs.ElabRefine.gateFairIR
#print axioms Pipeline.Proofs.ElabRefine.paxosOneAcceptorVotingIR
