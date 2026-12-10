import Pipeline.IR.Refine
import Pipeline.Proofs.Kernel
import Pipeline.Proofs.Refine

/-!
# Liveness and refinement through the IR, in the kernel

Each `…_ir` is a check on IR values that is `true`: lower, search, rank (or hints) and check in
one term, closed by `decide +kernel`. `verifyStabIR_sound`, `verifyLeadsIR_sound` and
`verifyRefineIR_sound` turn it into a statement about the Typed TLA model. Axioms: Lean's three.

The examples after each say that the IR route and the Typed TLA route (`verifyStabK`,
`verifyLeadsK`, `verifyRefineK`) agree on the model, the negative tests included.
-/

namespace Pipeline.Proofs

open TypedTLA
open Pipeline.IR

/-! ### Token ring 3×3: `◇□unique_token` and a leads-to -/

theorem tokenRingStab33_ir :
    verifyStabIR (TokenRing.model 3 3) (TokenRing.uniqueToken 3 3) 32 100 = true := by
  decide +kernel

/-- **Token ring 3×3 stabilizes, through the IR** (27 states): `◇□unique_token` under
`WF(next)`, checked on the lowered program's states. -/
theorem tokenRingStab33IR : Safe (TokenRing.model 3 3) ∧
    Stab (TokenRing.model 3 3) (TokenRing.uniqueToken 3 3) :=
  verifyStabIR_sound tokenRingStab33_ir

example : verifyStabIR (TokenRing.model 3 3) (TokenRing.uniqueToken 3 3) 32 100 =
    verifyStabK (TokenRing.model 3 3) (TokenRing.uniqueToken 3 3) 100 := by
  rw [tokenRingStab33_ir]; decide +kernel

theorem tokenRingLeads33_ir : verifyLeadsIR (TokenRing.model 3 3) (TokenRing.atZero 3)
    (.not (TokenRing.atZero 3)) 32 100 = true := by decide +kernel

/-- **Token ring 3×3: node 0's token moves on, through the IR.** -/
theorem tokenRingLeads33IR : Safe (TokenRing.model 3 3) ∧
    LeadsTo (TokenRing.model 3 3) (TokenRing.atZero 3) (.not (TokenRing.atZero 3)) :=
  verifyLeadsIR_sound tokenRingLeads33_ir

/-- Negative test: the mutant that creates tokens is safe through the IR, and its
`◇□unique_token` is rejected through the IR, as on Typed TLA values. -/
theorem tokenRingMutantStab_ir : verifyIR tokenRingMutant 32 100 = true ∧
    verifyStabIR tokenRingMutant (TokenRing.uniqueToken 3 3) 32 100 = false := by
  decide +kernel

/-- Negative test: a false property, `◇□(c[0] = 0)`. -/
theorem tokenRingFalseStab_ir : verifyStabIR (TokenRing.model 3 3)
    (.eq (TokenRing.c (TokenRing.int 0)) (TokenRing.int 0)) 32 100 = false := by decide +kernel

/-- Negative test: a false leads-to, `unique_token ~> ¬unique_token`. -/
theorem tokenRingFalseLeads_ir : verifyLeadsIR (TokenRing.model 3 3) (TokenRing.uniqueToken 3 3)
    (.not (TokenRing.uniqueToken 3 3)) 32 100 = false := by decide +kernel

/-- Negative test: a property the lowering rejects (a bit vector) is not verified. -/
example : verifyStabIR (TokenRing.model 3 3) (.bvNot (.boolLit true)) 32 100 = false := by
  decide +kernel

/-! ### The flip model: weak and strong fairness -/

/-- The lowered flip model declares its two fairness conditions in the program: weak
(`toggle`, action 2) and strong (`fire`, action 3). -/
example : (lowerModel Flip.model 8 [Flip.done]).map
    (fun P => P.model.fair.map fun o => (o.action, o.strong)) = some [(2, false), (3, true)] := by
  decide +kernel

theorem flip_refines_ir : verifyRefineIR Flip.model Flip.spec Flip.done 8 100 = true := by
  decide +kernel

/-- **Strong fairness through the IR**: with `WF(toggle)` and `SF(fire)`, the flip model refines
the spec with `finish` weakly fair, checked on the lowered programs' states. -/
theorem flipRefinesIR : ClosedRefines Flip.model Flip.spec Flip.done :=
  verifyRefineIR_sound flip_refines_ir

example : verifyRefineIR Flip.model Flip.spec Flip.done 8 100 =
    verifyRefineK Flip.model Flip.spec Flip.done 100 := by
  rw [flip_refines_ir]; decide +kernel

theorem flip_refines_strong_ir :
    verifyRefineIR Flip.model (Flip.spec true) Flip.done 8 100 = true := by decide +kernel

/-- The same against `SF(finish)`. -/
theorem flipRefinesStrongIR : ClosedRefines Flip.model (Flip.spec true) Flip.done :=
  verifyRefineIR_sound flip_refines_strong_ir

/-- **Negative test, a weakened fairness, through the IR**: `fire` only weakly fair. -/
theorem flipWeak_rejected_ir :
    verifyRefineIR (Flip.model (fire_strong := false)) Flip.spec Flip.done 8 100 = false := by
  decide +kernel

/-- **Negative test, a dropped fairness, through the IR**: without `WF(toggle)`. -/
theorem flipDropped_rejected_ir :
    verifyRefineIR (Flip.model (toggle_fair := false)) Flip.spec Flip.done 8 100 = false := by
  decide +kernel

/-- **Negative test, a wrong mapping, through the IR**: `flag` for `done`. -/
theorem flipWrongMap_rejected_ir : verifyRefineIR Flip.model Flip.spec Flip.flag 8 100 = false := by
  decide +kernel

/-- The safety half alone passes through the IR for the two fairness mutants, so their
rejection is the liveness half's. -/
example : verifyRefineIR (Flip.model (fire_strong := false)) { Flip.spec with fairness := [] }
      Flip.done 8 100 = true ∧
    verifyRefineIR (Flip.model (toggle_fair := false)) { Flip.spec with fairness := [] }
      Flip.done 8 100 = true := by decide +kernel

/-- The two routes agree on the three mutants. -/
example : verifyRefineIR (Flip.model (fire_strong := false)) Flip.spec Flip.done 8 100 =
      verifyRefineK (Flip.model (fire_strong := false)) Flip.spec Flip.done 100 ∧
    verifyRefineIR (Flip.model (toggle_fair := false)) Flip.spec Flip.done 8 100 =
      verifyRefineK (Flip.model (toggle_fair := false)) Flip.spec Flip.done 100 ∧
    verifyRefineIR Flip.model Flip.spec Flip.flag 8 100 =
      verifyRefineK Flip.model Flip.spec Flip.flag 100 := by
  rw [flipWeak_rejected_ir, flipDropped_rejected_ir, flipWrongMap_rejected_ir]; decide +kernel

/-- Negative test: a fairness action outside `next` is rejected through the IR by the
sub-action condition, also against the spec without its fairness. -/
example : verifyRefineIR { Flip.model with next := Flip.toggle } { Flip.spec with fairness := [] }
    Flip.done 8 100 = false := by decide +kernel

/-- Negative test: a frame without locals rejects the model, and a mapping the lowering
rejects (a bit vector) is not verified. -/
example : verifyRefineIR Flip.model Flip.spec Flip.done 0 100 = false ∧
    verifyRefineIR Flip.model Flip.spec (.bvNot Flip.done) 8 100 = false := by decide +kernel

end Pipeline.Proofs

#print axioms Pipeline.IR.verifyStabIR_sound
#print axioms Pipeline.IR.verifyLeadsIR_sound
#print axioms Pipeline.IR.verifyRefineIR_sound
#print axioms Pipeline.Proofs.tokenRingStab33IR
#print axioms Pipeline.Proofs.tokenRingLeads33IR
#print axioms Pipeline.Proofs.flipRefinesIR
