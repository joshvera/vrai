import Pipeline.IR.Live
import Pipeline.Surface.Tr.Reading
import Pipeline.Surface.Verify
import Pipeline.Surface.GenG.TokenRing
import Pipeline.TokenRing

/-!
# Liveness verdicts through the IR, compiled

`verifyStabIR M P = true` closed by `native_decide`, which trusts the Lean compiler and adds
one axiom per theorem, with the Typed TLA route's answer in the same run.
-/

namespace Pipeline.Proofs

open Pipeline.IR Pipeline.Surface

theorem tokenRingStab55_ir :
    verifyStabIR (TokenRing.model 5 5) (TokenRing.uniqueToken 5 5) = true ∧
    verifyStabN (TokenRing.model 5 5) (TokenRing.uniqueToken 5 5) = true := by native_decide

/-- **Token ring 5×5 stabilizes, through the IR** (3,125 states), compiled. -/
theorem tokenRingStab55IR : Safe (TokenRing.model 5 5) ∧
    Stab (TokenRing.model 5 5) (TokenRing.uniqueToken 5 5) :=
  verifyStabIR_sound tokenRingStab55_ir.1

/-- **`token_ring.spock`, `six`, stabilizes, through the IR** (46,656 states): the property
`stab` of `Proofs.Elab.tokenRingSixStab`, from the file's syntax tree, lowered. -/
theorem Elab.tokenRingSixStabIR : ElabStab (Tr.Frontend.ofJson GenG.tokenRing) "six" "stab" :=
  elabStabIR (frame := 32) (fuel := 1000) (by native_decide)

end Pipeline.Proofs

#print axioms Pipeline.Proofs.tokenRingStab55IR
#print axioms Pipeline.Proofs.Elab.tokenRingSixStabIR
