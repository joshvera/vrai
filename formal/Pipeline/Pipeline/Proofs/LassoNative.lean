import Pipeline.FindLasso
import Pipeline.TokenRing

/-!
# Compiled liveness violations

As `Proofs/Lasso`, by `native_decide`: the search for the lasso and its check run compiled,
which trusts the Lean compiler; each theorem adds one `native_decide` axiom.
-/

namespace Pipeline.Proofs

open TypedTLA

/-- **The token ring 5x5 where node 0 may create a token without holding one never
stabilizes** (3,125 states; `tokenRingMutant_notStab` is the 3x3 one in the kernel). -/
theorem tokenRingMutant55_notStab :
    ¬ Stab { TokenRing.model 5 5 with next := .any [TokenRing.next 5 5, TokenRing.bump 5 5] }
      (TokenRing.uniqueToken 5 5) :=
  refuteStabN_sound (by native_decide)

/-- **Token ring 5x5: `unique_token ~> ¬unique_token` is violated.** -/
theorem tokenRing55_notLeads : ¬ LeadsTo (TokenRing.model 5 5) (TokenRing.uniqueToken 5 5)
    (.not (TokenRing.uniqueToken 5 5)) :=
  refuteLeadsN_sound (by native_decide)

/-- Negative test: no lasso is found against `tokenRingStab55`. -/
example : refuteStabN (TokenRing.model 5 5) (TokenRing.uniqueToken 5 5) = false := by
  native_decide

end Pipeline.Proofs

#print axioms Pipeline.Proofs.tokenRingMutant55_notStab
#print axioms Pipeline.Proofs.tokenRing55_notLeads
