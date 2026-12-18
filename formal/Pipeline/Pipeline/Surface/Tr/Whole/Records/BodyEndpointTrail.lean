import Pipeline.Surface.Tr.Whole.Records.BodyEndpointAgreement

/-! F0019, #440. Compose the type history of a range operand with
the checker's final writes for each enclosing expression. Occupancy
holds even for conflicting observations. Agreement uses a clean read. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory

namespace BodyLayout
open BodyHistory.Index (TypeTrail)
variable {d : Nat} {b a z : St} {e : Expr} {w : Option Check.Ty} {v : V}

/-- A checker visit may stop after intrinsic inference. If it proceeds
to expectedV, include that write before following the next sibling. -/
theorem ValueRun.typeTrail (run : ValueRun d b e w z)
    (body : (Check.exprBodyAt d e w).run b = .ok (v,a)) : TypeTrail a z := by
  obtain ⟨_,full | intrinsic⟩ := run
  · rw [Check.exprAt] at full
    obtain ⟨_,_,inner,expected⟩ := bindRun full
    obtain ⟨_,raw⟩ := BodyExpr.innerRun inner
    rw [body] at raw
    cases raw
    exact (TypeTrail.inner body inner).trans (.expected expected)
  obtain ⟨_,raw⟩ := BodyExpr.innerRun intrinsic
  rw [body] at raw
  cases raw
  exact TypeTrail.inner body intrinsic

end BodyLayout
end Pipeline.Surface.Tr.Fragment.Whole.Records
