import Pipeline.Surface.Tr.Expr
import Pipeline.Surface.Tr.Whole.Records.BodyLimits

/-! F0019, #440. Receiver-only inlining at an already translated
receiver. These lemmas are independent of the visit family and accept
the actual caller, including a conversion marker. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr.GetterInline
open _root_.Surface TypedTLA

variable {c : Cx} {key : String} {fn : _root_.Surface.FnItem} {home n : Nat}
  {Φ : FnTyEnv} {Γ : TyEnv} {ρ σ τ : Ty} {x : SExpr} {t r : Check.Ty}

/-- The scanner charges the block itself after inlineFn and the
empty bindParams step. This remains true for an empty statement list. -/
theorem room {j} {q : BodyLimits.ScanCx} {block : SBlock}
    (seen : BodyLimits.Failure.visit j q (n-2) (.block false block) = .ok ()) :
    2 < n := by
  cases block with
  | mk ss tail s =>
    cases j with
    | zero => contradiction
    | succ j =>
      change (BodyLimits.budget q.toCx s (n-2) "block" >>= _) = .ok () at seen
      obtain ⟨_,paid,_⟩ := BodyLimits.splitRun seen
      apply Nat.lt_of_not_ge
      intro h
      rw [Nat.sub_eq_zero_of_le h] at paid
      contradiction

/-- The two fast exits in the scan are unavailable on the ordinary
route. Cross-unit calls clear both stacks before this test. -/
def Inactive (c : Cx) (key : String) (home : Nat) : Prop :=
  let caller := if home != c.unit then {c with stack := [], recs := []} else c
  ((caller.recs.lookup key).isSome || caller.active.contains key) = false

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr.GetterInline
