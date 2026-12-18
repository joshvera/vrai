import Pipeline.Surface.Tr.Whole.Records.BodyEndpointAgreement

/-! F0019, #440. Compose the type history of a range operand with
the checker's final writes for each enclosing expression. Occupancy
holds even for conflicting observations. Agreement uses a clean read. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory

namespace BodyHistory.Index

structure TypeTrail (s t : St) : Prop where
  occupied : KeepsSlots s (Index.occupied t)
  types : PreservesTypes (cells s) (cells t)

namespace TypeTrail
variable {s m t : St} {e : Expr} {d : Nat} {w : Option Check.Ty} {r v : V}

theorem refl (s : St) : TypeTrail s s := ⟨.refl s,.refl _⟩

theorem trans (h : TypeTrail s m) (j : TypeTrail m t) : TypeTrail s t :=
  ⟨fun o p hit => j.occupied o p (h.occupied o p hit),h.types.trans j.types⟩

set_option maxHeartbeats 1600000 in
theorem inner {b} (body : (Check.exprBodyAt d e w).run b = .ok (r,s))
    (run : (Check.exprInnerAt (d+1) e w).run b = .ok (r,t)) : TypeTrail s t := by
  refine ⟨?_,PreservesTypes.inner body run⟩
  rw [Check.exprInnerAt,StateT.run_bind,body,okBind] at run
  clear body
  repeat' first
    | simp only [StateT.run_bind,StateT.run_get,StateT.run_set,StateT.run_pure,
        pure_bind,Check.unit] at run
    | split at run
    | cases run
  all_goals apply KeepsSlots.ofTables <;> first | exact keepSame | exact KeepsSlots.insert _ _ _

set_option maxHeartbeats 1600000 in
theorem expected (run : (Check.expectedV e r w).run s = .ok (v,t)) : TypeTrail s t := by
  refine ⟨?_,PreservesTypes.expected run⟩
  cases w with
  | none => cases run; exact KeepsSlots.refl _
  | some ty =>
    have ok := (BodyExpr.expectedResult run).1 ty rfl
    simp only [Check.expectedV,ok,Bool.not_true,Bool.false_and,Bool.false_eq_true,↓reduceIte] at run
    simp only [Check.expectTy,ok,↓reduceIte,pure_bind] at run
    split at run <;> split at run <;> (try split at run)
    all_goals try solve | cases run
    all_goals
      obtain ⟨_,_,get,final⟩ := bindRun run
      cases get
      clear run
      repeat' first | cases final | split at final
    all_goals apply KeepsSlots.ofTables <;> first | exact keepSame | exact KeepsSlots.insert _ _ _

end TypeTrail
end BodyHistory.Index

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
