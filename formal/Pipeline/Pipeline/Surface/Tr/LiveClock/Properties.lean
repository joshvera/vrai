import Pipeline.Surface.Tr.LiveClock.Call
import Pipeline.Surface.Tr.LiveClock.Times

/-! Assemble the step closure and retain the names and order of both
temporal requests. The property list is separate from step_properties. -/

namespace Pipeline.Surface.Tr.LiveClock
open _root_.Surface TypedTLA RangeState RangeState.Clock
open Std.Do

def infinitelyOften : TT .int RangeState.Closed :=
  ⟨.always (.eventually (.step edgeTerm.e)),.always (.eventually (.step edgeTerm.ok))⟩

variable {st : Check.St}

private theorem spec {α : Type} {p : E α} {y : α} (hit : p = .ok y)
    (Q : PostCond α (.except String .pure)) : Triple p (Q.1 y) Q := by
  rw [hit]
  exact fun h => h

private theorem success {α : Type} {p : E α} {y : α}
    (wp : ⦃⌜True⌝⦄ p ⦃⇓ z => ⌜z = y⌝⦄) : p = .ok y := by
  cases p with
  | ok t => exact congrArg Except.ok (show t = y from wp trivial)
  | error _ => exact False.elim (wp trivial)

theorem stepClosure (h : Reads st) :
    trAt 1000 .empty Δ (stepCx st) .bool stepBody = .ok edgeTerm := by
  have plain {s : Span} (read : st.tyAt.get? (0,s.lo,s.hi) = some .bool) :
      bvAt (stepCx st) s = none := by
    rw [bvAt,h.layout.read (stepCx st) rfl rfl,read]; rfl
  have l : bvAt (stepCx st) invoke.sp = none := plain h.callTy
  have r : bvAt (stepCx st) changed.sp = none := plain h.changedTy
  apply bracedBool (e := bin .and invoke changed ⟨1124,1157⟩) h ⟨1122,1159⟩
  unfold bin
  rw [tr.eq_def]
  simp only [h.layout.wantAt (stepCx st) rfl]
  rw [trBinary.eq_def]
  simp only [l,r]
  have left := spec (asBool (invokeHit h))
  have right := spec (asBool (changeHit h))
  apply success
  mvcgen [left,right] <;> rfl

theorem alwaysSteps (h : Reads st) :
    trTemp st .int 400 RangeState.Closed (context st bounds alwaysTick) stepFormula =
      .ok infinitelyOften := by
  simp only [stepFormula,unaryCall,varRef,path,trTemp,ident,Bind.bind,Except.bind]
  erw [stepClosure h]; rfl

theorem tickLookup (h : Reads st) :
    refFn st (tickRef.expr bounds alwaysTick) = .ok (resolved bounds alwaysTick) := by
  simp only [refFn,Ref.expr,refPath,Bind.bind,Except.bind,pure,Except.pure,pathKey,tickRef]
  rw [h.tickName]
  erw [h.tickDecl]; rfl

theorem timesLookup (h : Reads st) :
    refFn st (timesRef.expr bounds allTimes) = .ok (resolved bounds allTimes) := by
  simp only [refFn,Ref.expr,refPath,Bind.bind,Except.bind,pure,Except.pure,pathKey,timesRef]
  rw [h.timesName]
  erw [h.timesDecl]; rfl

theorem tickProperty (h : Reads st) :
    trProp st .int (tickRef.expr bounds alwaysTick) = .ok ("always_tick",infinitelyOften) := by
  rw [trProp,tickLookup h]
  simp only [resolved,alwaysTick,Bind.bind,Except.bind,
    Option.isSome_none,List.isEmpty_nil,Bool.not_true,Bool.or_self,Bool.false_eq_true,↓reduceIte]
  erw [alwaysSteps h]; rfl

theorem timesProperty (h : Reads st) :
    trProp st .int (timesRef.expr bounds allTimes) = .ok ("all_times",everyHour) := by
  rw [trProp,timesLookup h]
  simp only [resolved,allTimes,Bind.bind,Except.bind,
    Option.isSome_none,List.isEmpty_nil,Bool.not_true,Bool.or_self,Bool.false_eq_true,↓reduceIte]
  erw [allHours h]; rfl

end Pipeline.Surface.Tr.LiveClock
