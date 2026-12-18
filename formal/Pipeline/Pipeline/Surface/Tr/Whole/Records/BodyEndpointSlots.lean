import Pipeline.Surface.Tr.Whole.Records.BodyEndpointRun
import Pipeline.Surface.Tr.Whole.Records.BodyExprWrites

/-! F0019, #440. An endpoint may be checked before the declaration
pass finishes. Later registration and body checks preserve occupied
addresses even when an expected type narrows a recorded literal. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory

variable {b z : St} {e : _root_.Surface.Expr} {v : V} {d : Nat}

set_option maxHeartbeats 1500000 in
theorem BodyExpr.ActiveType.expected {w y} (active : BodyExpr.ActiveType b e.sp)
    (run : (Check.expectedV e v w).run b = .ok (y,z)) : BodyExpr.ActiveType z e.sp := by
  cases w with
  | none => cases run; exact active
  | some t =>
    have ok := (BodyExpr.expectedResult run).1 t rfl
    simp only [Check.expectedV,ok,Bool.not_true,Bool.false_and,Bool.false_eq_true,↓reduceIte] at run
    simp only [Check.expectTy,ok,↓reduceIte,pure_bind] at run
    split at run <;> split at run <;> (try split at run)
    all_goals try solve | cases run
    all_goals
      obtain ⟨_,_,get,final⟩ := bindRun run
      cases get
      clear run
      repeat' first | cases final | split at final
    all_goals try exact active
    all_goals simp_all [BodyExpr.ActiveType,Std.HashMap.get?_eq_getElem?]

theorem BodyHistory.Slots.Write.occupied (write : Slots.Write e z) :
    BodyExpr.ActiveType z e.sp := by
  obtain ⟨depth,_,_,_,_,run | run⟩ := write
  · obtain ⟨_,_,_,_,trace⟩ := BodyExpr.traceExpr run
    obtain ⟨_,inner,meet,_⟩ := trace.continuation
    exact (BodyExpr.innerActive inner).expected meet
  · cases depth with
    | zero => rw [Check.exprInnerAt] at run; contradiction
    | succ => exact BodyExpr.innerActive run

namespace BodyLayout.EndpointRun
open BodyLimits (ScanCx)
variable {c : ScanCx} {key : String}

/-- The checker installs a key for every specialized visit. Recover
the option itself before using the bound table's string projection. -/
theorem owned (run : EndpointRun c key e d b z v)
    (on : (z.inMono || z.synthetic) = true) : z.within = some c.key := by
  have installed := run.indices.2.1.owned on
  have eq := run.owner
  rw [ite_eq_left on] at eq
  cases h : z.within with
  | none => rw [h] at installed; contradiction
  | some _ => rw [h] at eq; exact congrArg some eq.symm

/-- The lookup at the original address survives every later checker
phase. A specialized recording must use its own owner. -/
theorem occupied (run : EndpointRun c key e d b z v) :
    Index.occupied c.st (if z.inMono || z.synthetic then some c.key else none)
      (c.unit,e.sp.lo,e.sp.hi) := by
  have h := run.recorded.1.occupied run.recorded.1.active
  rw [← run.unit,← run.progress.cur]
  apply run.slots
  split at h
  · rename_i on
    rw [ite_eq_left on]
    exact h _ (run.owned on)
  · rename_i off
    rw [ite_eq_right off]
    exact h

theorem present (run : EndpointRun c key e d b z v) :
    ∃ t, BodyLimits.typed c e.sp = some t := by
  have h := run.occupied
  unfold BodyLimits.typed Cx.tyAtRec
  cases m : c.st.monoTy.get? (c.key,c.unit,e.sp.lo,e.sp.hi) with
  | some t => exact ⟨t,rfl⟩
  | none =>
    split at h
    · exact False.elim (h m)
    · exact Option.ne_none_iff_exists'.mp h

theorem checkedValue (run : EndpointRun c key e d b z v) :
    CheckedValue c e := by
  obtain ⟨_,_,_,_,trace⟩ := BodyExpr.traceExpr run.checked
  exact ⟨⟨_,_,_,_,_,trace.body⟩,run.present⟩

theorem ordinary (run : EndpointRun c key e d b z v)
    (off : (z.inMono || z.synthetic) = false) :
    c.st.tyAt.get? (c.unit,e.sp.lo,e.sp.hi) ≠ none := by
  have stored := run.occupied
  rw [off] at stored
  exact stored

theorem named (run : EndpointRun c key e d b z v) (keyed : c.key ≠ "") :
    c.st.monoTy.get? (c.key,c.unit,e.sp.lo,e.sp.hi) ≠ none := by
  have same := Prod.mk.inj (PathVisit.exprOwner run.checked)
  have stored := run.occupied
  rw [same.2,(run.specialized keyed).1] at stored
  exact stored

end BodyLayout.EndpointRun
end Pipeline.Surface.Tr.Fragment.Whole.Records
