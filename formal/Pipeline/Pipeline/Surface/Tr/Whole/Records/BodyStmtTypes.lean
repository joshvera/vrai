import Pipeline.Surface.Tr.Whole.Records.BodyExprRuns
import Pipeline.Surface.Tr.Whole.Records.CheckerLemmas

/-! F0019, #440. Recover the type emitted by the two expression
wrappers from a successful check. A destructuring binding needs
component compatibility, while an uncoerced guard needs equality. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.TypeWrite
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory (bindRun)

variable {d : Nat} {b m z : St} {x : SExpr} {w : Option Check.Ty} {v y : V}

theorem compatibleSelf (t : Check.Ty) : Check.compatible t t = true := by
  rw [Check.compatible.eq_def, ite_eq_left (by simp)]

theorem coerced {t} (accepted : Check.compatible v.ty t = true) :
    Check.compatible v.ty (Check.coerce v t).ty = true := by
  unfold Check.coerce
  split
  · exact compatibleSelf _
  split
  · rename_i narrow
    unfold Check.narrowsToNat at narrow
    have := eq_of_beq (Bool.and_eq_true_iff.mp narrow).2
    subst t
    split <;> first | exact accepted | split <;> exact accepted
  · simp only [Check.coerceTy]
    repeat' first | exact compatibleSelf _ | exact accepted | contradiction | split

def slot (s : St) (key : String) (sp : Span) :=
  if s.inMono || s.synthetic then s.monoTy.get? (key,s.cur,sp.lo,sp.hi)
  else s.tyAt.get? (s.cur,sp.lo,sp.hi)

/-- An instance with a prior incompatible write will fail the scan.
An ordinary check fails immediately on conflicting types. -/
def Clean (s : St) (key : String) (sp : Span) : Prop :=
  (s.inMono || s.synthetic) = true →
    s.within = some key ∧ s.monoClash.contains (key,s.cur,sp.lo,sp.hi) = false

def Stored (s : St) (sp : Span) (t : Check.Ty) : Prop :=
  ∀ key, s.record = true → Clean s key sp → slot s key sp = some t

set_option maxHeartbeats 1000000 in
/-- Both recording paths emit the intrinsic type before coercion. -/
theorem inner (body : (Check.exprBodyAt d x w).run b = .ok (v,m))
    (run : (Check.exprInnerAt (d+1) x w).run b = .ok (v,z)) : Stored z x.sp v.ty := by
  intro key recFlag clean
  have r1 := (((BodyHistory.Pass.step (d+1)).exprInnerAt x w).run (b := true) run).record
  have r2 := (((BodyHistory.Pass.step d).exprBodyAt x w).run (b := true) body).record
  have active := r2.trans (r1.symm.trans recFlag)
  rw [Check.exprInnerAt,StateT.run_bind,body,BodyHistory.okBind] at run
  clear r1 r2 recFlag body
  cases mono : m.inMono <;> cases syn : m.synthetic
  all_goals
    repeat' first
      | simp only [StateT.run_bind,StateT.run_get,StateT.run_set,StateT.run_pure,
          pure_bind,Check.unit,mono,syn,active,Bool.not_false,Bool.not_true,
          Bool.true_or,Bool.false_or,Bool.true_and,Bool.false_eq_true,↓reduceIte] at run
      | split at run
      | cases run
  all_goals
    simp_all [Clean,slot]
  all_goals exact clean.2.1 clean.1

set_option maxHeartbeats 1500000 in
/-- A coercion can change the destination table alone. A nonnegative
literal narrowing to Nat rewrites the type slot itself. -/
theorem expected {t : Check.Ty} (stored : Stored m x.sp v.ty)
    (ok : Check.compatible v.ty t = true)
    (run : (Check.expectedV x v (some t)).run m = .ok (y,z)) :
    Stored z x.sp v.ty ∨ Stored z x.sp y.ty := by
  simp only [Check.expectedV,ok,Bool.not_true,Bool.false_and,Bool.false_eq_true,↓reduceIte] at run
  simp only [Check.expectTy,ok,↓reduceIte,pure_bind] at run
  split at run <;> split at run <;> (try split at run)
  all_goals try solve | cases run
  all_goals
    obtain ⟨_,_,get,final⟩ := bindRun run
    cases get
    clear run
    repeat' first | cases final | split at final
  all_goals try exact .inl stored
  -- Only the literal branches replace the recorded expression type.
  all_goals
    have lit : (Check.narrowsToNat v.ty t && (v.lit.map fun n => decide (n ≥ 0)).getD false) = true :=
      by assumption
    have narrow := (Bool.and_eq_true_iff.mp lit).1
    have nat : (Check.coerce v t).ty = .nat := by
      have ne : ¬v.ty == t := by
        intro eq; have := eq_of_beq eq
        rw [this] at narrow
        cases t <;> contradiction
      rw [Check.coerce,Check.needsCoerce.eq_def,ite_eq_right ne,ite_eq_left narrow]
      simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte,narrow]
      split <;> first | rfl | split <;> rfl
    rw [nat]
    right
    intro key record clean
    simp_all [Clean,slot]

/-- Only transport from the checked post-state is left to the recording
history. The selected read may use the ordinary fallback. -/
def Survives (c : Cx) (z : St) (sp : Span) : Prop :=
  Clean z c.key sp ∧ c.tyAtRec c.unit sp = slot z c.key sp

theorem agreement {c : Cx} (run : (Check.exprAt d x w).run b = .ok (y,z))
    (record : b.record = true) (keep : Survives c z x.sp) :
    ∃ t, c.tyAtRec c.unit x.sp = some t ∧ Check.compatible t y.ty = true ∧
      (w = none → t = y.ty) := by
  have active := (((BodyHistory.Pass.step d).exprAt x w).run (b := true) run).record.trans record
  obtain ⟨i,raw,m,_,trace⟩ := BodyExpr.traceExpr run
  obtain ⟨a,inside,meet,_⟩ := trace.continuation
  have write := inner trace.body inside
  rw [keep.2]
  cases w with
  | none =>
    cases meet
    exact ⟨_,write _ active keep.1,compatibleSelf _,fun _ => rfl⟩
  | some t =>
    have accept := trace.accepts t rfl
    rcases expected write accept meet with before | after
    · exact ⟨_,before _ active keep.1,by rw [trace.resultEq]; exact coerced accept,by simp⟩
    · exact ⟨_,after _ active keep.1,compatibleSelf _,by simp⟩

theorem read {c : Cx} {raw} (run : (Check.exprAt d x w).run b = .ok (y,z))
    (record : b.record = true) (keep : Survives c z x.sp)
    (found : c.checkTy x.sp = .ok raw) :
    Check.compatible raw y.ty = true ∧ (w = none → raw = y.ty) := by
  obtain ⟨t,eq,answer⟩ := agreement run record keep
  rw [Cx.checkTy,eq] at found
  cases found
  exact answer

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.TypeWrite
