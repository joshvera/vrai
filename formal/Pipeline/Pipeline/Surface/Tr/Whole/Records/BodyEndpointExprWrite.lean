import Pipeline.Surface.Tr.Whole.Records.BodyEndpointConstValue

/-! F0019, #440. A first ordinary write happens in the expression body
or at its intrinsic recording. The subsequent expected-type check may
narrow a literal but cannot supply the first type for that address. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.Early
open _root_.Surface BodyHistory
open _root_.Surface.Check (St V)

variable {b a m z : St} {u d : Nat} {t : Span} {e : Expr} {w : Option Check.Ty} {v raw : V}

theorem Written.insertion {sp : Span} {ty : Check.Ty} (hit : Written u t a z)
    (write : z.tyAt = a.tyAt.insert (a.cur,sp.lo,sp.hi) ty) :
    a.cur = u ∧ sp = t := by
  have used := hit.2
  rw [write,Std.HashMap.get?_eq_getElem?,Std.HashMap.getElem?_insert] at used
  split at used
  · rename_i same
    obtain ⟨unit,lo,hi⟩ := (Prod.mk.inj (eq_of_beq same)).imp_right Prod.mk.inj
    exact ⟨unit,congr (congrArg Span.mk lo) hi⟩
  exact (used (by rw [← Std.HashMap.get?_eq_getElem?]; exact hit.1)).elim

/-- An intrinsic probe may stop here, before any expected type is applied.
Keep its raw type even if a later full check observes Nat instead. -/
theorem Written.stamp (hit : Written u t a m)
    (body : (Check.exprBodyAt d e w).run b = .ok (raw,a))
    (inner : (Check.exprInnerAt (d+1) e w).run b = .ok (raw,m)) :
    a.cur = u ∧ e.sp = t ∧ a.record = true ∧ (a.inMono || a.synthetic) = false ∧
      m.tyAt.get? (u,t.lo,t.hi) = some raw.ty := by
  cases mode : a.inMono || a.synthetic with
  | true => exact (hit.changed (RecordingFrame.specializedStamp body inner mode).2.1).elim
  | false =>
    obtain ⟨mono,syn⟩ := Bool.or_eq_false_iff.mp mode
    rw [Check.exprInnerAt,StateT.run_bind,body,okBind] at inner
    cases active : a.record <;>
      repeat' first
        | simp only [StateT.run_bind,StateT.run_get,StateT.run_set,StateT.run_pure,pure_bind,
            Check.unit,mono,syn,active,Bool.not_false,Bool.false_or,Bool.true_and,
            Bool.false_and,Bool.false_eq_true,↓reduceIte] at inner
        | split at inner
        | contradiction
        | cases inner
    all_goals try exact (hit.changed rfl).elim
    all_goals
      obtain ⟨rfl,rfl⟩ := Written.insertion (sp := e.sp) (ty := raw.ty) hit rfl
      exact ⟨rfl,rfl,rfl,rfl,by simp [Std.HashMap.get?_eq_getElem?]⟩

/-- The activity hypothesis is derived at the preceding intrinsic check.
An isolated expectedV applied to a fabricated raw value need not have it. -/
theorem Written.notExpected (hit : Written u t m z)
    (active : BodyExpr.ActiveType m e.sp)
    (meet : (Check.expectedV e raw w).run m = .ok (v,z)) : False := by
  cases w with
  | none => cases meet; exact hit.changed rfl
  | some ty =>
    have ok := (BodyExpr.expectedResult meet).1 ty rfl
    simp only [Check.expectedV,ok,Bool.not_true,Bool.false_and,Bool.false_eq_true,↓reduceIte] at meet
    simp only [Check.expectTy,ok,↓reduceIte,pure_bind] at meet
    split at meet <;> split at meet <;> (try split at meet)
    all_goals try solve | cases meet
    all_goals
      obtain ⟨_,_,read,final⟩ := bindRun meet
      cases read
      clear meet
      repeat' first | cases final | split at final
    all_goals try exact hit.changed rfl
    all_goals
      obtain ⟨rfl,rfl⟩ := Written.insertion (sp := e.sp) (ty := .nat) hit rfl
      have on : m.record = true := by
        have off : ¬ (!m.record) = true := by assumption
        simpa using off
      have plain : ¬ (m.inMono || m.synthetic) = true := by assumption
      specialize active on
      rw [ite_eq_right plain] at active
      exact active hit.1

/-- The first type at an ordinary address, before literal narrowing.
The unit is taken from the checker, even when a nested declaration
temporarily changed the caller's current unit. -/
structure RootWrite (u : Nat) (t : Span) (b a m : St) (e : Expr) (raw : V) : Prop where
  unit : b.cur = u
  span : e.sp = t
  recording : b.record = true
  ordinary : (b.inMono || b.synthetic) = false
  fresh : a.tyAt.get? (u,t.lo,t.hi) = none
  intrinsic : m.tyAt.get? (u,t.lo,t.hi) = some raw.ty

theorem Written.inner (hit : Written u t b m)
    (body : (Check.exprBodyAt d e w).run b = .ok (raw,a))
    (inner : (Check.exprInnerAt (d+1) e w).run b = .ok (raw,m)) :
    Written u t b a ∨ RootWrite u t b a m e raw := by
  rcases hit.cut a with child | here
  · exact .inl child
  obtain ⟨unit,span,on,plain,slot⟩ := here.stamp body inner
  have step := ((Pass.step d).exprBodyAt e w).progress (b := true) body
  have owner : PathVisit.owner a = PathVisit.owner b :=
    PathVisit.inactiveOwner fun {_} off h =>
      ((Slots.step d).exprBodyAt _ _ (.inr (fun live => (off live).elim)) h body).1
  exact .inr ⟨step.cur.symm.trans unit,span,step.record.symm.trans on,
    (Prod.mk.inj owner).2.symm.trans plain,here.1,slot⟩

theorem Written.beforeExpected (hit : Written u t b z)
    (inner : (Check.exprInnerAt (d+1) e w).run b = .ok (raw,m))
    (meet : (Check.expectedV e raw w).run m = .ok (v,z)) : Written u t b m := by
  rcases hit.cut m with first | late
  · exact first
  exact (late.notExpected (BodyExpr.innerActive inner) meet).elim

/-- Use the same cut for full checks and for intrinsic-only operands.
In particular, no expected check is manufactured for a probe. -/
theorem Written.value (hit : Written u t b z) (run : ValueRun d b e w z) :
    ∃ raw a m, (Check.exprBodyAt d e w).run b = .ok (raw,a) ∧
      (Check.exprInnerAt (d+1) e w).run b = .ok (raw,m) ∧
      (m = z ∨ ∃ v, (Check.expectedV e raw w).run m = .ok (v,z)) ∧
      (Written u t b a ∨ RootWrite u t b a m e raw) := by
  obtain ⟨v,full | inner⟩ := run
  · rw [Check.exprAt] at full
    obtain ⟨raw,m,inner,meet⟩ := bindRun full
    obtain ⟨a,body⟩ := BodyExpr.innerRun inner
    exact ⟨raw,a,m,body,inner,.inr ⟨v,meet⟩,(hit.beforeExpected inner meet).inner body inner⟩
  obtain ⟨a,body⟩ := BodyExpr.innerRun inner
  exact ⟨v,a,z,body,inner,.inl rfl,hit.inner body inner⟩

/-- At any other address both recording paths reduce to a strictly
smaller body check. The same holds for synthetic or specialized visits. -/
theorem Written.below (hit : Written u t b z) (run : ValueRun d b e w z)
    (away : b.cur ≠ u ∨ e.sp ≠ t ∨ (b.inMono || b.synthetic) = true) :
    ∃ raw a, (Check.exprBodyAt d e w).run b = .ok (raw,a) ∧ Written u t b a := by
  obtain ⟨_,_,_,body,_,_,child | root⟩ := hit.value run
  · exact ⟨_,_,body,child⟩
  rcases away with unit | span | mode
  · exact (unit root.unit).elim
  · exact (span root.span).elim
  · rw [root.ordinary] at mode; contradiction

/-- Every ordinary slot already present before body checking has a
concrete checker body and an intrinsic exit at the original depth. -/
theorem declarationExpression {g model st} {hist : History g model st} (p : Phases hist)
    {rs : BodyLimits.RequestRoots st} (selected : BodyLimits.roots st = .ok rs)
    (used : p.declared.tyAt.get? (u,t.lo,t.hi) ≠ none) :
    ∃ d b a m e w raw, d+2 ≤ checkDepth ∧ Valid b ∧ Index.Good (Index.extent b) w ∧
      (Check.exprBodyAt d e w).run b = .ok (raw,a) ∧
      (Check.exprInnerAt (d+1) e w).run b = .ok (raw,m) ∧
      (Written u t b a ∨ RootWrite u t b a m e raw) := by
  obtain ⟨_,_,_,_,_,_,le,valid,good,run,hit⟩ := expressionWriter (t := t) p selected used
  obtain ⟨_,_,_,rfl,trace⟩ := BodyExpr.traceExpr run
  obtain ⟨_,inner,meet,_⟩ := trace.continuation
  exact ⟨_,_,_,_,_,_,_,le,valid,good,trace.body,inner,
    (hit.beforeExpected inner meet).inner trace.body inner⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.Early
