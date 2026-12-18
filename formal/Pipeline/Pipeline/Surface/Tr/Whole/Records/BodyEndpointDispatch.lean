import Pipeline.Surface.Tr.Whole.Records.BodyEndpointBinder

/-! F0019, #440. A computed bound may resolve a callable before the
declaration pass ends. Only its actual name write and callable suffix
are needed to exclude a missing function signature. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory
open BodyLimits (ScanCx roots resolved)
open BodyLimits.Failure (resolutionClash)
open NamedDispatch

variable {c : ScanCx} {g : Graph} {m : String} {rs : BodyLimits.RequestRoots c.st}
  {b a z : St} {d n : Nat} {x e : Expr} {s sp loc site : Span} {f : Ident}
  {w : Option Check.Ty} {v : V} {p : _root_.Surface.Path} {args : List Arg}

theorem EndpointRegion.nameRead {u r} (reg : EndpointRegion c c.st b z)
    (run : ValueRun d b e w z) (body : (Check.exprBodyAt d e w).run b = .ok (v,a))
    (hc : Check.checkModel g m true = .ok c.st)
    (clean : resolutionClash c site = false)
    (note : (Check.noteRes site r).run u = .ok ((),a)) : resolved c site = some r := by
  obtain ⟨pre,same⟩ := run.progressOwner
  obtain ⟨owner,mode⟩ := Prod.mk.inj same
  exact run.resolvedWrite body reg.home reg.later.resolutions (pre.record.trans reg.active)
    (fun on => owner.trans (reg.owner (mode.symm.trans on))) (EndpointValue.freeAt reg hc same)
    clean note

/-- Keep the checked constructor row for the separate table argument.
The checker may still be filling nominal declarations at this point. -/
def EndpointTagGap (c : ScanCx) (site : Span) : Prop :=
  ∃ t i, resolved c site = some (.ctor t i) ∧ (BodyLimits.ctors c t)[i]? = none ∧
    ∃ a, RecordVisit.Tag a t i ∧ Index.Good (Index.extent a) t ∧ Pass.CallFrame a c.st

theorem EndpointRegion.callGap (reg : EndpointRegion c c.st b z)
    (run : ValueRun d b e w z) (body : (Check.exprBodyAt d e w).run b = .ok (v,a))
    (hc : Check.checkModel g m true = .ok c.st) (selected : roots c.st = .ok rs)
    (clean : resolutionClash c site = false) (write : LocalWrite site a)
    (gap : Requirements.CallGap c site loc) : EndpointTagGap c site := by
  obtain ⟨u,r,note,target⟩ := write
  have read := reg.nameRead run body hc clean note
  have tail := (reg.body run body).calls
  cases target with
  | fn sig after =>
    have hit := DispatchTarget.functionAt sig (after.calls.trans tail) selected
    exact (hit.excludes read hc selected gap).elim
  | tag found valid after =>
    cases gap with
    | invoke fn => cases Option.some.inj (fn.symm.trans read)
    | ctor row miss =>
      cases Option.some.inj (row.symm.trans read)
      exact ⟨_,_,read,miss,_,found,valid,after.calls.trans tail⟩

namespace EndpointValue

/-- A specialized call always writes its target, even when the
generic type's source name coincides with a builtin. -/
theorem specializedGap {ts mem}
    (seen : EndpointValue c c.st (.mk (.call (.mk (.genericPath p ts (some mem)) sp) args) s))
    (hc : Check.checkModel g m true = .ok c.st) (selected : roots c.st = .ok rs)
    (bad : (Requirements.forValue c n s (.call (.mk (.genericPath p ts (some mem)) sp) args)).issue
      loc .missingRecord) : EndpointTagGap c p.span := by
  obtain ⟨clean,_,gap⟩ := Requirements.callReady (p := p)
    (x := .mk (.genericPath p ts (some mem)) sp) (.inr ⟨_,_,_,rfl⟩) bad
  obtain ⟨d,_,_,_,run,_,reg⟩ := seen
  obtain ⟨_,_,body,_⟩ := run.body
  refine reg.callGap run body hc selected clean ?_ gap
  cases d with
  | zero => rw [Check.exprBodyAt] at body; contradiction
  | succ d =>
    rw [Check.exprBodyAt.eq_def] at body
    dsimp only [Expr.k] at body
    cases d with
    | zero => rw [Check.callExprAt] at body; contradiction
    | succ => exact Specialized.localWrite body reg.valid

end EndpointValue

namespace EndpointRegion

/-- Only an implicit builtin can leave a function resolution without
a matching signature. Retain its exact visit for the absence proof. -/
theorem namedGap (reg : EndpointRegion c c.st b z)
    (run : ValueRun d b (.mk (.call (.mk (.path p) sp) args) s) w z)
    (good : Index.Good (Index.extent b) w) (ok : BodyLimits.site c s = .ok ())
    (hc : Check.checkModel g m true = .ok c.st) (selected : roots c.st = .ok rs)
    (bad : (Requirements.forValue c n s (.call (.mk (.path p) sp) args)).issue loc .missingRecord) :
    EndpointTagGap c p.span ∨
      Vacant (.mk (.call (.mk (.path p) sp) args) s) p.span b z := by
  obtain ⟨clean,plain,gap⟩ := Requirements.callReady (p := p)
    (x := .mk (.path p) sp) (.inl ⟨_,rfl⟩) bad
  obtain ⟨v,a,body,_⟩ := run.body
  have call := body
  cases d with
  | zero => rw [Check.exprBodyAt] at call; contradiction
  | succ d =>
    rw [Check.exprBodyAt.eq_def] at call
    dsimp only [Expr.k] at call
    cases d with
    | zero => rw [Check.callExprAt] at call; contradiction
    | succ =>
      rcases classifyAt call reg.valid good plain with builtin | write
      · refine .inr (builtin.inferredWith ok run ?_ call).vacant
        intro rat _
        have agree := reg.agreement run hc ok body
        rw [rat] at agree
        exact Or.resolve_right agree fun h => by cases h.1
      exact .inl (reg.callGap run body hc selected clean write gap)

end EndpointRegion

theorem ValueRun.methodName (run : ValueRun d b (.mk (.method x f args) s) w z)
    (later : Pass.CallFrame a c.st) (selected : roots c.st = .ok rs)
    (body : (Check.exprBodyAt d (.mk (.method x f args) s) w).run b = .ok (v,a)) :
    DispatchWrite c f.span a ∨ Vacant (.mk (.method x f args) s) f.span b z := by
  have check := body
  cases d with
  | zero => rw [Check.exprBodyAt] at check; contradiction
  | succ d =>
    rw [Check.exprBodyAt.eq_def] at check
    dsimp only [Expr.k] at check
    cases d with
    | zero => rw [Check.methodExprAt] at check; contradiction
    | succ =>
      rcases MethodName.classify (c := c) check later selected with
        write | safe
      · exact .inl write
      exact .inr (methodVacant run body safe)

namespace EndpointRegion

/-- Both direct and fallback self calls have a signature. A remaining
lookup failure is confined to a method whose checker wrote no name. -/
theorem methodGap (reg : EndpointRegion c c.st b z)
    (run : ValueRun d b (.mk (.method x f args) s) w z)
    (hc : Check.checkModel g m true = .ok c.st) (selected : roots c.st = .ok rs)
    (bad : (Requirements.forValue c n s (.method x f args)).issue loc .missingRecord) :
    Vacant (.mk (.method x f args) s) f.span b z := by
  obtain ⟨v,a,body,after⟩ := run.body
  rcases run.methodName (c := c) (after.calls.trans reg.calls) selected body with ⟨_,_,note,target⟩ | safe
  · have read := reg.nameRead run body hc (Requirements.methodReady bad).1 note
    exact (target.excludes read hc selected (Requirements.methodGap bad)).elim
  exact safe

/-- A derived field resolves through a row installed by declareDerived.
A failed field lookup can only be on the stored-field path. -/
theorem fieldGap (reg : EndpointRegion c c.st b z)
    (run : ValueRun d b (.mk (.field x f) s) w z)
    (hc : Check.checkModel g m true = .ok c.st) (selected : roots c.st = .ok rs)
    (bad : (Requirements.forValue c n s (.field x f)).issue loc .missingRecord) :
    Vacant (.mk (.field x f) s) f.span b z := by
  obtain ⟨v,a,body,after⟩ := run.body
  rcases fieldName run body with hole | ⟨u,o,key,t,row,note⟩
  · exact hole
  obtain ⟨history⟩ := checkedHistory hc
  have unique := Pass.unique (BodyLimits.roots_distinctDeclarations selected)
  have log := (Index.headerEnv history).log unique
  have pre := run.progressOwner.1
  have known : Pass.Getters b := reg.valid.getters (log.earlier reg.input (pre.order.trans reg.calls.order))
  have knowZ : Pass.Getters z := pre.getters.valid (reg.calls.order.sublist.nodup unique.order) known
  have wrote := (Pass.Safe.noteRes _ _).progress (b := true) note
  obtain ⟨ps,sig⟩ := knowZ (after.getters.keep (wrote.getters.keep row))
  have read := reg.nameRead run body hc (Requirements.fieldReady bad).1 note
  have target := DispatchTarget.functionAt sig reg.calls selected
  exact (target.excludes read hc selected (Requirements.fieldGap bad)).elim

end EndpointRegion
end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
