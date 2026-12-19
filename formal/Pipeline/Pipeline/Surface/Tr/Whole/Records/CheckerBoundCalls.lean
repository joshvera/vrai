import Pipeline.Surface.Tr.Whole.Records.CheckerResolution

/-! F0019, #440. A bound is recorded only after checking its expression.
For a new key, retain the actual first writer and its callable reads.
Later uses may have the same payload but different recording scopes. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Pass
open _root_.Surface
open _root_.Surface.Check (St)

variable {s t u : St}

/-- Once a range has a payload, both its value and its saved
declaration context survive later checks, including equal-key writes. -/
def BoundFrame (s t : St) : Prop :=
  ∀ k v, s.boundExprs.get? k = some v →
    t.boundExprs.get? k = some v ∧ t.boundNames.get? k = s.boundNames.get? k

theorem BoundFrame.same (values : t.boundExprs = s.boundExprs)
    (owners : t.boundNames = s.boundNames) : BoundFrame s t := by
  intro k v hit
  rw [values,owners]
  exact ⟨hit,rfl⟩

theorem BoundFrame.trans (x : BoundFrame s t) (y : BoundFrame t u) : BoundFrame s u := by
  intro k v hit
  obtain ⟨mid,old⟩ := x k v hit
  obtain ⟨last,owner⟩ := y k v mid
  exact ⟨last,owner.trans old⟩

/-- The signature and resolution evidence refer to the same expression
exit, before recordBound installs its payload and saved scope. -/
def BoundCall (t : St) (k : String) (payload : Check.BoundPayload) : Prop :=
  ∃ d e dec b v post name out,
    (Check.boundConstAt (d+1) e dec).run b = .ok (k,out) ∧
    (Check.withBody (Check.freshBody (.const false))
      (Check.exprAt d e (some .int))).run b = .ok (v,post) ∧
    post.boundExprs.get? k = none ∧ Check.boundPayload e post.cur dec = payload ∧
    Check.recordBound post payload name = .ok (k,out) ∧
    t.boundNames.get? k = some (post.boundInfo name) ∧
    post.record = t.record ∧ post.callableOrder <:+ t.callableOrder ∧
    ResFrame post t ∧
    ∀ {key row}, post.callables.get? key = some row → t.callables.get? key = some row

/-- Only keys first installed in this interval need a witness. A key
present on entry keeps the witness from the preceding interval. -/
def NewBounds (s t : St) : Prop :=
  ∀ k payload, s.boundExprs.get? k = none → t.boundExprs.get? k = some payload →
    BoundCall t k payload

theorem NewBounds.same (values : t.boundExprs = s.boundExprs) : NewBounds s t := by
  intro k payload absent hit
  rw [values,absent] at hit
  contradiction

theorem NewBounds.trans (early : NewBounds s t) (late : NewBounds t u)
    (keep : BoundFrame t u) (active : u.record = t.record)
    (order : t.callableOrder <:+ u.callableOrder) (names : ResFrame t u)
    (calls : ∀ {key row}, t.callables.get? key = some row → u.callables.get? key = some row) :
    NewBounds s u := by
  intro k payload absent hit
  cases mid : t.boundExprs.get? k with
  | none => exact late _ _ mid hit
  | some prior =>
    obtain ⟨found,scope⟩ := keep _ _ mid
    cases Option.some.inj (hit.symm.trans found)
    obtain ⟨d,e,dec,b,v,post,name,out,run,check,fresh,eq,write,owner,record,log,res,read⟩ :=
      early _ _ absent mid
    exact ⟨d,e,dec,b,v,post,name,out,run,check,fresh,eq,write,scope.trans owner,
      record.trans active.symm,log.trans order,res.trans names,fun {_ _} h => calls (read h)⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Pass
