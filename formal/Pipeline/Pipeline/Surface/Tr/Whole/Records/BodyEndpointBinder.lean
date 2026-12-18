import Pipeline.Surface.Tr.Whole.Records.BodyEndpointRecord

/-! F0019, #440. The checker may check a filter before its projection.
Use the actual suffix of the selected part to carry endpoint slots
across intervening patterns, type domains and scope exits. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open BodyHistory
open BodyLimits (ScanCx)
open Conditions (Part)
open NamedDispatch (BlockInputs)

theorem BinderVisit.Visits.trail {b z xs} (visits : BinderVisit.Visits b xs z) :
    Index.TypeTrail b z := by
  induction visits with
  | nil => exact .refl _
  | skip frame _ ih => exact frame.trail.trans ih
  | cons step _ ih =>
    refine Index.TypeTrail.trans ?_ ih
    cases step with
    | part run valid dest => exact Index.Extent.trail (Part.growth valid dest run).1
    | value run valid dest =>
      exact Index.Extent.trail ((Index.step _).exprAt _ _ dest (Index.Extent.refl _) valid run).1
    | type _ trail => exact trail

variable {cut : Check.St} {c : ScanCx} {root : Expr} {p : Part}

theorem EndpointValue.binderPart (seen : EndpointValue c cut root)
    (hit : BinderVisit.CheckedPart root p) :
    match p with
    | .expr e => EndpointValue c cut e
    | .block t => BlockInputs (EndpointValue c cut) t := by
  obtain ⟨_,_,_,_,_,body,good,reg⟩ := seen.body
  obtain ⟨_,_,_,_,_,window,run,dest,_,_,_,_,_,_,_,post,_⟩ := hit reg.valid good body
  have pre := reg.after window.pre (PathVisit.inactiveOwner window.inactive) window.valid
  have inside := pre.before post.trail post.progress.toEffect.calls
  cases p with
  | expr => exact inside.full run dest
  | block => exact inside.block dest run

/-- A type bound starts a new interval at its original writer. Every
other edge retains the unit and recording owner of the current bound. -/
theorem EndpointValue.binderPath {g m k j child leaf err} (seen : EndpointValue c cut root)
    (hc : Check.checkModel g m true = .ok c.st)
    (route : Requirements.BinderChild c root child)
    (path : ChildPath k child j leaf) (gap : Frontier err j leaf) :
    (∃ i fuel e, i ≤ k ∧ EndpointValue c cut e ∧ ChildPath i (.job c fuel (.value e)) j leaf) ∨
      ∃ key u adj fuel e d b z v, c.st.boundExprs.get? key = some (e,u,adj) ∧
        EndpointRun (endpoint c key u) key e d b z v ∧
        ChildPath k (.job (endpoint c key u) fuel (.value e)) j leaf := by
  cases route with
  | value hit => exact .inl ⟨_,_,_,Nat.le_refl _,seen.binderPart hit,path⟩
  | item hit mem =>
    have input : EndpointValue c cut _ := seen.binderPart hit
    exact .inl ⟨_,_,_,Nat.le_refl _,input.element .seq mem,path⟩
  | expected hit =>
    obtain ⟨_,tail⟩ := Operand.expected path gap
    exact .inl ⟨_,_,_,Nat.le_refl _,seen.binderPart hit,tail⟩
  | block hit =>
    obtain ⟨_,_,_,lt,sub,tail⟩ := BlockInputs.follow checked (seen.binderPart hit) path gap
    exact .inl ⟨_,_,_,Nat.le_of_lt lt,sub,tail⟩
  | bound stored =>
    obtain ⟨_,_,_,_,run⟩ := path.endpointRun hc stored gap
    exact .inr ⟨_,_,_,_,_,_,_,_,_,stored,run,path⟩

/-- A nested type domain can switch to a different first writer. Its
recording context changes, but its callable reads still reach the same
selected table as the surrounding comprehension or quantifier. -/
theorem EndpointValue.selectedBinderPath {g m rs k j child leaf err}
    (seen : EndpointValue c c.st root)
    (hc : Check.checkModel g m true = .ok c.st) (selected : BodyLimits.roots c.st = .ok rs)
    (route : Requirements.BinderChild c root child)
    (path : ChildPath k child j leaf) (gap : Frontier err j leaf) :
    ∃ i, ∃ next : ScanCx, ∃ fuel e, i ≤ k ∧ next.st = c.st ∧ EndpointValue next c.st e ∧
      ChildPath i (.job next fuel (.value e)) j leaf := by
  rcases seen.binderPath hc route path gap with
    ⟨i,fuel,e,le,part,tail⟩ | ⟨key,u,_,fuel,e,_,_,_,_,_,run,tail⟩
  · exact ⟨i,c,fuel,e,le,rfl,part,tail⟩
  exact ⟨k,endpoint c key u,fuel,e,Nat.le_refl _,rfl,run.selectedValue selected,tail⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
