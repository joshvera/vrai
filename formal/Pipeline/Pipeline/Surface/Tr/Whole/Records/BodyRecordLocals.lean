import Pipeline.Surface.Tr.Whole.Records.BodyRecordScope

/-! F0019, #440. A shorthand missing from the checker must not
accidentally select a translator local with the same spelling. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyStmt (StmtReached StmtPath)
open BodyBindings (visible)

variable {st b z : St} {rs : BodyLimits.RequestRoots st} {c : Cx}
  {act : Bool} {Γ : TyEnv} {d n : Nat} {tail : SExpr} {ss : List SStmt}

def ReflectsLocals (b : St) (c : Cx) : Prop :=
  ∀ name, visible b name = none → c.locals.lookup name = none

theorem ReflectsLocals.restore (prev : ReflectsLocals b c) (same : z.body = b.body) :
    ReflectsLocals z c := by
  intro name absent
  unfold visible at absent
  rw [same] at absent
  exact prev name absent

theorem ReflectsLocals.sameRead {next : Cx} {os : List BindingOrigin}
    (prev : ReflectsLocals b c) (reads : ∀ name, BodyBindings.SameRead b z c next os name) :
    ReflectsLocals z next := by
  intro name absent
  have h := reads name
  unfold BodyBindings.SameRead at h
  split at h
  · rw [h.2]
    exact prev _ (h.1.symm.trans absent)
  obtain ⟨_,_,_,_,seen,_⟩ := h
  rw [absent] at seen
  contradiction

theorem ReflectsLocals.root {root : BodyLimits.Root} {g : Graph} {model : String}
    (hc : Check.checkModel g model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs)
    (entry : BodyEntry.Entry rs act root b c) : ReflectsLocals b c := by
  obtain ⟨sig,hit,_⟩ := BodySound.requestedArity entry.requested
  obtain ⟨w,i,q,atQ,_,item,_,same,_,_,entered⟩ := committedVisit hc selected entry hit
  have scopes := atQ.installed.locals
  rw [same,item] at scopes
  have call : c.locals = [] ∨ (sig.params = [rs.state] ∧
      c = (Cx.forCall st root.unit root.key root.fn.name.text).bindState root.fn) := by
    cases act with
    | true =>
      rcases entry.requested with ⟨_,_,rfl⟩ | ⟨_,next,ctx⟩
      · exact .inl rfl
      rw [next] at hit
      cases hit
      exact .inr ⟨rfl,ctx⟩
    | false =>
      obtain ⟨⟨_,test,_,eq⟩,ctx⟩ := entry.requested
      have found := test.property
      unfold BodyLimits.BooleanAt at found
      rw [eq,found] at hit
      cases hit
      exact .inr ⟨rfl,ctx⟩
  cases entered
  intro name absent
  change (([] :: q.start.body.scopes).findSome? fun sc => sc.lookup name) = none at absent
  rw [scopes] at absent
  rcases call with empty | ⟨one,rfl⟩
  · rw [empty]; rfl
  rw [Cx.bindState]
  split
  · rename_i x ty sp recv params
    simp [BodyHistory.parameterScope,BodyHistory.paramEntry,recv,params,one] at absent
    simp [Cx.bindVar,absent]
  rfl

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
