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

theorem ReflectsLocals.annotation {ann : BodyStmt.Ann} {w}
    (prev : ReflectsLocals b c) (run : (ann.mapM (Check.tyAt d)).run b = .ok (w,z)) :
    ReflectsLocals z c := by
  cases ann with
  | none => cases run; exact prev
  | some te =>
    rw [Option.mapM_some,← bind_pure_comp] at run
    obtain ⟨_,_,ty,ret⟩ := BodyHistory.bindRun run
    cases ret
    exact prev.restore (((BodyExpr.Lexical.step d).tyAt te).run ty).1

private theorem afterName {x : Ident} {path pat t o}
    (prev : ReflectsLocals b c)
    (run : (Check.letPatternAt d (.mk (.path ⟨[x],path⟩) pat) t o).run b = .ok ((),z))
    (plain : b.structLets = false) : ReflectsLocals z (c.bind x.text) := by
  intro name absent
  rw [BodyBindings.patternVisible plain run] at absent
  cases d with
  | zero => rw [Check.letPatternAt] at run; contradiction
  | succ =>
    by_cases eq : name = x.text
    · simp [BodyBindings.writes,BindingOrigin.name,Check.pathText,eq] at absent
    simp [BodyBindings.writes,BindingOrigin.name,Check.pathText,Ne.symm eq] at absent
    simp only [Cx.bind,Cx.bindVar,List.lookup_cons,beq_eq_false_iff_ne.mpr eq]
    exact prev _ absent

theorem ReflectsLocals.valueMove {stmt : SStmt} {cost Δ next}
    (prev : ReflectsLocals b c) (plain : b.structLets = false)
    (head : (BodyStmt.binding d stmt).run b = .ok ((),z))
    (move : BodyStmt.Move Γ c n z false stmt cost Δ next) : ReflectsLocals z next := by
  cases move with
  | name | pattern =>
    obtain ⟨_,_,⟨_,_,_,ann,rhs,_,pat⟩⟩ := BodyStmt.rhsRun head
    have start := (prev.annotation ann).restore (BodyExpr.exprPreserves rhs).1
    have mode := (((BodyHistory.Pass.step d).exprAt _ _).run (b := true) rhs).structLets.trans
      ((BodyBindings.annotationPass ann).structLets.trans plain)
    first
    | exact afterName start pat mode
    | exact ReflectsLocals.sameRead (c := c.deeper) start (BodyBindings.valueReads mode pat (by assumption))

theorem predicateLocals (selected : BodyLimits.roots st = .ok rs)
    (site : StmtReached rs false d b ss tail n Γ c) : ReflectsLocals b c := by
  obtain ⟨g,model,hc⟩ := site.checked
  have path := site.path
  clear site
  generalize eq : false = step at path
  suffices b.structLets = false ∧ ReflectsLocals b c from this.2
  induction path with
  | root entry _ =>
    refine ⟨?_,ReflectsLocals.root hc selected entry⟩
    obtain ⟨sig,hit,_⟩ := BodySound.requestedArity entry.requested
    obtain ⟨_,_,_,atQ,_,_,_,_,_,_,entered⟩ := committedVisit hc selected entry hit
    cases entered
    exact BodyStmt.plainAt atQ
  | suffix _ head move ih =>
    subst step
    obtain ⟨plain,prev⟩ := ih
    exact ⟨(BodyStmt.headEffect head).structLets.trans plain,prev.valueMove plain head move⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
