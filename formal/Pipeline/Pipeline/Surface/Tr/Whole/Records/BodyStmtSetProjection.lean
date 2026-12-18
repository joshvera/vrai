import Pipeline.Surface.Tr.Whole.Records.BodyStmtSingleton
import Pipeline.Surface.Tr.Whole.Records.BodyQuantSound

/-! F0019, #440. Identify the local projected by a selected set
comprehension, including the final binder of a shadowing prefix. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Quantified
open _root_.Surface TypedTLA
open _root_.Surface.Check (St)
open BodyQuant (LocalBinders UnionPrefix)
open BodyLimits (RequestRoots)
open Front (lay layDepth)

variable {st start m : St} {rs : RequestRoots st} {Γ Δ : TyEnv} {c target : Cx}
  {bs prior : List SBinder} {x : _root_.Surface.Ident} {dom : _root_.Surface.Domain}
  {path name site : Span} {j budget d : Nat} {acc : BodyQuant.History}

/-- A named binder is always a source write, even at a spelling
also used for a checker slot. Use the actual prefix accumulator. -/
theorem lastLocal
    (last : bs = prior ++ [.mk (.mk (.path ⟨[x],path⟩) name) dom site])
    (run : (Check.bindersAt (d+1) bs false).run start = .ok (acc,m)) :
    ∃ t, BodyBindings.visible m x.text = some (t,.none) := by
  rw [BodyQuant.bindersRun,last] at run
  obtain ⟨_,_,_,one⟩ := BodyQuant.bindersAppend run
  obtain ⟨t,_,a,_,_,write,_⟩ := BodyQuant.nameRun one
  cases write
  exact ⟨t,(BodyBindings.visiblePush a ⟨.source x.text,t,.none⟩ x.text).trans (ite_eq_left rfl)⟩

private theorem consumed {rest}
    (steps : UnionPrefix .empty Γ c bs budget j Δ target rest) :
    List.IsSuffix rest bs := by
  induction steps with
  | start => exact ⟨[],rfl⟩
  | step _ _ _ _ _ _ ih => exact (List.suffix_cons _ _).trans ih

/-- A read of the last name must hit the translated local table.
The receiver fallback would be too weak for a binder named self. -/
theorem lastTranslated
    (last : bs = prior ++ [.mk (.mk (.path ⟨[x],path⟩) name) dom site])
    (steps : UnionPrefix .empty Γ c bs budget j Δ target []) :
    ∃ v, target.locals.lookup x.text = some v := by
  cases steps with
  | start => simp at last
  | step earlier _ _ bind _ _ =>
    obtain ⟨_,eq⟩ := consumed earlier
    have ending := congrArg List.getLast? (eq.trans last)
    simp at ending
    rcases ending with ⟨rfl,rfl,rfl⟩
    cases bind
    simp [Cx.bind,Cx.bindVar]

/-- Relate the actual checked type to the translated variable at
the projection. The binder and read may have different spans. -/
theorem projectionLookup {y : _root_.Surface.Ident} {atRead : Span}
    (same : y.text = x.text)
    (last : bs = prior ++ [.mk (.mk (.path ⟨[x],path⟩) name) dom site])
    (run : (Check.bindersAt (d+1) bs false).run start = .ok (acc,m))
    (scope : LocalBinders rs d start bs budget Δ c m acc [] j .empty Δ target)
    (steps : UnionPrefix .empty Γ c bs budget j Δ target []) :
    BodyRecords.LocalPath m ⟨[y],atRead⟩ ∧
    ∃ t v σ, BodyBindings.visible m y.text = some (t,.none) ∧
      target.locals.lookup y.text = some v ∧ lay target.st layDepth t = some σ ∧
      Δ v = some σ := by
  obtain ⟨t,hit⟩ := lastLocal last run
  obtain ⟨v,found⟩ := lastTranslated last steps
  rw [← same] at hit found
  obtain ⟨w,σ,read,layout,typed⟩ := scope.frame.scope.visible _ _ _ hit
  rw [found] at read
  rcases read with h | ⟨h,_⟩ <;> cases h
  exact ⟨⟨y,_,_,rfl,hit⟩,t,v,σ,hit,found,layout,typed⟩

/-- Start from the selected predicate's first let. The binder list
may be a singleton or have an arbitrary named literal prefix. -/
theorem checkedLocalProjection {graph : Graph} {model : String} {r : BodyLimits.Root}
    {pat : _root_.Surface.Pattern} {ss : List SStmt} {tail : SExpr}
    {y : _root_.Surface.Ident} {atRead value sp loc pos : Span}
    (hc : Check.checkModel graph model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs) (scanned : BodyLimits.scan st = .ok ())
    (request : BodyEntry.Requested rs false r c) (binding : StateBinding rs r c Γ)
    (body : r.fn.body = .mk (.let_ pat none (.mk (.setOf
      (.mk (.path ⟨[y],atRead⟩) value) bs none) sp) loc :: ss) tail pos)
    (each : ∀ ⦃p dom site⦄, _root_.Surface.Binder.mk p dom site ∈ bs →
      ∃ x path name values atSet, p = .mk (.path ⟨[x],path⟩) name ∧
        dom = .in_ (.mk (.set values) atSet) ∧
        BodyQuant.LiteralTree (fun _ => True) (.mk (.set values) atSet))
    (same : y.text = x.text)
    (last : bs = prior ++ [.mk (.mk (.path ⟨[x],path⟩) name) dom site]) :
    ∃ b start, BodyEntry.Entry rs false r b c (.graph graph model) ∧
      Check.enter.run b = .ok ((),start) ∧
      BodyQuant.UnionChildren rs (checkDepth-5) start bs 995 .empty Γ c ∧
      ∃ acc m j Δ target, (Check.bindersAt (checkDepth-5+1) bs false).run start = .ok (acc,m) ∧
        LocalBinders rs (checkDepth-5) start bs 995 Δ c m acc [] j .empty Δ target ∧
        UnionPrefix .empty Γ c bs 995 j Δ target [] ∧
        BodyRecords.LocalPath m ⟨[y],atRead⟩ ∧
        ∃ t v σ, BodyBindings.visible m y.text = some (t,.none) ∧
          target.locals.lookup y.text = some v ∧ lay target.st layDepth t = some σ ∧
          Δ v = some σ := by
  obtain ⟨b,start,entry,enter,_,children,acc,m,j,Δ,target,run,scope,steps⟩ :=
    BodyQuant.checkedProjectionInputs hc selected scanned request binding body each
  exact ⟨b,start,entry,enter,children,acc,m,j,Δ,target,run,scope,steps,
    projectionLookup same last run scope steps⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Quantified
