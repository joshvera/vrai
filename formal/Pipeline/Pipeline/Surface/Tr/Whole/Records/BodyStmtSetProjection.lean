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

/-- A path binder contributes a local even when a later binder
shadows it. Membership only asserts that a lookup must succeed. -/
def projectionName : SBinder → Option String
  | .mk (.mk (.path ⟨[x],_⟩) _) _ _ => some x.text
  | _ => none

def NamedBinders (bs : List SBinder) : Prop :=
  ∀ ⦃p dom site⦄, _root_.Surface.Binder.mk p dom site ∈ bs →
    ∃ x path name, p = .mk (.path ⟨[x],path⟩) name

variable {key : String}

private theorem domainBody {t} {a : St}
    (run : (BodyQuant.checkDomain d dom).run start = .ok (t,a)) : a.body = start.body := by
  cases dom with
  | type te => exact (((BodyExpr.Lexical.step d).domainWantAt (.type te) none).run run).1
  | in_ e =>
    obtain ⟨_,_,_,expr,_⟩ := BodyQuant.domainValue run
    exact (BodyExpr.exprPreserves expr).1

/-- Rechecking a domain preserves lexical scope. A same-name write
can replace the type, so carry existence through the remaining loop. -/
theorem namedLocal {init : BodyQuant.History} (named : NamedBinders bs)
    (source : (∃ t, BodyBindings.visible start key = some (t,.none)) ∨
      some key ∈ bs.map projectionName)
    (run : (BodyQuant.bindersFrom d false init bs).run start = .ok (acc,m)) :
    ∃ t, BodyBindings.visible m key = some (t,.none) := by
  induction bs generalizing start init with
  | nil =>
    cases run
    simpa using source
  | cons hd rest ih =>
    rcases hd with ⟨p,dom,site⟩
    obtain ⟨x,path,name,rfl⟩ := named List.mem_cons_self
    obtain ⟨_,_,head,tail⟩ := BodyQuant.bindersCons run
    obtain ⟨t,_,a,domain,note,write,_⟩ := BodyQuant.nameRun head
    cases write
    refine ih (fun _ _ _ mem => named (List.mem_cons_of_mem _ mem)) ?_ tail
    by_cases eq : key = x.text
    · left
      exact ⟨t,(BodyBindings.visiblePush a ⟨.source x.text,t,.none⟩ key).trans (ite_eq_left eq)⟩
    simp only [List.map_cons,List.mem_cons,projectionName,Option.some.injEq,eq,false_or] at source
    rcases source with ⟨u,old⟩ | later
    · left
      refine ⟨u,(BodyBindings.visiblePush a ⟨.source x.text,t,.none⟩ key).trans
        ((ite_eq_right eq).trans ?_)⟩
      unfold BodyBindings.visible
      rw [((BodyExpr.Lexical.Safe.notePat _ _).run note).1,domainBody domain]
      exact old
    · exact .inr later

/-- Once the remaining suffix has no writes to this name, its
most recent translated binding must already be in the local table. -/
theorem namedTranslated {rest} (named : NamedBinders bs)
    (source : some key ∈ bs.map projectionName)
    (steps : UnionPrefix .empty Γ c bs budget j Δ target rest)
    (past : some key ∉ rest.map projectionName) :
    ∃ v, target.locals.lookup key = some v := by
  induction steps with
  | start => exact False.elim (past source)
  | @step n env cx p dom pos tail t σ typed x ls next u earlier _ _ bind _ _ ih =>
    obtain ⟨pre,eq⟩ := consumed earlier
    have mem : _root_.Surface.Binder.mk p dom pos ∈ bs := by
      rw [← eq]
      exact List.mem_append_right _ List.mem_cons_self
    obtain ⟨y,path,name,rfl⟩ := named mem
    cases bind
    by_cases eq : key = y.text
    · simp [eq,Cx.bind,Cx.bindVar]
    · obtain ⟨v,hit⟩ := ih (by simp [projectionName,eq,past])
      exact ⟨v,by simp [Cx.bind,Cx.bindVar,List.lookup_cons,beq_eq_false_iff_ne.mpr eq,hit]⟩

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

/-- A table hit rules out receiver fallback in the scoped read. -/
theorem projectionLayout {t : Check.Ty} {v : Var}
    (scope : LocalBinders rs d start bs budget Δ c m acc [] j .empty Δ target)
    (hit : BodyBindings.visible m key = some (t,.none))
    (found : target.locals.lookup key = some v) :
    ∃ σ, lay target.st layDepth t = some σ ∧ Δ v = some σ := by
  obtain ⟨w,σ,read,layout,typed⟩ := scope.frame.scope.visible _ _ _ hit
  rw [found] at read
  rcases read with h | ⟨h,_⟩ <;> cases h
  exact ⟨σ,layout,typed⟩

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
  obtain ⟨σ,layout,typed⟩ := projectionLayout scope hit found
  exact ⟨⟨y,_,_,rfl,hit⟩,t,v,σ,hit,found,layout,typed⟩

/-- Literal set domains supply both the shared domain classification
and the recording argument for a local projection. -/
def LiteralBinders (bs : List SBinder) : Prop :=
  ∀ ⦃p dom site⦄, _root_.Surface.Binder.mk p dom site ∈ bs →
    ∃ x path name values atSet, p = .mk (.path ⟨[x],path⟩) name ∧
      dom = .in_ (.mk (.set values) atSet) ∧
      BodyQuant.LiteralTree (fun _ => True) (.mk (.set values) atSet)

theorem LiteralBinders.inputs (each : LiteralBinders bs) (c : Cx)
    ⦃p dom site⦄ (mem : _root_.Surface.Binder.mk p dom site ∈ bs) :
    ∃ x path name, p = .mk (.path ⟨[x],path⟩) name ∧ BodyQuant.ProjectionDomain c p dom := by
  obtain ⟨x,path,name,values,atSet,eq,rfl,tree⟩ := each mem
  exact ⟨x,path,name,eq,values,atSet,rfl,tree⟩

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
    (each : LiteralBinders bs)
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
    BodyQuant.checkedProjectionInputs hc selected scanned request binding body (each.inputs c)
  exact ⟨b,start,entry,enter,children,acc,m,j,Δ,target,run,scope,steps,
    projectionLookup same last run scope steps⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Quantified
