import Pipeline.Surface.Tr.Whole.Records.BodyStmtProjectionWant

/-! F0019, #440. Translate a local read at every terminal
prefix that the union translator can actually reach. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Quantified
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyQuant (LocalBinders UnionPrefix UnionScan)
open BodyLimits (RequestRoots)
open Front (lay layDepth)

variable {st b start m u z : St} {rs : RequestRoots st} {Γ Δ : TyEnv} {c target : Cx}
  {bs : List SBinder} {y : _root_.Surface.Ident} {atRead value sp : Span}
  {j budget d depth : Nat} {acc : BodyQuant.History} {a : V}

/-- Use the layout from the checked projection to identify the type
of the translated variable, even when an earlier binder has the same name. -/
theorem projectionAtPrefix {σ : Ty}
    (named : NamedBinders bs) (source : some y.text ∈ bs.map projectionName)
    (plain : c.wantAtRec c.unit value = none)
    (binders : (Check.bindersAt (d+1) bs false).run start = .ok (acc,m))
    (scope : LocalBinders rs d start bs budget Δ c m acc [] j .empty Δ target)
    (steps : UnionPrefix .empty Γ c bs budget j Δ target [])
    (scan : UnionScan (scanCx c) (budget+1) (depth+1) bs (.mk (.path ⟨[y],atRead⟩) value))
    (run : (Check.exprAt (d+1) (.mk (.path ⟨[y],atRead⟩) value) none).run m = .ok (a,u))
    (layout : lay st layDepth a.ty = some σ)
    (leave : Check.leave.run u = .ok ((),z)) (post : RhsSuffix c z) :
    BodyQuant.Projection (j+1) .empty Δ target σ (.mk (.path ⟨[y],atRead⟩) value) none := by
  rw [BodyQuant.bindersRun] at binders
  obtain ⟨t,hit⟩ := namedLocal named (.inr source) binders
  obtain ⟨v,found⟩ := namedTranslated named source steps (by simp)
  obtain ⟨τ,recorded,typed⟩ := projectionLayout scope hit found
  obtain ⟨eq,room,res⟩ := projectionResolution scope steps scan hit run leave post
  rw [eq,← scope.sameState] at layout
  cases Option.some.inj (recorded.symm.trans layout)
  apply projectionTerm room res found typed
  change (caller target).wantAtRec (caller target).unit value = none
  rw [steps.caller]
  exact plain

/-- The final projection is supplied to the shared binder induction
at its own translated environment and remaining fuel. -/
theorem localProjectionReady {raw v out τ}
    (here : BodyExpr.ExprReached rs (d+2) b
      (.mk (.setOf (.mk (.path ⟨[y],atRead⟩) value) bs none) sp)
      none raw z v out (budget+2) .empty Γ c τ)
    (read : c.tyAt sp = .ok τ)
    (scan : UnionScan (scanCx c) (budget+1) (depth+1) bs (.mk (.path ⟨[y],atRead⟩) value))
    (post : RhsSuffix c z) (enter : Check.enter.run b = .ok ((),start))
    (children : BodyQuant.UnionChildren rs d start bs budget .empty Γ c)
    (outer : c.wantAtRec c.unit sp = none) (plain : c.wantAtRec c.unit value = none)
    (named : NamedBinders bs) (source : some y.text ∈ bs.map projectionName) :
    BodyExpr.Ready (budget+2) .empty Γ c
      (.mk (.setOf (.mk (.path ⟨[y],atRead⟩) value) bs none) sp) τ := by
  obtain ⟨active,recs,sep,_⟩ := BodyQuant.visitScope Γ here.path
  have room := Nat.le_of_lt_succ scan.room
  cases bs with
  | nil => simp at source
  | cons hd rest =>
    refine BodyQuant.setComprehension here.useBody outer read active sep room (by simp [recs]) ?_ ?_
    · intro s ent
      cases Except.ok.inj (enter.symm.trans ent)
      exact children
    intro s r m u a w σ ent loop filter project layout leave j Δ target scope steps
    cases filter
    exact projectionAtPrefix named source plain loop scope steps scan project layout leave post

/-- Selected first lets with named literal domains and an unmarked
read of any binder in the list. -/
theorem checkedProjectionUnion
    {graph : Graph} {model : String} {r : BodyLimits.Root}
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
    (source : some y.text ∈ bs.map projectionName)
    (plain : c.wantAtRec c.unit value = none) :
    ∃ b raw mid v out τ, BodyEntry.Entry rs false r b c (.graph graph model) ∧
      BodyExpr.ExprReached rs (checkDepth-5+2) b
        (.mk (.setOf (.mk (.path ⟨[y],atRead⟩) value) bs none) sp)
        none raw mid v out 997 .empty Γ c τ ∧
      BodyExpr.Ready 997 .empty Γ c
        (.mk (.setOf (.mk (.path ⟨[y],atRead⟩) value) bs none) sp) τ := by
  obtain ⟨b,start,entry,enter,_,children,_⟩ :=
    BodyQuant.checkedProjectionInputs hc selected scanned request binding body each
  obtain ⟨raw,mid,v,out,τ,here,read,scan,post⟩ :=
    projectionRoot hc selected scanned entry binding body
  have named : NamedBinders bs := by
    intro p dom site mem
    obtain ⟨x,path,name,_,_,eq,_⟩ := each mem
    exact ⟨x,path,name,eq⟩
  exact ⟨b,raw,mid,v,out,τ,entry,here,localProjectionReady (depth := 998) (budget := 995)
    (d := checkDepth-5) here read scan post enter children
    (BodyQuant.firstLetSetPlain here rfl) plain named source⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Quantified
