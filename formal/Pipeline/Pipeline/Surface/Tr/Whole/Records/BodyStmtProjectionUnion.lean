import Pipeline.Surface.Tr.Whole.Records.BodyStmtProjectionWant
import Pipeline.Surface.Tr.Whole.Records.BodyStmtFamily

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

/-- The committed first let determines both conversion reads and
the translation of the whole set, for any projected binder. -/
theorem checkedProjectionUnion
    {graph : Graph} {model : String} {r : BodyLimits.Root}
    {pat : _root_.Surface.Pattern} {ss : List SStmt} {tail : SExpr}
    {y : _root_.Surface.Ident} {atRead value sp loc pos : Span}
    (hc : Check.checkModel graph model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs) (scanned : BodyLimits.scan st = .ok ())
    (request : BodyEntry.Requested rs false r c) (binding : StateBinding rs r c Γ)
    (body : r.fn.body = .mk (.let_ pat none (.mk (.setOf
      (.mk (.path ⟨[y],atRead⟩) value) bs none) sp) loc :: ss) tail pos)
    (each : LiteralBinders bs)
    (source : some y.text ∈ bs.map projectionName) :
    ∃ b raw mid v out τ, BodyEntry.Entry rs false r b c (.graph graph model) ∧
      BodyExpr.ExprReached rs (checkDepth-5+2) b
        (.mk (.setOf (.mk (.path ⟨[y],atRead⟩) value) bs none) sp)
        none raw mid v out 997 .empty Γ c τ ∧
      c.tyAt sp = .ok τ ∧ BodyExpr.Ready 997 .empty Γ c
        (.mk (.setOf (.mk (.path ⟨[y],atRead⟩) value) bs none) sp) τ := by
  obtain ⟨b,start,entry,enter,_,children,_⟩ :=
    BodyQuant.checkedProjectionInputs hc selected scanned request binding body (each.inputs c)
  obtain ⟨raw,mid,v,out,τ,here,read,scan,post⟩ :=
    projectionRoot hc selected scanned entry binding body
  have named : NamedBinders bs := by
    intro p dom site mem
    obtain ⟨x,path,name,_,_,eq,_⟩ := each mem
    exact ⟨x,path,name,eq⟩
  exact ⟨b,raw,mid,v,out,τ,entry,here,read,localProjectionReady (depth := 998) (budget := 995)
    (d := checkDepth-5) here read scan post enter children
    (BodyQuant.firstLetSetPlain here rfl) (projectionPlain here each) named source⟩

/-- A read of the committed initializer type pins the translated
layout to the checker run that actually supplies the suffix. -/
theorem readyNameSuffix {x : _root_.Surface.Ident} {path pat loc : Span}
    {ss : List SStmt} {tail e : SExpr} {v : V} {τ : Ty}
    (selected : BodyLimits.roots st = .ok rs)
    (here : ValueReached rs d (some .bool) b
      (.let_ (.mk (.path ⟨[x],path⟩) pat) none e loc :: ss) tail v z (j+1) Γ c .bool)
    (read : c.tyAt e.sp = .ok τ) (ready : BodyExpr.Ready j .empty Γ c e τ) :
    ∃ m t, (binding d (.let_ (.mk (.path ⟨[x],path⟩) pat) none e loc)).run b = .ok ((),m) ∧
      trLetValue (j+1) .empty Γ c none e = .ok ⟨τ,t⟩ ∧
      ValueReached rs d (some .bool) m ss tail v z j (Γ.extend (c.name x.text) τ)
        (c.bind x.text) .bool := by
  obtain ⟨m,head,next⟩ := valuesCons here.run
  obtain ⟨a,u,expr,write⟩ := unannotatedRun head
  have start : BeforeRhs (p := .mk (.path ⟨[x],path⟩) pat) false d b none e none b := rfl
  have slot := here.site.rhsSlot selected start expr
  obtain ⟨t,hit,_,eq⟩ := TypeWrite.agreement expr here.site.frame.recording slot
  rw [eq rfl] at hit
  have layout : lay c.st layDepth a.ty = some τ := by
    simp only [Cx.tyAt,Cx.checkTy,hit,Bind.bind,Except.bind,pure,Except.pure,Cx.lay] at read
    split at read
    · cases read
      assumption
    · contradiction
  obtain ⟨body,unit,owner,flag,_⟩ := BodyExpr.exprPreserves expr
  have frame := here.site.frame
  have after : Frame u Γ c := by
    refine ⟨unit.trans frame.unit,owner.trans frame.owner,frame.active,
      flag.trans frame.recording,?_⟩
    constructor
    · rw [body]; exact frame.scope.receiver
    · rw [body]; exact frame.scope.visible
  have bound := after.afterName here.site.path.separate write layout
  obtain ⟨t,term⟩ := letTerm (ann := none) (w := none) (e := e) (Φ := .empty)
    (Γ := Γ) (k := j+1) ⟨layout,j,rfl,ready.1⟩ rfl
  exact ⟨m,t,head,term,valueSuffix here head next
    (.name (by intro bad; contradiction) (by intro bad; contradiction) bound.scope)
    ⟨here.site.finalState,bound⟩ (Nat.lt_of_succ_lt_succ here.site.budget)⟩

/-- Transfer the translated set to the actual named let. The union
scope closes before the statement binds its own result, even when
both bindings use the same spelling. -/
theorem checkedProjectionSuffix
    {graph : Graph} {model : String} {r : BodyLimits.Root}
    {x : _root_.Surface.Ident} {path name loc pos : Span} {ss : List SStmt} {tail : SExpr}
    (hc : Check.checkModel graph model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs) (scanned : BodyLimits.scan st = .ok ())
    (request : BodyEntry.Requested rs false r c) (state : StateBinding rs r c Γ)
    (body : r.fn.body = .mk (.let_ (.mk (.path ⟨[x],path⟩) name) none
      (.mk (.setOf (.mk (.path ⟨[y],atRead⟩) value) bs none) sp) loc :: ss) tail pos)
    (each : LiteralBinders bs) (source : some y.text ∈ bs.map projectionName) :
    ∃ b m v z τ t, ValueReached rs (checkDepth-1) (some .bool) b
        (.let_ (.mk (.path ⟨[x],path⟩) name) none
          (.mk (.setOf (.mk (.path ⟨[y],atRead⟩) value) bs none) sp) loc :: ss)
        tail v z 998 Γ c .bool ∧
      (binding (checkDepth-1) (.let_ (.mk (.path ⟨[x],path⟩) name) none
        (.mk (.setOf (.mk (.path ⟨[y],atRead⟩) value) bs none) sp) loc)).run b = .ok ((),m) ∧
      trLetValue 998 .empty Γ c none
        (.mk (.setOf (.mk (.path ⟨[y],atRead⟩) value) bs none) sp) = .ok ⟨τ,t⟩ ∧
      ValueReached rs (checkDepth-1) (some .bool) m ss tail v z 997
        (Γ.extend (c.name x.text) τ) (c.bind x.text) .bool := by
  obtain ⟨_,_,_,_,_,τ,_,_,read,ready⟩ :=
    checkedProjectionUnion hc selected scanned request state body each source
  obtain ⟨b,v,z,here⟩ := BodySound.valueStart BodySound.recordingAtEntry hc selected scanned
    (BodySound.selectedTables selected) request Γ state body
  obtain ⟨m,t,head,term,rest⟩ := readyNameSuffix (j := 997) selected here read ready
  exact ⟨b,m,v,z,τ,t,here,head,term,rest⟩

/-- Only the reached suffix needs a recursive block translation.
The translated let stores the set in the environment used by that suffix. -/
theorem checkedProjectionBlock
    {graph : Graph} {model : String} {r : BodyLimits.Root}
    {x : _root_.Surface.Ident} {path name loc pos : Span} {ss : List SStmt} {tail : SExpr}
    (hc : Check.checkModel graph model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs) (scanned : BodyLimits.scan st = .ok ())
    (request : BodyEntry.Requested rs false r c) (state : StateBinding rs r c Γ)
    (body : r.fn.body = .mk (.let_ (.mk (.path ⟨[x],path⟩) name) none
      (.mk (.setOf (.mk (.path ⟨[y],atRead⟩) value) bs none) sp) loc :: ss) tail pos)
    (each : LiteralBinders bs) (source : some y.text ∈ bs.map projectionName)
    (suffix : ∀ {m v z τ}, ValueReached rs (checkDepth-1) (some .bool) m ss tail v z 997
        (Γ.extend (c.name x.text) τ) (c.bind x.text) .bool →
      ∃ t, trBlock 998 .empty (Γ.extend (c.name x.text) τ) (c.bind x.text) ss tail =
        .ok ⟨.bool,t⟩) :
    ∃ t, trBlock 999 .empty Γ c (.let_ (.mk (.path ⟨[x],path⟩) name) none
      (.mk (.setOf (.mk (.path ⟨[y],atRead⟩) value) bs none) sp) loc :: ss) tail =
        .ok ⟨.bool,t⟩ := by
  obtain ⟨_,_,_,_,_,_,_,_,term,rest⟩ :=
    checkedProjectionSuffix hc selected scanned request state body each source
  obtain ⟨t,ok⟩ := suffix rest
  exact ⟨_,valueName (x := x) path name loc term ok⟩

/-- With no intervening statements the only expression case needed
is the predicate tail under the extended context. -/
theorem checkedProjectionReturn
    {graph : Graph} {model : String} {r : BodyLimits.Root}
    {x : _root_.Surface.Ident} {path name loc pos : Span} {tail : SExpr}
    (hc : Check.checkModel graph model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs) (scanned : BodyLimits.scan st = .ok ())
    (request : BodyEntry.Requested rs false r c) (state : StateBinding rs r c Γ)
    (body : r.fn.body = .mk (.let_ (.mk (.path ⟨[x],path⟩) name) none
      (.mk (.setOf (.mk (.path ⟨[y],atRead⟩) value) bs none) sp) loc :: []) tail pos)
    (each : LiteralBinders bs) (source : some y.text ∈ bs.map projectionName)
    (cases : BodyExpr.Cases rs (c.bind x.text)) :
    ∃ t, trBlock 999 .empty Γ c (.let_ (.mk (.path ⟨[x],path⟩) name) none
      (.mk (.setOf (.mk (.path ⟨[y],atRead⟩) value) bs none) sp) loc :: []) tail =
        .ok ⟨.bool,t⟩ := by
  apply checkedProjectionBlock hc selected scanned request state body each source
  intro m v z τ rest
  have frame := BodySound.checkedModes.expressionFrame selected rest.site
  have checked : (Check.exprAt (checkDepth-1) tail (some .bool)).run m = .ok (v,z) := by
    simpa only [values,List.forIn_nil,pure_bind] using rest.run
  obtain ⟨t,term⟩ := (cases.atVisit selected rest.site.scan (.predicate rest.site)
    frame checked rest.result).1
  exact ⟨_,valueNil term⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Quantified
