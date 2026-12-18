import Pipeline.Surface.Tr.Whole.Records.BodyStmtSetProjection
import Pipeline.Surface.Tr.Whole.Records.BodyStmtQuantified
import Pipeline.Surface.Tr.Whole.Records.BodyRecordLocalScan

/-! F0019, #440. The final set projection spends one expected-type
step before reading the resolution at its inner path span. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Quantified
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyQuant (LocalBinders UnionPrefix UnionScan)
open BodyLimits (RequestRoots Scanned)
open BodyLimits.Failure (charge expectedSucc immediate)
open Front (lay layDepth)

variable {st b start m u z : St} {rs : RequestRoots st} {Γ Δ : TyEnv} {c target : Cx}
  {bs : List SBinder} {y : _root_.Surface.Ident} {atRead value sp : Span}
  {j budget d depth : Nat} {acc : BodyQuant.History} {a : V}

/-- Use the length of the prefix actually consumed by the binder
loop. A path cannot take the immediate bit-vector literal shortcut. -/
theorem projectionScan {p : _root_.Surface.Path}
    (scope : LocalBinders rs d start bs budget Δ c m acc [] j .empty Δ target)
    (scan : UnionScan (scanCx c) (budget+1) depth bs (.mk (.path p) value)) :
    budget + 1 - bs.length = j + 1 ∧
      Scanned depth (scanCx c) j (.value (.mk (.path p) value)) := by
  obtain ⟨pre,eq,_,fuel⟩ := scope.prefixRun
  rw [List.append_nil] at eq
  have paid : budget + 1 - bs.length = j + 1 := by rw [eq]; omega
  refine ⟨paid,?_⟩
  have child := scan.project
  rw [paid] at child
  obtain ⟨q,_,visit,expected,_⟩ := BodyRecords.contextOf (scanCx c)
  have check := (expected _ _ _).mpr child
  have regular : immediate q (.mk (.path p) value) = false := by
    unfold immediate
    split <;> first | contradiction | rfl
  rw [expectedSucc,regular] at check
  exact (visit _ _ _).mp check

/-- Recover the committed read through the projection's recording
wrappers and the comprehension's scope exit. No assumption on the
destination slot is needed to identify the resolution. -/
theorem projectionResolution {t : Check.Ty}
    (scope : LocalBinders rs d start bs budget Δ c m acc [] j .empty Δ target)
    (steps : UnionPrefix .empty Γ c bs budget j Δ target [])
    (scan : UnionScan (scanCx c) (budget+1) (depth+1) bs (.mk (.path ⟨[y],atRead⟩) value))
    (hit : BodyBindings.visible m y.text = some (t,.none))
    (run : (Check.exprAt (d+1) (.mk (.path ⟨[y],atRead⟩) value) none).run m = .ok (a,u))
    (leave : Check.leave.run u = .ok ((),z)) (post : RhsSuffix c z) :
    a.ty = t ∧ 1 < j - charge target value ∧
      target.resAtRec target.unit atRead = some (.local_ y.text) := by
  obtain ⟨_,seen⟩ := projectionScan scope scan
  obtain ⟨room,clean⟩ := Paths.scan .plain seen
  have state := congrArg Cx.st steps.caller
  change target.st = c.st at state
  have unit := congrArg Cx.unit steps.caller
  change target.unit = c.unit at unit
  have key := scope.owner
  have same : charge target value = charge (scanCx c) value := by
    rw [charge,Cx.wantAtRec,state,unit,key]
    rfl
  rw [same]
  have post' := afterBinders (target := target) (beforeLeave post leave) state key
  obtain ⟨i,_,_,eq,trace⟩ := BodyExpr.traceExpr run
  have body := trace.body
  rw [eq] at run
  have later := post'.body run body
  cases i with
  | zero => rw [Check.exprBodyAt] at body; contradiction
  | succ i =>
    rw [Check.exprBodyAt.eq_def] at body
    dsimp only [Expr.k] at body
    obtain ⟨ty,note⟩ := BodyRecords.localPathRun rfl hit body
    refine ⟨by rw [trace.resultEq]; exact ty,room,?_⟩
    have eff := (BodyHistory.Pass.Safe.noteRes _ _).run (b := true) note
    have owner := congrArg Prod.fst (BodyLayout.PathVisit.resOwner note)
    exact Paths.read later note (eff.record.trans scope.frame.recording)
      (eff.cur.trans scope.frame.unit) (owner.trans scope.frame.owner) (by
        rw [BodyLimits.Failure.resolutionClash,state,unit,key]
        exact clean)

/-- Follow the selected first let down to its unfiltered projection.
Both the scan and the suffix start from the same committed entry
that supplied the binder prefix. -/
theorem projectionRoot {graph : Graph} {model : String} {r : BodyLimits.Root}
    {pat : _root_.Surface.Pattern} {ss : List SStmt} {tail e : SExpr} {loc pos : Span}
    (hc : Check.checkModel graph model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs) (scanned : BodyLimits.scan st = .ok ())
    (entry : BodyEntry.Entry rs false r b c (.graph graph model))
    (binding : StateBinding rs r c Γ)
    (body : r.fn.body = .mk (.let_ pat none (.mk (.setOf e bs none) sp) loc :: ss) tail pos) :
    ∃ raw mid v out τ, BodyExpr.ExprReached rs (checkDepth-5+2) b
      (.mk (.setOf e bs none) sp) none raw mid v out 997 .empty Γ c τ ∧
      c.tyAt sp = .ok τ ∧ UnionScan (scanCx c) (995+1) 999 bs e ∧ RhsSuffix c mid := by
  obtain ⟨_,graphEntry,frame,reach⟩ :=
    BodyExpr.checkedReached hc selected scanned entry.requested binding
  obtain ⟨_,_,one,_,_,_,_,first,_⟩ := entry.block
  obtain ⟨_,_,two,_,_,_,_,second,_⟩ := graphEntry.block
  cases BodyEntry.entryUnique one two
  cases Except.ok.inj (first.symm.trans second)
  have root : BodyExpr.RootSite rs r b false (checkDepth-1) b
      (.mk (.setOf e bs none) sp) none 997 := .firstLet body
  obtain ⟨i,raw,mid,v,out,eq,trace,finish⟩ := reach root
  have depth : i = checkDepth-5+2 := Nat.succ.inj (Nat.succ.inj eq.symm)
  subst i
  obtain ⟨_,_,_,run⟩ := trace.continuation
  obtain ⟨history⟩ := BodyHistory.checkedHistory hc
  have path := StmtPath.root (Γ := Γ) (stateEntry history (replayInput history) entry) body
  have active := (BodyQuant.visitScope Γ (.root hc entry root)).1
  have stmt : StmtReached rs false (checkDepth-1) b
      (.let_ pat none (.mk (.setOf e bs none) sp) loc :: ss) tail 998 Γ c :=
    ⟨⟨_,_,hc⟩,scanned,path,frame.finalState,
      ⟨frame.unit,frame.owner,active,frame.recording,frame.scope⟩,
      Nat.lt_of_le_of_lt (BodyLimits.length_le_cost false _) (path.room selected scanned)⟩
  have hint : BeforeRhs (p := pat) false (checkDepth-1) b none
      (.mk (.setOf e bs none) sp) none b := rfl
  obtain ⟨_,ann,seen,_⟩ := BodyLimits.BlockScan.ordinary (step := false) (j := 997)
    (path.scanned selected scanned) (by simp) (by simp)
  cases ann
  have scan : Scanned 1000 (scanCx c) 997 (.value (.mk (.setOf e bs none) sp)) := seen
  have site := scannedSite scan
  have slot := stmt.rhsSlot selected hint run
  obtain ⟨τ,layout⟩ := checkedLayout run frame.recording slot site
  rw [frame.finalState] at layout
  have check := hc
  rw [← frame.finalState] at check
  have clean := BodyQuant.LiteralScan.restoreSite (c := ⟨c,Thunk.mk fun _ => none⟩)
    (sp := sp) check site
  have here := finish τ clean layout
  have plain := BodyQuant.firstLetSetPlain here rfl
  obtain ⟨_,_,again,post⟩ := stmt.rhsCaches selected hint
  cases Except.ok.inj (run.symm.trans again)
  exact ⟨raw,mid,v,out,τ,here,BodyQuant.reachedLayout here slot,
    (BodyQuant.setScan (c := scanCx c) (sp := sp) plain scan).2.1,post.body run trace.body⟩

/-- Specialize the selected root to the supplied checker loop. -/
theorem projectionVisit {graph : Graph} {model : String} {r : BodyLimits.Root}
    {pat : _root_.Surface.Pattern} {ss : List SStmt} {tail e : SExpr} {loc pos : Span}
    (hc : Check.checkModel graph model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs) (scanned : BodyLimits.scan st = .ok ())
    (entry : BodyEntry.Entry rs false r b c (.graph graph model))
    (binding : StateBinding rs r c Γ)
    (body : r.fn.body = .mk (.let_ pat none (.mk (.setOf e bs none) sp) loc :: ss) tail pos)
    (enter : Check.enter.run b = .ok ((),start))
    (binders : (Check.bindersAt (checkDepth-5+1) bs false).run start = .ok (acc,m)) :
    UnionScan (scanCx c) (995+1) 999 bs e ∧
    ∃ a u z, (Check.exprAt (checkDepth-5+1) e none).run m = .ok (a,u) ∧
      Check.leave.run u = .ok ((),z) ∧ RhsSuffix c z := by
  obtain ⟨_,mid,_,_,_,here,_,scan,post⟩ := projectionRoot hc selected scanned entry binding body
  refine ⟨scan,?_⟩
  obtain ⟨_,_,_,_,a,u,ent,loop,filter,project,_,leave⟩ := BodyQuant.setRun here.body
  rw [enter] at ent
  cases ent
  rw [binders] at loop
  cases loop
  cases filter
  exact ⟨a,u,mid,project,leave,post⟩

/-- For an unmarked projection the last union step can use the
checked local directly at its expected layout. -/
theorem projectionTerm {v : Var} {σ : Ty}
    (room : 1 < j - charge target value)
    (res : target.resAtRec target.unit atRead = some (.local_ y.text))
    (found : target.locals.lookup y.text = some v) (typed : Δ v = some σ)
    (plain : target.wantAtRec target.unit value = none) :
    BodyQuant.Projection (j+1) .empty Δ target σ (.mk (.path ⟨[y],atRead⟩) value) none := by
  constructor
  · intro _ h; cases h
  suffices ready : BodyExpr.Ready j .empty Δ target (.mk (.path ⟨[y],atRead⟩) value) σ from ready.2
  apply BodyExpr.readyOfValue (by rintro ⟨_,h⟩; cases h)
  obtain ⟨k,rfl⟩ : ∃ k, j = k+2 := ⟨j-2,by omega⟩
  have read : target.res atRead = .ok (.local_ y.text) := by rw [Cx.res,res]; rfl
  rw [tr,plain]
  change ∃ a, trPath (k+1) .empty Δ target atRead value = .ok ⟨σ,a⟩
  rw [trPath,read]
  simp only [Bind.bind,Except.bind,found]
  exact BodyLayout.Reads.variable typed

/-- Both lookups and the fuel come from selection. The translated
variable and the recorded name belong to the same binder prefix. -/
theorem checkedProjectionRead {prior : List SBinder} {x : _root_.Surface.Ident}
    {path name site : Span} {dom : _root_.Surface.Domain}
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
    (same : y.text = x.text)
    (last : bs = prior ++ [.mk (.mk (.path ⟨[x],path⟩) name) dom site]) :
    ∃ b start, BodyEntry.Entry rs false r b c (.graph graph model) ∧
      Check.enter.run b = .ok ((),start) ∧
      BodyQuant.UnionChildren rs (checkDepth-5) start bs 995 .empty Γ c ∧
      ∃ acc m j Δ target, (Check.bindersAt (checkDepth-5+1) bs false).run start = .ok (acc,m) ∧
        LocalBinders rs (checkDepth-5) start bs 995 Δ c m acc [] j .empty Δ target ∧
        UnionPrefix .empty Γ c bs 995 j Δ target [] ∧
        996 - bs.length = j + 1 ∧ 1 < j - charge target value ∧
        target.resAtRec target.unit atRead = some (.local_ y.text) ∧
        ∃ t v σ, BodyBindings.visible m y.text = some (t,.none) ∧
          target.locals.lookup y.text = some v ∧ lay target.st layDepth t = some σ ∧
          Δ v = some σ ∧
          (target.wantAtRec target.unit value = none →
            BodyQuant.Projection (j+1) .empty Δ target σ
              (.mk (.path ⟨[y],atRead⟩) value) none) := by
  obtain ⟨b,start,entry,enter,children,acc,m,j,Δ,target,run,scope,steps,_,t,v,σ,hit,found,layout,typed⟩ :=
    checkedLocalProjection hc selected scanned request binding body each same last
  obtain ⟨scan,_,_,_,visit,leave,post⟩ :=
    projectionVisit hc selected scanned entry binding body enter run
  obtain ⟨_,room,res⟩ :=
    projectionResolution (depth := 998) scope steps scan hit visit leave post
  exact ⟨b,start,entry,enter,children,acc,m,j,Δ,target,run,scope,steps,
    (projectionScan scope scan).1,room,res,t,v,σ,hit,found,layout,typed,
    projectionTerm room res found typed⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Quantified
