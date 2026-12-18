import Pipeline.Surface.Tr.Whole.Records.BodyStmtRoleCut

/-! F0019, #440. Instantiate the pattern cut at the selected job.
The checker may change the observation inside the initializer, so
restart the suffix at its own committed output. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory BodyHistory.Slots BodyHistory.RecordingFrame

variable {c : Cx} {sp s loc pos : Span} {n d : Nat} {act : Bool} {b z u : St}
  {xs : List SStmt} {tail x e : SExpr} {arms : List _root_.Surface.Arm}
  {p pat : _root_.Surface.Pattern} {ann : Ann} {w : Option Check.Ty} {v : V}
  {g : Graph} {model : String} {history : History g model c.st} {rs : BodyLimits.RequestRoots c.st}

theorem MatchCut.intervals {i} {j : Visit} {q : BodyHistory.Block}
    (ph : Phases history) (selected : BodyLimits.roots c.st = .ok rs)
    (atQ : At history i q) (index : history.visits[i]? = some j) (hit : blockAt j = some q)
    (unit : c.unit = home j.job) (key : c.key = q.key)
    (root : q.sig.action = true ∨ q.sig.result = .bool)
    (body : q.item.body = .mk xs tail s) (enter : Check.enter.run q.start = .ok ((),b))
    (cut : MatchCut sp q.sig.action (checkDepth-1) b xs tail z u)
    (support : Tables (site c sp) c.st) (resume : Backed c u)
    (setup : Interval c sp history.source ph.declared)
    (lower : Interval c sp ph.defined ph.lowered) :
    Interval c sp (BodyEntry.recordingStart c.st) z ∧ Interval c sp u c.st := by
  have mem := List.mem_of_getElem? index
  have cost : ByRole.Cost sp (bodySites q.item) 1 .pattern := by
    rw [bodySites,body,show checkDepth = (checkDepth-1)+1 from rfl,blockSites]
    exact cut.cost (checkDepth-1)
  obtain ⟨before,finish,run,after⟩ :=
    aroundNeighbors ph selected atQ index hit unit key cost setup lower support
  obtain ⟨a,_,trace,leave⟩ := ordinarySuffixRun (plainAt atQ) (ordinaryRoot root) body enter run
  have row := lines ph (Pass.unique (BodyLimits.roots_distinctDeclarations selected)) mem
  have file := ByRole.fileRoom (role := .pattern) (BodyLimits.roots_spanInjective selected) row.unit sp
  obtain ⟨item,src,decl⟩ := List.mem_flatMap.mp row.source
  have room := ByRole.itemRoom (file.each (fun _ => ByRole.growsItem) item src) _ decl
  rw [← (row.block _ hit).2.1,bodySites,body,show checkDepth = (checkDepth-1)+1 from rfl,
    blockSites] at room
  have sides (st : St) := cut.sides (n := checkDepth-1) (k := expressionFocus c st)
    ⟨support,expressionOff c st⟩ (by decide) room trace
  have start := backedOfReady (c := c) ((Sites.Ready.visit mem).block hit)
  have first := (enterScope enter).trans (sides q.start).1
  have last := (sides u).2.trans (leaveScope leave)
  exact ⟨.seq before (first ⟨expressionActive c _,start⟩).2,
    .seq (last ⟨expressionActive c _,resume⟩).2 after⟩

theorem MatchCut.along {base : Cx} {Γ : TypedTLA.TyEnv}
    (ph : Phases history) (selected : BodyLimits.roots c.st = .ok rs)
    (path : StmtPath rs tail act d b xs n Γ base)
    (unit : c.unit = base.unit) (key : c.key = base.key)
    (cut : MatchCut sp act d b xs tail z u)
    (support : Tables (site c sp) c.st) (resume : Backed c u)
    (setup : Interval c sp history.source ph.declared)
    (lower : Interval c sp ph.defined ph.lowered) :
    Interval c sp (BodyEntry.recordingStart c.st) z ∧ Interval c sp u c.st := by
  induction path with
  | suffix _ head move ih =>
    have same := moveCaller move
    have sameUnit := congrArg Cx.unit same
    have sameKey := congrArg Cx.key same
    exact ih (unit.trans sameUnit) (key.trans sameKey) (cut.before head)
  | root entry body =>
    obtain ⟨_,q,atQ,item,action,root,enter,_,homeUnit,own⟩ :=
      RhsSlots.selectedEntry history selected entry
    obtain ⟨j,index,hit⟩ := Option.bind_eq_some_iff.mp atQ.position
    have loc := ((Log.visitLog (history.completed j (List.mem_of_getElem? index))).block _ hit).1
    rw [← item] at body
    rw [← action] at cut
    exact cut.intervals ph selected atQ index hit (unit.trans (homeUnit.trans loc))
      (key.trans own) root body enter support resume setup lower

/-- The retained indexes and source declarations at the actual output
let us resume without assuming the initializer preserves its own slot. -/
theorem backedAfterRhs {st : St} {roots : BodyLimits.RequestRoots st} {Γ : TypedTLA.TyEnv}
    (selected : BodyLimits.roots st = .ok roots)
    (here : StmtReached roots act (if act then d+1 else d) b
      (.let_ pat ann e pos :: xs) tail n Γ c)
    (start : BeforeRhs (p := pat) act d b ann e w z)
    (run : (Check.exprAt d e w).run z = .ok (v,u)) : Backed (scanCx c) u := by
  obtain ⟨_,_,checked⟩ := here.checked
  obtain ⟨h⟩ := checkedHistory checked
  obtain ⟨_,_,check,post⟩ := here.rhsCaches selected start
  rw [run] at check
  cases check
  have input := start.progress.located (pathLocated h selected here.path)
  exact backedOfReady ⟨post.retained.tables.symm,
    ((Pass.step d).exprAt _ _).progress (b := true) run |>.located input⟩

/-- Remaining obligations outside the callable schedule. They are
only needed for a charged pattern in a source body of this unit. -/
def PhaseInputs (c : Cx) : Prop :=
  ∀ sp, BodyCharge c.st c.unit sp → ∀ {g m} {h : History g m c.st} (ph : Phases h),
    Tables (site c sp) ph.declared ∧
    Interval c sp h.source ph.declared ∧ Interval c sp ph.defined ph.lowered

theorem matchIntervals {st : St} {roots : BodyLimits.RequestRoots st} {Γ : TypedTLA.TyEnv}
    (selected : BodyLimits.roots st = .ok roots)
    (here : StmtReached roots act (if act then d+1 else d) b
      (.let_ pat ann (.mk (.match_ x arms) s) pos :: xs) tail n Γ c)
    (start : BeforeRhs (p := pat) act d b ann (.mk (.match_ x arms) s) w z)
    (run : (Check.exprAt d (.mk (.match_ x arms) s) w).run z = .ok (v,u))
    (outside : PhaseInputs (scanCx c))
    (mem : _root_.Surface.Arm.mk p e loc ∈ arms) (cost : Charged sp p) :
    Tables (site (scanCx c) sp) (scanCx c).st ∧
      Interval (scanCx c) sp (BodyEntry.recordingStart (scanCx c).st) z ∧
      Interval (scanCx c) sp u (scanCx c).st := by
  have eq : st = (scanCx c).st := here.finalState.symm
  subst st
  obtain ⟨_,_,checked⟩ := here.checked
  obtain ⟨h⟩ := checkedHistory checked
  obtain ⟨ph⟩ := phases h
  have slot := (Want.letWindow selected here start run).slot (if act then roots.state else .bool)
  have charge := selectedCharge selected here slot (matchCharge mem cost)
  obtain ⟨decl,setup,lower⟩ := outside sp charge ph
  have support := finalTables ph decl
  exact ⟨support,(MatchCut.binding mem cost start run).along ph selected here.path rfl rfl
    support (backedAfterRhs selected here start run) setup lower⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed

