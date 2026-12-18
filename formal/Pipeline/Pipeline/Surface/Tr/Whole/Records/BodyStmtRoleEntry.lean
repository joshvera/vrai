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

/-- The occurrence comes from a cut of this committed block. Formula
bodies can have charged pattern sites without a callable block visit. -/
structure MatchJob (c : Cx) (sp : Span) {g : Graph} {model : String}
    (h : History g model c.st) where
  index : Nat
  visit : Visit
  block : BodyHistory.Block
  reached : At h index block
  position : h.visits[index]? = some visit
  checked : blockAt visit = some block
  unit : c.unit = home visit.job
  key : c.key = block.key
  root : block.sig.action = true ∨ block.sig.result = .bool
  occurrence : ∃ b xs tail s z u, block.item.body = .mk xs tail s ∧
    Check.enter.run block.start = .ok ((),b) ∧
    MatchCut sp block.sig.action (checkDepth-1) b xs tail z u

theorem MatchJob.cost (job : MatchJob c sp history) :
    ByRole.Cost sp (bodySites job.block.item) 1 .pattern := by
  obtain ⟨_,_,_,_,_,_,body,_,cut⟩ := job.occurrence
  rw [bodySites,body,show checkDepth = (checkDepth-1)+1 from rfl,blockSites]
  exact cut.cost (checkDepth-1)

theorem MatchJob.charge (job : MatchJob c sp history) (ph : Phases history)
    (selected : BodyLimits.roots c.st = .ok rs) : BodyCharge c.st c.unit sp := by
  have row := lines ph (Pass.unique (BodyLimits.roots_distinctDeclarations selected))
    (List.mem_of_getElem? job.position)
  rw [job.unit]
  refine ⟨row.unit,_,row.source,?_⟩
  rw [← (row.block _ job.checked).2.1]
  exact job.cost

/-- Request the two outer intervals only after recovering the selected
job and the initializer cut in that very history. -/
def PhaseInputs (c : Cx) : Prop :=
  ∀ {sp g m} {h : History g m c.st} {rs : BodyLimits.RequestRoots c.st} (ph : Phases h),
    BodyLimits.roots c.st = .ok rs → MatchJob c sp h →
    Tables (site c sp) ph.declared ∧
    Interval c sp h.source ph.declared ∧ Interval c sp ph.defined ph.lowered

theorem MatchCut.intervals {i} {j : Visit} {q : BodyHistory.Block}
    (ph : Phases history) (selected : BodyLimits.roots c.st = .ok rs)
    (atQ : At history i q) (index : history.visits[i]? = some j) (hit : blockAt j = some q)
    (unit : c.unit = home j.job) (key : c.key = q.key)
    (root : q.sig.action = true ∨ q.sig.result = .bool)
    (body : q.item.body = .mk xs tail s) (enter : Check.enter.run q.start = .ok ((),b))
    (cut : MatchCut sp q.sig.action (checkDepth-1) b xs tail z u)
    (outside : PhaseInputs c) (resume : Backed c u) :
    Tables (site c sp) c.st ∧
      Interval c sp (BodyEntry.recordingStart c.st) z ∧ Interval c sp u c.st := by
  have mem := List.mem_of_getElem? index
  let job : MatchJob c sp history :=
    ⟨i,j,q,atQ,index,hit,unit,key,root,_,_,_,_,_,_,body,enter,cut⟩
  obtain ⟨decl,setup,lower⟩ := outside ph selected job
  have support := finalTables ph decl
  obtain ⟨before,finish,run,after⟩ :=
    aroundNeighbors ph selected atQ index hit unit key job.cost setup lower support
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
  exact ⟨support,.seq before (first ⟨expressionActive c _,start⟩).2,
    .seq (last ⟨expressionActive c _,resume⟩).2 after⟩

theorem MatchCut.along {base : Cx} {Γ : TypedTLA.TyEnv}
    (ph : Phases history) (selected : BodyLimits.roots c.st = .ok rs)
    (path : StmtPath rs tail act d b xs n Γ base)
    (unit : c.unit = base.unit) (key : c.key = base.key)
    (cut : MatchCut sp act d b xs tail z u)
    (outside : PhaseInputs c) (resume : Backed c u) :
    Tables (site c sp) c.st ∧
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
      (key.trans own) root body enter outside resume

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
  exact (MatchCut.binding mem cost start run).along ph selected here.path rfl rfl
    outside (backedAfterRhs selected here start run)

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed

