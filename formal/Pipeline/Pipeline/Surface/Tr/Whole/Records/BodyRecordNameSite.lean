import Pipeline.Surface.Tr.Whole.Records.BodyRecordModel

/-! F0019, #440. Protect both branches of a name lookup at the same
recorded body and the same source occurrence. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
open _root_.Surface
open _root_.Surface.Check (St)
open BodyHistory BodyHistory.Slots BodyLimits.Occurrence

variable {g : Graph} {model : String} {st : St} {w : History g model st}
  {rs : BodyLimits.RequestRoots st} {i : Nat} {q : BodyHistory.Block} {sp : Span}

/-- The ordinary and specialized tables differ only in the owner of
the address. The input state fixes the mode for either check. -/
def KeepsName (q : BodyHistory.Block) (sp : Span) : Prop :=
  ∀ (k : FocusAt true), (k.key = (ordinaryName q.start.cur sp).key ∨
    k.key = (specializedName q q.start.cur sp).key) →
    ∀ z, (checkBlock q.sig q.item).run q.start = .ok ((),z) →
      State k q.start → State k z

/-- Use the job at this index for the ordinary fallback too. A queued
job still needs the occurrence charge to exclude direct writers. -/
theorem recordedAbsent (selected : BodyLimits.roots st = .ok rs) (pos : At w i q)
    (cost : ByRole.Cost sp (bodySites q.item) 1 .resolution) (keep : KeepsName q sp) :
    st.monoRes.get? (q.key,q.start.cur,sp.lo,sp.hi) = none ∧
    st.resAt.get? (q.start.cur,sp.lo,sp.hi) = none := by
  refine ⟨specializedAbsent selected pos (keep _ (.inr rfl)),?_⟩
  obtain ⟨v,idx,hit⟩ := Option.bind_eq_some_iff.mp pos.position
  obtain ⟨p⟩ := phases w
  have unit := (BodyExpr.Registry.blockMode hit).1
  rw [unit]
  apply ordinaryAbsent p selected (List.mem_of_getElem? idx) hit cost
  intro _
  exact keep _ (.inl (by rw [unit]; rfl))

open BodyLayout
open BodyStmt (Suffixes)
open _root_.Surface.Check (V)

variable {d n : Nat} {b a z : St} {ss prior : List SStmt} {stmt : SStmt} {tail : SExpr}
  {ret : Check.Ty} {out : Option V} {k : FocusAt true}

private theorem nameGrowth : ByRole.Grows sp (suffixSites n ss tail) .resolution :=
  ByRole.Grows.seq (ByRole.growsList fun _ => ByRole.growsStmt) ByRole.growsVisit

private theorem afterSteps (trace : Suffixes d ret tail z true out b ss)
    (apart : ByRole.Apart k.key.span (suffixSites n ss tail) .resolution)
    (h : State k b) : State k z := by
  induction ss generalizing b with
  | nil =>
    rw [suffixNil] at apart
    cases trace with
    | action run => exact ((Slots.step d).stepAt _ _ (child.expr fun _ => apart) h run).1
  | cons stmt rest ih =>
    rw [suffixCons] at apart
    obtain ⟨first,last⟩ := apart.seq ByRole.growsStmt nameGrowth
    cases trace with
    | cons run _ more =>
      exact ih more last ((Slots.step d).stepStmtAt _ (child.stmt fun _ => first) h run).1

/-- A statement at the selected checker input spends one resolution
occurrence. Its proof can use the resulting bound inside the statement. -/
structure NameHead (d : Nat) (b : St) (stmt : SStmt) (sp : Span) : Prop where
  cost : ∀ n, ByRole.Cost sp (statements n stmt) 1 .resolution
  keep : ∀ {k : FocusAt true} {n t}, k.key.span = sp →
    State k b → ByRole.Room sp (statements n stmt) 1 .resolution →
    (Check.stepStmtAt d stmt).run b = .ok ((),t) → State k t

theorem NameHead.costSuffix (site : NameHead d a stmt sp) :
    ByRole.Cost sp (suffixSites n (prior ++ stmt :: ss) tail) 1 .resolution := by
  induction prior with
  | nil =>
    rw [List.nil_append,suffixCons]
    exact ByRole.Cost.seq (site.cost _) nameGrowth
  | cons _ _ ih =>
    rw [List.cons_append,suffixCons]
    exact ByRole.Cost.seq ByRole.growsStmt ih

/-- Match the checker prefix by determinism, spending the occurrence
only at the selected head. Later statements and the tail are disjoint. -/
theorem NameHead.suffix (site : NameHead d a stmt k.key.span)
    (pre : TailSlot.Prefix d true a b prior) (h : State k b)
    (room : ByRole.Room k.key.span (suffixSites n (prior ++ stmt :: ss) tail) 1 .resolution)
    (trace : Suffixes d ret tail z true out b (prior ++ stmt :: ss)) : State k z := by
  induction pre with
  | here =>
    rw [List.nil_append,suffixCons] at room
    obtain ⟨node,last⟩ := room.split (site.cost _) nameGrowth
    cases trace with
    | cons actual _ rest =>
      exact afterSteps rest (last.none nameGrowth) (site.keep rfl h node actual)
  | next first _ ih =>
    rw [List.cons_append,suffixCons] at room
    obtain ⟨front,rest⟩ := room.split ByRole.growsStmt site.costSuffix
    have saved := ((Slots.step d).stepStmtAt _ (child.stmt (d := n)
      fun _ => front.none ByRole.growsStmt) h first).1
    cases trace with
    | cons check _ more =>
      rw [first] at check
      cases check
      exact ih saved rest more

private theorem resolutionRoom (selected : BodyLimits.roots st = .ok rs) (pos : At w i q) :
    ByRole.Room sp (bodySites q.item) 1 .resolution := by
  obtain ⟨v,idx,hit⟩ := Option.bind_eq_some_iff.mp pos.position
  obtain ⟨p⟩ := phases w
  have row := lines p (Pass.unique (BodyLimits.roots_distinctDeclarations selected))
    (List.mem_of_getElem? idx)
  rw [(row.block _ hit).2.1]
  obtain ⟨item,mem,src⟩ := List.mem_flatMap.mp row.source
  have file := ByRole.fileRoom (role := .resolution)
    (BodyLimits.roots_spanInjective selected) row.unit sp
  exact ByRole.itemRoom (file.each (fun _ => ByRole.growsItem) item mem) _ src

variable {Γ : TypedTLA.TyEnv} {c : Cx}

/-- The statement path fixes the scope, job, unit and checker depth.
Selection supplies the occurrence bound for the actual declaration. -/
theorem NameHead.absent (site : NameHead d b stmt sp)
    (hc : Check.checkModel g model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs)
    (path : BodyStmt.StmtPath rs tail true d b (stmt :: ss) n Γ c) :
    c.resAtRec c.unit sp = none := by
  obtain ⟨depth,state,_,_,q,_,prior,_,pos,key,unit,act,body,enter,pre⟩ :=
    actionPrefix hc selected path
  subst d
  have cost : ByRole.Cost sp (bodySites q.item) 1 .resolution := by
    rw [bodySites,body,show checkDepth = (checkDepth-1)+1 from rfl,blockSites]
    exact site.costSuffix
  have keep : KeepsName q sp := by
    intro k address z run h
    have same : k.key.span = sp := by rcases address with eq|eq <;> rw [eq] <;> rfl
    have room := resolutionRoom (sp := sp) selected pos
    rw [bodySites,body,show checkDepth = (checkDepth-1)+1 from rfl,blockSites] at room
    obtain ⟨_,_,loop,leave⟩ := ordinarySuffixRun (BodyStmt.plainAt pos)
      (ordinaryRoot (.inl act)) body enter run
    rw [act] at loop
    rw [← same] at site room
    exact (Slots.Safe.leave (site.suffix pre (Slots.Safe.enter h enter).1 room loop) leave).1
  obtain ⟨specialized,ordinary⟩ := recordedAbsent selected pos cost keep
  rw [Cx.resAtRec,state,← key,← unit,specialized]
  exact ordinary

variable {p : _root_.Surface.Path} {loc s : Span} {pat : Pattern} {ann : Option TypeExpr}
  {x : SExpr} {u t : St} {want : Option Check.Ty}

private theorem nameWrites (ws : List BodyBindings.Write) (h : State k z) :
    State k (ws.foldl BodyBindings.push z) := by
  induction ws generalizing z with
  | nil => exact h
  | cons _ _ ih =>
    exact ih (h.plain rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

local notation "walk" => BodyLimits.Occurrence.visit

/-- The callee charges its own path. Neither the optional type nor the
single payload can use that resolution span. The binding writes are
those of the checked let, including destructuring. -/
theorem inferredHead {y raw last} {ws : List BodyBindings.Write}
    (head : (Check.stepStmtAt (d+1)
      (.let_ pat ann (.mk (.call (.mk (.path p) loc) [.mk none x]) s) sp)).run b = .ok ((),t))
    (read : (ann.mapM (Check.tyAt d)).run b = .ok (want,u))
    (test : (Check.actionCallAt d (.mk (.call (.mk (.path p) loc) [.mk none x]) s)).run u =
      .ok (none,a))
    (payload : (Check.exprAt i x none).run a = .ok (y,last))
    (run : ValueRun (i+2) a (.mk (.call (.mk (.path p) loc) [.mk none x]) s) want z)
    (body : (Check.exprBodyAt (i+2) (.mk (.call (.mk (.path p) loc) [.mk none x]) s) want).run a =
      .ok (raw,last))
    (post : t = ws.foldl BodyBindings.push z) :
    NameHead (d+1) b (.let_ pat ann (.mk (.call (.mk (.path p) loc) [.mk none x]) s) sp)
      p.span := by
  constructor
  · intro n
    rw [statements]
    exact ByRole.Cost.seq ByRole.growsVisit
      (ByRole.Cost.seq (ByRole.growsOpt fun _ => ByRole.growsVisit) directCost)
  intro k n final same h room other
  rw [head] at other
  cases other
  rw [statements] at room
  have types := ByRole.growsOpt (sp := p.span) (role := .resolution)
    (o := ann) (f := fun te => walk n (.ty te)) fun _ => ByRole.growsVisit
  have charge := directCost (n := n) (p := p) (loc := loc) (s := s) (args := [.mk none x])
  obtain ⟨annotation,rhs⟩ :=
    (room.split ByRole.growsVisit (ByRole.Cost.seq types charge)).2.split types charge
  rw [← same] at annotation rhs types
  have clear : Good k ann := fun _ eq => child.ty fun _ => (annotation.none types).opt _ eq
  have start := (optMap clear (fun te ok => (Slots.step d).tyAt te ok) h read).1
  have good := directArguments (k := k) (p := p) (args := [.mk none x])
    (loc := loc) (s := s) (n := n) (fun _ => rhs) same
  rw [post]
  exact nameWrites _ (inferredPreserves test payload run body start (good (.mk none x) (by simp)))

open BodyLimits (ScanCx)
open BodyLayout.StatementSlot
open BodyStmt (StmtPath scanCx)

private theorem stepMode {start} (pre : TailSlot.Prefix d true b start prior)
    (off : start.staticOnly = false) : b.staticOnly = false := by
  induction pre with
  | here => exact off
  | next first _ ih => exact ih ((BodyStmt.headEffect first).staticOnly.trans off)

/-- Keep the statement path while classifying the direct value call.
The inferred branch must use the very same annotation, probe and
binding writes that produced this head's post-state. -/
theorem implicitAgreement {sc : ScanCx} {rs : BodyLimits.RequestRoots sc.st}
    {args : List Arg} {key ps ty}
    (hc : Check.checkModel g model true = .ok sc.st)
    (selected : BodyLimits.roots sc.st = .ok rs)
    (path : StmtPath rs tail true (d+1) b
      (.let_ pat ann (.mk (.call (.mk (.path p) loc) args) s) sp :: ss) n Γ c)
    (ctx : sc.toCx = scanCx c)
    (head : (Check.stepStmtAt (d+1)
      (.let_ pat ann (.mk (.call (.mk (.path p) loc) args) s) sp)).run b = .ok ((),t))
    (read : (ann.mapM (Check.tyAt d)).run b = .ok (want,u))
    (test : (Check.actionCallAt d (.mk (.call (.mk (.path p) loc) args) s)).run u =
      .ok (none,a))
    (names : Check.pathText p ∈ ["Some","Option::Some","Rational::new","Rational::from_int"])
    (clear : BodyStmt.Calls.Clear sc p.span)
    (action : sc.st.callables.get? key = some (.action ps ty)) :
    sc.resAtRec sc.unit p.span ≠ some (.fn key) := by
  intro hit
  have mode : b.staticOnly = false := by
    obtain ⟨_,_,w,_,_,_,_,_,pos,_,_,_,_,enter,pre⟩ := actionPrefix hc selected path
    have eq := Pass.modesAt pos
    rw [recordingStartOfStable (w := w) (resolvedInputStability w)] at eq
    apply stepMode pre
    cases enter
    exact congrArg (fun f => f.2.1) eq
  have off := (((Pass.step d).actionCallAt _).run (b := true) test).staticOnly.trans
    ((BodyBindings.annotationPass read).staticOnly.trans mode)
  obtain ⟨checked,valid,home,later,registry,ready⟩ := actionFrame hc selected path ctx head
  cases checked with
  | step annRun intro post =>
    rw [read] at annRun
    cases annRun
    cases intro with
    | action probe | destruct probe => rw [test] at probe; cases probe
    | choice draw one =>
      obtain ⟨_,shape⟩ := draw
      simp only [_root_.Surface.Expr.k] at shape
      cases shape
      rw [one] at names
      contradiction
    | value probe expr =>
      rw [test] at probe
      cases probe
      rw [post] at later
      obtain ⟨_,_,_,_,_,_,_,rfl,payload,run,body⟩ :=
        inferredAt selected test expr off
          ⟨registry,ready,(inputStart valid read).1,(BodyBindings.annotationPass read).cur.trans home,
            (writesDuring _ _).trans later,fun site _ =>
              actionSaved hc selected path ctx
                (Inside.input site head read fun held => post.symm ▸ afterWrites _ held)⟩
          clear action hit names
      have miss := (inferredHead head read test payload run body post).absent hc selected path
      rw [ctx] at hit
      exact nomatch miss.symm.trans hit

open BodyStmt.Calls (scannedKey keyRead)
open BodyLimits.Failure (CallForm)

/-- A failed checker probe cannot be translated as a bound action.
Keep the original statement path until the callee form is known. -/
theorem negativeAgreement {e : SExpr} {key recv args fn unit ps ty}
    (hc : Check.checkModel g model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs) (passed : BodyLimits.scan st = .ok ())
    (path : StmtPath rs tail true (d+1) b (.let_ pat ann e sp :: ss) (n+2) Γ c)
    (head : (Check.stepStmtAt (d+1) (.let_ pat ann e sp)).run b = .ok ((),t))
    (read : (ann.mapM (Check.tyAt d)).run b = .ok (want,u))
    (test : (Check.actionCallAt d e).run u = .ok (none,a))
    (ordinary : BodyLimits.Failure.draw? e = none)
    (called : calledAction c e = some (key,recv,args))
    (sig : actionOf c key = .ok (fn,unit,ps,ty)) : False := by
  obtain ⟨table,pos,site,hit⟩ := boundRead called sig
  have state := (actionPrefix hc selected path).2.1
  have scanned := path.scanned selected passed
  have plain : ∀ q loc a arg, e.k = .call (.mk (.path q) loc) [.mk a arg] →
      Check.pathText q ≠ "one_of" := by
    intro q loc a arg eq name
    simp [BodyLimits.Failure.draw?,eq,name] at ordinary
  obtain ⟨_,found⟩ := scannedKey scanned plain
  obtain ⟨classified,_⟩ := site.bound ⟨g,model,hc⟩ selected state hit table
  obtain ⟨eq,clear⟩ := keyRead site found
  rw [eq.trans classified] at found
  obtain ⟨sc,ctx,scan,_⟩ := openScan (scanned.bound plain found table).2.2
  have input := ordinaryInput hc selected path ctx head read test ordinary
  have recorded : sc.resAtRec sc.unit pos = some (.fn key) := by rw [ctx]; exact hit
  have action : sc.st.callables.get? key = some (.action ps ty) := by rw [ctx]; exact table
  have clean : BodyStmt.Calls.Clear sc pos := by rw [ctx]; exact clear
  have same : sc.st = st := by rw [ctx]; exact state
  clear state
  subst st
  cases site with
  | method => exact methodAgreement (d := 998) hc selected input clean action scan recorded
  | generic => exact genericAgreement selected input.value clean action recorded
  | @direct p loc args s =>
    by_cases names : Check.pathText p ∈ ["Some","Option::Some","Rational::new","Rational::from_int"]
    · exact implicitAgreement hc selected path ctx head read test names clean action recorded
    have form : CallForm (.mk (.call (.mk (.path p) loc) args) s) s none args := .function
    rcases form.dispatch (c := sc) (d := 999) (n := n+1) with ⟨ok,_⟩ | ⟨_,_,_,fail⟩
    · have lookup : BodyLimits.resolved sc p.span = some (.fn key) := recorded
      have veto := Bool.eq_false_iff.mpr fun veto =>
        ok p.span ⟨rfl,.inr ⟨by rw [lookup]; rfl,veto⟩⟩
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at names
      exact directAgreement selected input.value clean action veto names.1 names.2.1
        names.2.2.1 names.2.2.2 recorded
    rw [fail] at scan
    contradiction

theorem noLocalConflict {name : String}
    (hc : Check.checkModel g model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs) (passed : BodyLimits.scan st = .ok ()) :
    ¬ LocalConflict rs name := by
  intro bad
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,
    path,head,read,test,ordinary,called,sig⟩ := bad.bound hc selected passed
  exact negativeAgreement hc selected passed path head read test ordinary called sig

/-- Both predicate and action paths reflect absence, including the
checker's internal step binder. The path supplies the checker run. -/
theorem ValuePath.reflectsLocals {e} (path : ValuePath rs Γ c d b e want n)
    (selected : BodyLimits.roots st = .ok rs) (passed : BodyLimits.scan st = .ok ()) :
    ReflectsLocals b c := by
  obtain ⟨_,_,_,_,_,_,_,_,site,_⟩ := path.localSource
  obtain ⟨_,_,hc⟩ := site.checked
  intro name absent
  exact Classical.byContradiction fun hit =>
    noLocalConflict hc selected passed (path.localConflict selected absent hit)

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
