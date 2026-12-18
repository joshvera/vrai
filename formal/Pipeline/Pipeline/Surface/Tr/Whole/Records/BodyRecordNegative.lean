import Pipeline.Surface.Tr.Whole.Records.BodyRecordGuardLocals
import Pipeline.Surface.Tr.Whole.Records.BodyRecordValueTables
import Pipeline.Surface.Tr.Whole.Records.BodyReceiverReplay
import Pipeline.Surface.Tr.Whole.Records.BodyRecordMatchScan

/-! F0019, #440. Action classification before a free shorthand.
Recover the input to a negative probe without assuming the translator
also took the value branch. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyStmt (StmtPath scanCx)
open BodyLimits (ScanCx)
open BodyLayout BodyLayout.StatementSlot
open BodyHistory (At History)

variable {st b z : St} {rs : BodyLimits.RequestRoots st} {g : Graph} {model : String}
  {c : Cx} {sc : ScanCx} {tail e : SExpr} {ss : List SStmt} {d n : Nat} {Γ : TyEnv}

/-- The prefix ends at precisely the state indexed by StmtPath. -/
private theorem appendHead {start u stmt prior}
    (pre : TailSlot.Prefix d true b start prior)
    (head : (Check.stepStmtAt d stmt).run b = .ok ((),u)) :
    TailSlot.Prefix d true u start (prior ++ [stmt]) := by
  induction pre with
  | here => exact .next head .here
  | next first _ ih => exact .next first ih

theorem actionPrefix
    (hc : Check.checkModel g model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs)
    (path : StmtPath rs tail true d b ss n Γ c) :
    d = checkDepth-1 ∧ c.st = st ∧ ∃ w : History g model st, ∃ j q start prior sp,
      At w j q ∧ q.key = c.key ∧ q.start.cur = c.unit ∧ q.sig.action = true ∧
      q.item.body = .mk (prior ++ ss) tail sp ∧
      Check.enter.run q.start = .ok ((),start) ∧ TailSlot.Prefix d true b start prior := by
  induction path with
  | root entry body =>
    obtain ⟨sig,hit,_⟩ := BodySound.requestedArity entry.requested
    obtain ⟨_,_,_,atQ,key,item,home,same,_,_,enter⟩ := committedVisit hc selected entry hit
    obtain ⟨state,unit,owner,_⟩ := BodySound.requestedContext entry.requested
    refine ⟨rfl,state,_,_,_,_,[],_,atQ,key.trans owner.symm,home.trans unit.symm,?_,
      by rw [item,body]; rfl,enter,.here⟩
    rw [same]
    rcases entry.requested with ⟨_,init,_⟩ | ⟨_,next,_⟩
    · rw [init] at hit; cases hit; rfl
    · rw [next] at hit; cases hit; rfl
  | suffix _ head move ih =>
    obtain ⟨depth,state,_,_,_,_,prior,sp,atQ,key,home,act,body,enter,pre⟩ := ih
    have same := BodyStmt.moveCaller move
    refine ⟨depth,(congrArg Cx.st same).trans state,_,_,_,_,prior ++ [_],sp,atQ,
      key.trans (congrArg Cx.key same).symm,home.trans (congrArg Cx.unit same).symm,
      act,?_,enter,appendHead pre head⟩
    simpa only [List.append_assoc,List.singleton_append] using body

open BodyHistory BodyHistory.Slots

/-- Protect a child of the actual statement even when the target classified
the statement differently. No action-dispatch equation is needed. -/
theorem actionSaved {stmt x u}
    (hc : Check.checkModel g model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs)
    (path : StmtPath rs tail true d b (stmt :: ss) n Γ c)
    (ctx : sc.toCx = scanCx c) (site : Inside d true b stmt x u) :
    Saved sc u x.sp := by
  obtain ⟨depth,state,_,_,_,_,prior,_,visit,key,home,act,body,enter,pre⟩ :=
    actionPrefix hc selected path
  subst d
  obtain ⟨cost,localRun⟩ := fromOrdinarySuffix (u := u) (e := x) (BodyStmt.plainAt visit)
    (ordinaryRoot (.inl act)) body enter
    (site.costSuffix (before := prior) (after := ss) (tail := tail)) (by
      intro mode k h active room a v trace
      rw [act] at trace
      exact site.keep pre h active room trace)
  have keep := committed selected visit cost localRun
  have state' : sc.st = st := (congrArg Cx.st ctx).trans state
  have unit := home.trans (congrArg Cx.unit ctx).symm
  have owner := key.trans (congrArg Cx.key ctx).symm
  refine ⟨keep.typed.active,keep.survives state' (keep.unit.trans unit).symm owner.symm,?_⟩
  intro off p _
  rw [← owner,state']
  exact keep.noShadow off p

private theorem afterPrefix {start prior ret out}
    (pre : TailSlot.Prefix d true b start prior)
    (loop : BodyStmt.Suffixes d ret tail z true out start (prior ++ ss)) :
    BodyStmt.Suffixes d ret tail z true out b ss := by
  induction pre with
  | here => exact loop
  | next first _ ih =>
    cases loop with
    | cons run _ more =>
      rw [first] at run
      cases run
      exact ih more

/-- The checker head, type indices and surviving tables all refer to the
same statement occurrence. In particular the head starts at b. -/
theorem actionFrame {stmt}
    (hc : Check.checkModel g model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs)
    (path : StmtPath rs tail true d b (stmt :: ss) n Γ c)
    (ctx : sc.toCx = scanCx c)
    (head : (Check.stepStmtAt d stmt).run b = .ok ((),z)) :
    BodyStmt.Head b z true d stmt ∧ Index.State (Index.extent b) b ∧ b.cur = sc.unit ∧
    Pass.During z sc.st ∧ BodyStmt.Guard.Registry sc.st ∧
    (sc.unit < sc.st.units.size ∧ sc.st.opaqueTys = []) := by
  obtain ⟨depth,state,w,_,q,start,_,_,visit,_,home,act,body,enter,pre⟩ :=
    actionPrefix hc selected path
  subst d
  obtain ⟨_,_,loop,tables⟩ := rootEnd visit body enter (.inl act)
  rw [act] at loop
  obtain ⟨ok,result⟩ := Index.signatureAt visit
  obtain ⟨le,entry,_⟩ := Index.Safe.enter (Index.Extent.refl _) ok enter
  obtain ⟨valid,_,localUnit⟩ := pre.indices entry (Index.Bound.more le result)
  have unit := home.trans (congrArg Cx.unit ctx).symm
  have loc : start.cur = sc.unit := by cases enter; exact unit
  have state' : sc.st = st := (congrArg Cx.st ctx).trans state
  rw [state']
  cases afterPrefix pre loop with
  | cons run checked more =>
    simp only [↓reduceIte,head] at run
    cases run
    exact ⟨checked,valid,localUnit.trans loc,(StatementSlot.during more).trans tables,
      BodyStmt.Guard.registered w selected,unit ▸ Pass.unitAt visit,Pass.noOpaque w⟩

/-- Keep ordinary mode at the state where the value call starts.
This excludes the extra builtin methods enabled by static checking. -/
def OrdinaryProbe (sc : ScanCx) (e : SExpr) : Prop :=
  ∃ d b a w v z, (Check.actionCallAt d e).run b = .ok (none,a) ∧
    (Check.exprAt d e w).run a = .ok (v,z) ∧ a.staticOnly = false ∧
    Index.Good (Index.extent b) w ∧ Operand.Region sc b z e true

theorem OrdinaryProbe.value (input : OrdinaryProbe sc e) : ProbedValue sc e := by
  obtain ⟨_,_,_,_,_,_,test,expr,_,rest⟩ := input
  exact ⟨_,_,_,_,_,_,test,expr,rest⟩

private theorem ordinaryPrefix {start prior} (pre : TailSlot.Prefix d true b start prior)
    (off : start.staticOnly = false) : b.staticOnly = false := by
  induction pre with
  | here => exact off
  | next first _ ih => exact ih ((BodyStmt.headEffect first).staticOnly.trans off)

theorem ordinaryInput {p : Pattern} {ann : Option TypeExpr} {sp : Span} {w u m}
    (hc : Check.checkModel g model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs)
    (path : StmtPath rs tail true (d+1) b (.let_ p ann e sp :: ss) n Γ c)
    (ctx : sc.toCx = scanCx c)
    (head : (Check.stepStmtAt (d+1) (.let_ p ann e sp)).run b = .ok ((),z))
    (read : (ann.mapM (Check.tyAt d)).run b = .ok (w,u))
    (probe : (Check.actionCallAt d e).run u = .ok (none,m))
    (ordinary : BodyLimits.Failure.draw? e = none) :
    OrdinaryProbe sc e := by
  have mode : b.staticOnly = false := by
    obtain ⟨_,_,w,_,_,_,_,_,pos,_,_,_,_,enter,pre⟩ := actionPrefix hc selected path
    have eq := Pass.modesAt pos
    rw [recordingStartOfStable (w := w) (resolvedInputStability w)] at eq
    apply ordinaryPrefix pre
    cases enter
    exact congrArg (fun f => f.2.1) eq
  have off := (((Pass.step d).actionCallAt _).run (b := true) probe).staticOnly.trans
    ((BodyBindings.annotationPass read).staticOnly.trans mode)
  obtain ⟨checked,valid,home,later,registry,ready⟩ := actionFrame hc selected path ctx head
  cases checked with
  | step annotation intro post =>
    rw [read] at annotation
    cases annotation
    cases intro with
    | action test | destruct test => rw [probe] at test; cases test
    | choice draw one =>
      obtain ⟨_,shape⟩ := draw
      simp [BodyLimits.Failure.draw?,shape,one] at ordinary
    | value test expr =>
      rw [probe] at test
      cases test
      obtain ⟨before,dest⟩ := inputStart valid read
      rw [post] at later
      refine ⟨_,_,_,_,_,_,probe,expr,off,dest,registry,ready,before,
        (BodyBindings.annotationPass read).cur.trans home,(writesDuring _ _).trans later,?_⟩
      intro y a site _
      apply actionSaved hc selected path ctx
      refine ⟨inputCost site,?_⟩
      intro mode i last k h active room other
      obtain ⟨first,flag,rhs⟩ := beforeInput site read h active room
      obtain ⟨held,snap⟩ := site.protect first flag rhs
      cases other with
      | step annRun next finish =>
        rw [read] at annRun
        cases annRun
        cases next with
        | action test | destruct test => rw [probe] at test; cases test
        | choice draw one =>
          obtain ⟨_,shape⟩ := draw
          simp [BodyLimits.Failure.draw?,shape,one] at ordinary
        | value test visit =>
          rw [probe] at test
          cases test
          rw [expr] at visit
          cases visit
          exact ⟨finish.symm ▸ afterWrites _ held,snap⟩

/-- A failed checker probe suffices. In particular, no boundKey = none
premise is used to obtain the receiver replay. -/
theorem negativeInput {p : Pattern} {ann : Option TypeExpr} {sp : Span} {w u m}
    (hc : Check.checkModel g model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs)
    (path : StmtPath rs tail true (d+1) b (.let_ p ann e sp :: ss) n Γ c)
    (ctx : sc.toCx = scanCx c)
    (head : (Check.stepStmtAt (d+1) (.let_ p ann e sp)).run b = .ok ((),z))
    (read : (ann.mapM (Check.tyAt d)).run b = .ok (w,u))
    (probe : (Check.actionCallAt d e).run u = .ok (none,m))
    (ordinary : BodyLimits.Failure.draw? e = none) :
    ProbedValue sc e :=
  (ordinaryInput hc selected path ctx head read probe ordinary).value

open BodyLimits.Failure (visit CallForm inlineAction boundKey inherited)
open BodyLimits (splitRun Scanned)

variable {x : SExpr} {f : Ident} {args : List Arg} {s : Span} {key : String}
  {fn : FnItem} {unit : Nat} {ps : List Check.Ty} {t : Check.Ty}

theorem actionReceiverVisit
    (ok : visit (d+1) sc (n+1) (.action (.mk (.method x f args) s)) = .ok ())
    (read : BodyLimits.resolved sc f.span = some (.fn key))
    (decl : sc.st.fnDefs.get? key = some (fn,unit))
    (table : sc.st.callables.get? key = some (.action ps t)) :
    inherited sc (.mk (.method x f args) s) = false ∧
      visit d sc (n-1) (.value x) = .ok () := by
  have bound : boundKey sc (.mk (.method x f args) s) = some key := by
    simp only [boundKey,BodyLimits.Failure.keySite,_root_.Surface.Expr.k,Bind.bind,Option.bind,read,table]
    rfl
  have form : CallForm (.mk (.method x f args) s) f.span (some x) args := .method
  rcases form.dispatch (c := sc) (d := d) (n := n) with ⟨clean,dispatch⟩ | ⟨_,_,_,bad⟩
  · constructor
    · exact Bool.eq_false_iff.mpr fun bad =>
        clean f.span ⟨rfl,.inr ⟨by rw [read]; rfl,bad⟩⟩
    rw [dispatch,bound] at ok
    simp only at ok
    rw [inlineAction decl table] at ok
    obtain ⟨_,_,rest⟩ := splitRun ok
    dsimp only at rest
    split at rest
    · obtain ⟨_,bad,_⟩ := splitRun rest; contradiction
    split at rest
    · obtain ⟨_,bad,_⟩ := splitRun rest; contradiction
    obtain ⟨_,_,rest⟩ := splitRun rest
    obtain ⟨_,recv,_⟩ := splitRun rest
    exact recv
  rw [bad] at ok
  contradiction

/-- A successful action dispatch both vetoes an intrinsic receiver and
visits the receiver before scanning the inlined action body. -/
theorem actionReceiverScan
    (scan : Scanned (d+1) c (n+1) (.action (.mk (.method x f args) s)))
    (hit : c.resAtRec c.unit f.span = some (.fn key))
    (item : c.st.fnDefs.get? key = some (fn,unit))
    (sig : c.st.callables.get? key = some (.action ps t)) :
    inherited c (.mk (.method x f args) s) = false ∧ Scanned d c (n-1) (.value x) := by
  obtain ⟨sc,same,ok,close⟩ := openScan scan
  have read : BodyLimits.resolved sc f.span = some (.fn key) := by rw [same]; exact hit
  have table : sc.st.callables.get? key = some (.action ps t) := by rw [same]; exact sig
  have decl : sc.st.fnDefs.get? key = some (fn,unit) := by rw [same]; exact item
  obtain ⟨veto,recv⟩ := actionReceiverVisit ok read decl table
  exact ⟨by rw [← same]; exact veto,close _ _ _ recv⟩

open BodyStmt.Calls (CallSite scannedKey keyRead classify)

/-- Use the original block scan to discharge the replay's conflict
alternative, even when the action is absent from the checker probe. -/
theorem negativeReceiverType {p : Pattern} {ann : Option TypeExpr} {sp : Span} {w u m}
    (hc : Check.checkModel g model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs)
    (path : StmtPath rs tail true (d+1) b (.let_ p ann (.mk (.method x f args) s) sp :: ss) (n+2) Γ c)
    (passed : BodyLimits.scan st = .ok ())
    (head : (Check.stepStmtAt (d+1) (.let_ p ann (.mk (.method x f args) s) sp)).run b = .ok ((),z))
    (read : (ann.mapM (Check.tyAt d)).run b = .ok (w,u))
    (probe : (Check.actionCallAt d (.mk (.method x f args) s)).run u = .ok (none,m))
    (hit : c.resAtRec c.unit f.span = some (.fn key))
    (sig : c.st.callables.get? key = some (.action ps t)) :
    inherited (scanCx c) (.mk (.method x f args) s) = false ∧
    ∃ sc : ScanCx, sc.toCx = scanCx c ∧ ∃ i a r v,
      (Check.exprAt i x none).run a = .ok (r,v) ∧ a.cur = sc.unit ∧
      Pass.During v sc.st ∧ Saved sc v x.sp ∧ BodyLimits.typed sc x.sp = some r.ty := by
  have scanned := path.scanned selected passed
  have plain : ∀ q loc a arg, (_root_.Surface.Expr.mk (.method x f args) s).k =
      .call (.mk (.path q) loc) [.mk a arg] → Check.pathText q ≠ "one_of" := by
    intro q loc a arg eq
    cases eq
  obtain ⟨k,found⟩ := scannedKey scanned plain
  have site : CallSite (.mk (.method x f args) s) f.span (some x) args := .method
  have same := (actionPrefix hc selected path).2.1
  obtain ⟨classified,fn,unit,_,item⟩ := site.bound ⟨g,model,hc⟩ selected same hit sig
  rw [(keyRead site found).1.trans classified] at found
  have action := (scanned.bound plain found sig).2.2
  obtain ⟨veto,receiver⟩ := actionReceiverScan action hit item sig
  obtain ⟨sc,ctx,ok,_⟩ := openScan receiver
  have twice := (negativeInput hc selected path ctx head read probe rfl).receiver
  refine ⟨veto,sc,ctx,?_⟩
  obtain ⟨i,a,r,v,second,home,later,saved | clash⟩ := twice.root
  · exact ⟨i,a,r,v,second,home,later,saved⟩
  exact False.elim ((SiteLimit.instanceClash clash).rejects (BodyLimits.Failure.valueSite ok).1)

/-- An ordinary action move cannot use the one_of branch of the scanner. -/
theorem notDrawn {p ann sp}
    (selected : BodyLimits.roots st = .ok rs) (passed : BodyLimits.scan st = .ok ())
    (path : StmtPath rs tail true d b (.let_ p ann e sp :: ss) n Γ c)
    (plain : ¬ BodyStmt.Draw p e) : BodyLimits.Failure.draw? e = none := by
  unfold BodyLimits.Failure.draw?
  split
  · rename_i q fn a arg eq
    split
    · rename_i key
      replace key := eq_of_beq key
      obtain ⟨one,pos,rfl,name⟩ := BodyStmt.oneOfPath key
      obtain ⟨_,s⟩ := e
      cases eq
      have simple := ((path.scanned selected passed).oneOf key).1
      refine (plain ⟨?_,one,pos,fn,a,arg,s,rfl,name⟩).elim
      unfold BodyLimits.simple at simple
      split at simple
      · exact ⟨_,_,_,rfl⟩
      · contradiction
    rfl
  rfl

theorem LocalConflict.bound {name : String} (bad : LocalConflict rs name)
    (hc : Check.checkModel g model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs) (passed : BodyLimits.scan st = .ok ()) :
    name = "(step)" ∧ ∃ tail d b p ann e sp ss n Γ c z w u m key recv args fn unit ps t,
      StmtPath rs tail true (d+1) b (.let_ p ann e sp :: ss) (n+2) Γ c ∧
      (Check.stepStmtAt (d+1) (.let_ p ann e sp)).run b = .ok ((),z) ∧
      (ann.mapM (Check.tyAt d)).run b = .ok (w,u) ∧
      (Check.actionCallAt d e).run u = .ok (none,m) ∧ BodyLimits.Failure.draw? e = none ∧
      calledAction c e = some (key,recv,args) ∧ actionOf c key = .ok (fn,unit,ps,t) := by
  obtain ⟨_,_,_,stmt,_,_,_,_,c,_,_,_,path,head,move,old,absent,hit,kind⟩ := bad
  cases stmt with
  | require => exact False.elim kind
  | requireLet =>
    obtain ⟨before,same⟩ := matchingGuardLocals hc selected passed path head move _ absent
    exact (hit (same.trans (old before))).elim
  | let_ =>
    obtain ⟨eq,called,_,_,_,read,probe⟩ := kind
    cases move with
    | name _ value | pattern _ value => exact (called (value rfl)).elim
    | choice draw =>
      obtain ⟨before,same⟩ := choiceLocal (c := c) draw head absent
      exact (hit (same.trans (old before))).elim
    | bound plain found sig =>
      exact ⟨eq,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,path,head,read,probe,
        notDrawn selected passed path plain,found,sig⟩

/-- Recover the declaration and the precise resolution span used by
the target, including the generic path case. -/
theorem boundRead {recv}
    (called : calledAction c e = some (key,recv,args))
    (sig : actionOf c key = .ok (fn,unit,ps,t)) :
    c.st.callables.get? key = some (.action ps t) ∧
    ∃ pos, CallSite e pos recv args ∧ c.resAtRec c.unit pos = some (.fn key) := by
  constructor
  · unfold actionOf at sig
    split at sig <;> try contradiction
    split at sig <;> try contradiction
    cases sig
    assumption
  have site : ∃ pos r xs, CallSite e pos r xs := by
    apply Classical.byContradiction
    intro miss
    rw [(BodyStmt.Calls.noSite miss c c).2] at called
    contradiction
  have guardEq {a : Bool} {x y : String × Option SExpr × List SArg}
      (h : (if a then some x else none) = some y) : x = y := by
    cases a <;> cases h
    rfl
  obtain ⟨pos,r,xs,form⟩ := site
  cases form <;> simp only [calledAction] at called
  all_goals
    split at called <;> try contradiction
    cases guardEq called
    exact ⟨_,by constructor,by assumption⟩

private theorem noOneOf (ordinary : BodyLimits.Failure.draw? e = none) :
    ∀ q loc a arg, e.k = .call (.mk (.path q) loc) [.mk a arg] →
      Check.pathText q ≠ "one_of" := by
  intro q loc a arg eq name
  simp [BodyLimits.Failure.draw?,eq,name] at ordinary

/-- Both sides of a putative disagreement now share one scan context,
the same dispatch span and the same operand. -/
theorem LocalConflict.ordinaryDispatch {name : String} (bad : LocalConflict rs name)
    (hc : Check.checkModel g model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs) (passed : BodyLimits.scan st = .ok ()) :
    ∃ sc : ScanCx, sc.st = st ∧ ∃ n e pos recv args key ps t,
      CallSite e pos recv args ∧ sc.resAtRec sc.unit pos = some (.fn key) ∧
      sc.st.callables.get? key = some (.action ps t) ∧
      BodyStmt.Calls.Clear sc pos ∧ OrdinaryProbe sc e ∧
      visit 1000 sc (n+2) (.action e) = .ok () := by
  obtain ⟨_,tail,d,b,p,ann,e,sp,ss,n,Γ,c,z,w,u,m,key,recv,args,fn,unit,ps,t,
    path,head,read,probe,ordinary,called,sig⟩ := bad.bound hc selected passed
  obtain ⟨table,pos,site,hit⟩ := boundRead called sig
  have state := (actionPrefix hc selected path).2.1
  have scanned := path.scanned selected passed
  obtain ⟨_,found⟩ := scannedKey scanned (noOneOf ordinary)
  obtain ⟨classified,_⟩ := site.bound ⟨g,model,hc⟩ selected state hit table
  obtain ⟨eq,clear⟩ := keyRead site found
  rw [eq.trans classified] at found
  obtain ⟨sc,ctx,action,_⟩ := openScan (scanned.bound (noOneOf ordinary) found table).2.2
  have input := ordinaryInput hc selected path ctx head read probe ordinary
  refine ⟨sc,?_,n,e,pos,recv,args,key,ps,t,site,?_,?_,?_,input,action⟩
  all_goals rw [ctx]
  · exact state
  · exact hit
  · exact table
  · exact clear

theorem LocalConflict.dispatch {name : String} (bad : LocalConflict rs name)
    (hc : Check.checkModel g model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs) (passed : BodyLimits.scan st = .ok ()) :
    ∃ sc : ScanCx, sc.st = st ∧ ∃ n e pos recv args key ps t,
      CallSite e pos recv args ∧ sc.resAtRec sc.unit pos = some (.fn key) ∧
      sc.st.callables.get? key = some (.action ps t) ∧
      BodyStmt.Calls.Clear sc pos ∧ ProbedValue sc e ∧
      visit 1000 sc (n+2) (.action e) = .ok () := by
  obtain ⟨_,state,_,_,_,_,_,_,_,_,site,hit,table,clear,input,scan⟩ :=
    bad.ordinaryDispatch hc selected passed
  exact ⟨_,state,_,_,_,_,_,_,_,_,site,hit,table,clear,input.value,scan⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
