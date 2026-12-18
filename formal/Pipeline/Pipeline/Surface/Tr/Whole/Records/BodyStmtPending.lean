import Pipeline.Surface.Tr.Whole.Records.BodyStmtBranches

/-! F0019, #440. The negative probe of a trailing else call runs after
all the preceding guards and blocks, in the same committed action. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Branches
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyHistory
open BodyLimits (RequestRoots Scanned)

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {st b z u : St} {rs : RequestRoots st} {S : Ty} {Γ : TyEnv} {c : Cx}
  {d j n l : Nat} {e : SExpr} {sp : Span} {v : V}

private theorem resultAt {step xs} (path : StmtPath rs e step d b xs n Γ c)
    (action : step = true) : ∃ k ps, b.within = some k ∧
      st.callables.get? k = some (.action ps rs.state) := by
  induction path with
  | root entry _ =>
    subst step
    obtain ⟨_,_,_,_,owner,_,_,entered,_⟩ := entry.block
    cases entered
    rcases entry.requested with ⟨_,hit,_⟩ | ⟨_,hit,_⟩ <;> exact ⟨_,_,owner,hit⟩
  | suffix _ head _ ih =>
    obtain ⟨k,ps,owner,hit⟩ := ih
    rw [action] at head
    exact ⟨k,ps,(stepStmtOwner head).trans owner,hit⟩

structure Interval (c : Cx) (b z : St) : Prop where
  log : Log.Retained c z
  keep : ∀ {a : St}, Calls.Link b a → Calls.Link a z → ∀ {k sig},
    signature (a.callables.get? k) = some sig →
    signature (c.st.callables.get? k) = some sig

theorem atRoot {g model} (w : History g model st)
    (selected : BodyLimits.roots st = .ok rs)
    (here : ActionReached rs d rs.state b [] e z n Γ c (Alg.act .empty S) (Out.top S)) :
    ∃ i q ss pos start finish, At w i q ∧ q.sig.action = true ∧
      c.key = q.key ∧ q.start.cur = c.unit ∧ q.item.body = .mk ss e pos ∧
      Check.enter.run q.start = .ok ((),start) ∧ Before (checkDepth-1) start ss b [] ∧
      (checkBlock q.sig q.item).run q.start = .ok ((),finish) ∧
      Check.leave.run z = .ok ((),finish) := by
  obtain ⟨rfl,i,q,ss,site,start,atBlock,action,body,entered,prev⟩ :=
    here.site.path.actionOccurrence w selected rfl
  have prefixOwner {a xs} (h : Before (checkDepth-1) start ss a xs) :
      a.within = some q.key := by
    induction h with
    | here => cases entered; exact atBlock.owner
    | next _ head ih => exact (stepStmtOwner head).trans ih
  have key := Option.some.inj (here.site.frame.owner.symm.trans (prefixOwner prev))
  obtain ⟨_,_,owner,hit⟩ := resultAt here.site.path rfl
  rw [Option.some.inj (owner.symm.trans (prefixOwner prev))] at hit
  have decl := (declarationPreservation selected atBlock).callable
  rw [hit] at decl
  have result : q.sig.result = rs.state := by rw [← Option.some.inj decl]
  have unit := (Pass.Safe.enter.run (b := true) entered).cur.symm.trans
    (prev.progress.cur.symm.trans here.site.frame.unit)
  obtain ⟨finish,block,_⟩ := Log.afterBlock atBlock
  refine ⟨i,q,ss,site,start,finish,atBlock,action,key,unit,body,entered,prev,block,?_⟩
  rw [checkBlock,ite_eq_left action] at block
  rw [result,body,Check.stepBlock,show checkDepth = (checkDepth-1)+1 from rfl,stepBlockRun] at block
  obtain ⟨_,_,entry,run,leave⟩ := scopeRun block
  rw [entered] at entry; cases entry
  have tail := prev.rest run
  rw [here.run] at tail; cases tail
  exact leave

private theorem intervalRoot (selected : BodyLimits.roots st = .ok rs)
    (here : ActionReached rs d rs.state b [] e z n Γ c (Alg.act .empty S) (Out.top S)) :
    Interval c b z := by
  obtain ⟨_,_,hc⟩ := here.site.checked
  obtain ⟨w⟩ := checkedHistory hc
  obtain ⟨i,q,ss,pos,start,finish,atBlock,action,key,_,_,entered,prev,block,leave⟩ :=
    atRoot w selected here
  obtain ⟨_,run,retain⟩ := Calls.blockSignature selected atBlock action
  obtain ⟨_,block',after,_⟩ := Log.afterBlock atBlock
  rw [block] at block'; cases block'
  have mode := (show Log.Safe (checkBlock q.sig q.item) by unfold checkBlock; check_log).run block
  rw [checkBlock,ite_eq_left action,run] at block
  cases block
  constructor
  · constructor
    · rw [here.site.finalState]
      exact (Log.Safe.leave.run leave).toHistory.trans after
    · intro plain i
      rw [here.site.finalState,key]
      exact Log.noShadow selected atBlock (mode.mode.symm.trans
        ((Log.Safe.leave.run leave).mode.trans plain)) i
  · intro a left right k sig found
    rw [here.site.finalState]
    have before := Calls.Link.ofEffect ((Pass.Safe.enter.run entered).trans prev.progress.toEffect)
    exact retain (before.trans left) (right.trans (.ofEffect (Pass.Safe.leave.run leave))) found

theorem Path.interval (selected : BodyLimits.roots st = .ok rs)
    (path : Path rs S Γ c d z n l b e) : Interval c b z := by
  induction path with
  | root here _ => exact intervalRoot selected here
  | next _ guard body ih =>
    have pre := (((Pass.step d).exprAt _ _).run (b := true) guard).trans
      (((Pass.step d).stepBlockAt _ _).run body)
    exact ⟨ih.log,fun left right => ih.keep ((Calls.Link.ofEffect pre).trans left) right⟩

theorem Path.checked (path : Path rs S Γ c d z n l b e) :
    ∃ g model, Check.checkModel g model true = .ok st := by
  induction path with
  | root here _ => exact here.site.checked
  | next _ _ _ ih => exact ih

theorem Interval.fn {a k ps t} (h : Interval c b z) (left : Calls.Link b a)
    (right : Calls.Link a z) (hit : a.callables.get? k = some (.fn ps t)) :
    c.st.callables.get? k = some (.fn ps t) := by
  have final := h.keep left right (k := k) (sig := ⟨ps,false,t⟩) (by rw [hit]; rfl)
  cases eq : c.st.callables.get? k with
  | none => rw [eq] at final; contradiction
  | some item =>
    rw [eq] at final
    cases item <;> cases final
    rfl

theorem Interval.regular {recv args k}
    (h : Interval c b z) (frame : BodyExpr.Frame st b Γ c)
    (probe : (Check.actionCallAt j e).run b = .ok (none,u))
    (site : Calls.CallSite e sp recv args)
    (expr : (Check.exprAt j e (some rs.state)).run u = .ok (v,z))
    (regular : ¬ Calls.MaySkip j u (some rs.state) e)
    (clear : Calls.Clear c sp) (found : c.resAtRec c.unit sp = some (.fn k)) :
    ∃ ps t, c.st.callables.get? k = some (.fn ps t) := by
  have start := frame.transport (BodyExpr.probePreserves probe)
  have pre := ((Pass.step j).actionCallAt e).run (b := true) probe
  obtain ⟨i,raw,a,body,⟨_,tag,note,read⟩,after,history⟩ :=
    Calls.callWrite start.ordinary site regular expr
  have effect := ((Pass.step i).exprBodyAt _ _).run (b := true) body
  have write := Calls.written note (effect.record.trans start.recording)
    (effect.cur.trans start.unit) (fun _ => (exprBodyOwner body).trans start.owner)
  have target := (h.log.before history).dispatch write clear
  rw [found] at target
  have eq : tag = .fn k := by
    cases tag <;> try contradiction
    cases target; rfl
  obtain ⟨mid,ps,t,first,last,hit⟩ := read k eq
  exact ⟨ps,t,h.fn (.ofEffect (pre.trans first)) (.ofEffect (last.trans after)) hit⟩

open BodyLimits.Failure (boundKey CallForm visit Collision)

private theorem noCollision {pos recv args} (form : CallForm e pos recv args)
    (a : BodyLimits.ScanCx) (scan : visit (l+1) a (n+1) (.action e) = .ok ()) :
    ∀ s, ¬ Collision a e s := by
  rcases form.dispatch (d := l) (n := n) (c := a) with ⟨clear,_⟩ | ⟨_,_,_,bad⟩
  · exact clear
  · rw [bad] at scan; contradiction

theorem clean {recv args} (site : Calls.CallSite e sp recv args)
    (scan : Scanned l (scanCx c) n (.action e)) :
    Calls.Clear c sp ∧ ∀ {k}, c.resAtRec c.unit sp = some (.fn k) → ¬ Calls.Veto e := by
  have form : ∃ pos, CallForm e pos recv args := by
    cases site
    · exact ⟨_,.method⟩
    · exact ⟨_,.function⟩
    · exact ⟨_,.function⟩
  obtain ⟨_,form⟩ := form
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt scan.actionRoom)
  cases l with
  | zero => contradiction
  | succ l =>
    have clear : ¬ Collision (scanCx c) e sp := noCollision (l := l) (n := n) form _ scan sp
    have key : BodyLimits.Failure.keySite e = some sp := by cases site <;> rfl
    constructor
    · apply Bool.eq_false_iff.mpr
      exact fun bad => clear ⟨key,.inl bad⟩
    · intro k found veto
      have hit : BodyLimits.resolved (scanCx c) sp = some (.fn k) := found
      refine clear ⟨key,.inr ⟨by rw [hit]; rfl,?_⟩⟩
      cases site <;> first | contradiction | exact veto

theorem noKey (h : ¬ ∃ sp recv args, Calls.CallSite e sp recv args) :
    boundKey (scanCx c) e = none := by
  obtain ⟨k,s⟩ := e
  cases k <;> try rfl
  case method => exact False.elim (h ⟨_,_,_,.method⟩)
  rename_i f args
  obtain ⟨k,p⟩ := f
  cases k <;> try rfl
  case path => exact False.elim (h ⟨_,_,_,.direct⟩)
  rename_i path ts mem
  cases mem
  · rfl
  · exact False.elim (h ⟨_,_,_,.generic⟩)

theorem Last.edge {call} (last : Last rs S Γ c d z (j+1) n l b e)
    (ordinary : BodyExpr.Ordinary e)
    (probe : (Check.actionCallAt j e).run b = .ok (some call,u)) :
    Check.compatible call.state rs.state = true ∧
      (Check.addStep call.key).run u = .ok ((),z) := by
  have run := last.run
  rw [Check.stepAt] at run
  unfold BodyExpr.Ordinary at ordinary
  split at run <;> try (rename_i kind; rw [kind] at ordinary; exact False.elim ordinary)
  obtain ⟨_,_,hit,cont⟩ := bindRun run
  rw [probe] at hit; cases hit
  obtain ⟨⟨⟩,_,check,rest⟩ := bindRun cont
  unfold Check.expectTy at check
  split at check
  · cases check
    obtain ⟨⟨⟩,_,edge,done⟩ := bindRun rest
    cases done
    exact ⟨by assumption,edge⟩
  · obtain ⟨_,_,_,rest⟩ := bindRun check
    obtain ⟨_,_,_,bad⟩ := bindRun rest
    contradiction

theorem Last.positive {call}
    (selected : BodyLimits.roots st = .ok rs)
    (last : Last rs S Γ c d z (j+1) n l b e)
    (frame : BodyExpr.Frame st b Γ c)
    (probe : (Check.actionCallAt j e).run b = .ok (some call,u)) :
    Check.compatible call.state rs.state = true ∧
    boundKey (scanCx c) e = some call.key ∧
    c.st.callables.get? call.key = some (.action call.params call.state) ∧
    ∃ sp recv args f home, Calls.CallSite e sp recv args ∧
      calledAction c e = some (call.key,recv,args) ∧
      c.st.fnDefs.get? call.key = some (f,home) := by
  obtain ⟨sp,recv,args,_,_,site,first,rest,hit,note⟩ := Calls.probeWrite probe
  obtain ⟨ok,edge⟩ := last.edge (by cases site <;> trivial) probe
  have interval := last.path.interval selected
  have right := rest.trans (.ofEffect ((Pass.Safe.addStep _).run edge))
  have final := interval.keep first right (k := call.key) (sig := ⟨call.params,true,call.state⟩)
    (by rw [hit]; rfl)
  have sig : c.st.callables.get? call.key = some (.action call.params call.state) := by
    cases h : c.st.callables.get? call.key with
    | none => rw [h] at final; contradiction
    | some item =>
      rw [h] at final
      cases item <;> cases final
      rfl
  have post := frame.transport (BodyExpr.probePreserves probe)
  have write := Calls.written note post.recording post.unit (fun _ => post.owner)
  have keep := interval.log.before ((Log.Safe.addStep _).run edge)
  have read := keep.resolve write (clean site (last.path.scan selected)).1
  obtain ⟨key,f,home,called,item⟩ := site.bound last.path.checked selected frame.finalState read sig
  exact ⟨ok,by cases site <;> exact key,sig,sp,recv,args,f,home,site,called,item⟩

/-- Earlier arms restore the scope in which the receiver is evaluated.
Its temporary is fresh for every live variable of the suspended caller. -/
theorem Path.caller (path : Path rs S Γ c d z n l b e) :
    c.st = st ∧ Frame b Γ c ∧ ∀ a : Cx, a.temp "receiver" ∉ c.live := by
  induction path with
  | root here _ => exact ⟨here.site.finalState,here.site.frame,here.site.path.receiverFresh⟩
  | next _ guard body ih =>
    exact ⟨ih.1,(ih.2.1.restore (BodyExpr.exprPreserves guard)).restore (blockPreserves body),ih.2.2⟩

variable {call : Check.ActionCall} {recv : Option SExpr} {args : List _root_.Surface.Arg}
  {f : _root_.Surface.FnItem} {home : Nat} {σ : Ty}

/-- Unlike a bound call, a final call may have spent scanner depth on
earlier siblings. Invert this exact scan, including the inline budget. -/
theorem inlineScan (site : Calls.CallSite e sp recv args)
    (scan : Scanned l (scanCx c) n (.action e))
    (key : boundKey (scanCx c) e = some call.key)
    (sig : c.st.callables.get? call.key = some (.action call.params call.state))
    (item : c.st.fnDefs.get? call.key = some (f,home)) :
    ∃ r, n = r+2 ∧ InlineScan c (l-1) r call recv args := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt scan.actionRoom)
  cases l with
  | zero => contradiction
  | succ l =>
    have form : ∃ pos, CallForm e pos recv args := by
      cases site
      · exact ⟨_,.method⟩
      · exact ⟨_,.function⟩
      · exact ⟨_,.function⟩
    obtain ⟨pos,form⟩ := form
    obtain ⟨a,ha,pass⟩ : ∃ a : BodyLimits.ScanCx, a.toCx = scanCx c ∧
        visit (l+1) a (n+1) (.action e) = .ok () := ⟨_,rfl,scan⟩
    rw [← ha] at key
    rcases form.dispatch (d := l) (n := n) (c := a) with ⟨_,ok⟩ | ⟨_,_,_,bad⟩
    · rw [ok,key] at pass
      change BodyLimits.Failure.inlineCall l a n pos call.key recv args = .ok () at pass
      cases n with
      | succ r => exact ⟨r,rfl,a,pos,ha,pass⟩
      | zero =>
        have caller : a.st = c.st := (congrArg Cx.st ha).trans rfl
        rw [← caller] at sig item
        rw [BodyLimits.Failure.inlineAction item sig] at pass
        obtain ⟨_,bad,_⟩ := BodyLimits.splitRun pass
        contradiction
    · rw [bad] at pass; contradiction

/-- The state expected by the caller can differ from the declared
return type. Checker compatibility gives exactly the same layout. -/
theorem Last.invoke (selected : BodyLimits.roots st = .ok rs)
    (children : Leaves rs S) (last : Last rs S Γ c d z (j+1) n l b e)
    (probe : (Check.actionCallAt j e).run b = .ok (some call,u))
    (site : Calls.CallSite e sp recv args)
    (layout : Front.lay st Front.layDepth rs.state = some σ)
    (ok : Check.compatible call.state rs.state = true)
    (key : boundKey (scanCx c) e = some call.key)
    (sig : c.st.callables.get? call.key = some (.action call.params call.state))
    (item : c.st.fnDefs.get? call.key = some (f,home))
    (called : calledAction c e = some (call.key,recv,args)) :
    InlineChild .empty Γ c (n-1) (Alg.act .empty S) call.key recv args σ := by
  obtain ⟨r,rfl,seen⟩ := inlineScan site (last.path.scan selected) key sig item
  obtain ⟨finalState,frame,fresh⟩ := last.path.caller
  obtain ⟨arity,count⟩ := seen.arity selected last.path.checked finalState probe called item sig
  obtain ⟨a,first,finish,input⟩ := Invoke.inputs frame fresh probe called seen item sig count
  have result := (BodyExpr.compatibleLayout ok).trans layout
  have terms := children.invoke last probe called input result
  obtain ⟨pts,mapped,len⟩ := parameterLayouts (c := c) (ps := call.params)
    (fun t mem => (seen.checks item sig).layouts t (.tail _ mem))
  have regular : c.st.fxOps.lookup call.key = none := by
    obtain ⟨_,_,checked⟩ := last.path.checked
    obtain ⟨history⟩ := checkedHistory checked
    rw [finalState,Log.noOperations history]; rfl
  exact inlineTerms item sig regular seen arity count (by rw [finalState]; exact result)
    mapped len (Invoke.inline input terms mapped)

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Branches
