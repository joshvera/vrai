import Pipeline.Surface.Tr.Whole.Records.BodyStmtReads

/-! F0019, #440. Recover the inputs to inlineA at a reached bound
action. The checker writes the path or member resolution, while the
scanner charges a direct call at the span of the entire expression. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
open _root_.Surface TypedTLA
open _root_.Surface.Check (St ActionCall)
open BodyLimits (RequestRoots splitRun)
open BodyLimits.Failure (CallForm boundKey inlineAction inlineCall)
open BodyHistory

variable {st b z : St} {rs : RequestRoots st} {Γ : TyEnv} {c : Cx}
  {p : Pattern} {ann : Ann} {e tail : SExpr} {s : Span}
  {xs : List SStmt} {d j : Nat} {w : Option Check.Ty} {call : ActionCall}
  {recv : Option SExpr} {args : List Arg} {f : FnItem} {home : Nat}

theorem Calls.CallSite.actuals {sp key recv' args'}
    (site : Calls.CallSite e sp recv args)
    (called : calledAction c e = some (key,recv',args')) :
    recv = recv' ∧ args = args' := by
  have unpack {r xs k} {p : Prop} [Decidable p]
      (h : (if p then some (k,r,xs) else none) = some (key,recv',args')) :
      r = recv' ∧ xs = args' := by
    split at h <;> cases h
    exact ⟨rfl,rfl⟩
  cases site <;> simp only [calledAction] at called
  all_goals split at called <;> try contradiction
  all_goals exact unpack called

/-- Keep the scan at the receiver and arguments of this occurrence,
including the callee's source context for any nested annotations. -/
def InlineScan (c : Cx) (depth j : Nat) (call : ActionCall) (recv : Option SExpr)
    (args : List Arg) : Prop :=
  ∃ (a : BodyLimits.ScanCx) (pos : Span), a.toCx = scanCx c ∧
    inlineCall depth a (j+1) pos call.key recv args = .ok ()

theorem StmtReached.boundScan
    (selected : BodyLimits.roots st = .ok rs)
    (here : StmtReached rs true (d+1) b (.let_ p ann e s :: xs) tail (j+2) Γ c)
    (plain : ¬ Draw p e) (probe : Probe d b ann e w (some call) z)
    (called : calledAction c e = some (call.key,recv,args)) : InlineScan c 999 j call recv args := by
  obtain ⟨key,_,signature,_⟩ := here.positive selected plain probe
  obtain ⟨_,_,scan⟩ := (here.path.scanned selected here.scan).bound
    (here.notChoice selected plain) key signature
  obtain ⟨_,_,run⟩ := probe
  obtain ⟨sp,r,as,_,_,site,_⟩ := Calls.probeWrite run
  obtain ⟨hr,hs⟩ := site.actuals called
  subst r as
  have form : ∃ pos, CallForm e pos recv args := by
    cases site
    · exact ⟨_,.method⟩
    · exact ⟨_,.function⟩
    · exact ⟨_,.function⟩
  obtain ⟨pos,form⟩ := form
  have eq : boundKey (scanCx c) e = some call.key := by
    have hit := (Calls.keyRead site key).1.symm
    cases site <;> exact hit
  obtain ⟨a,ha,pass⟩ : ∃ a : BodyLimits.ScanCx, a.toCx = scanCx c ∧
      BodyLimits.Failure.visit (999+1) a (j+1+1) (.action e) = .ok () := by
    unfold BodyLimits.Scanned at scan
    exact ⟨_,rfl,scan⟩
  rw [← ha] at eq
  rcases form.dispatch (d := 999) (n := j+1) (c := a) with ⟨_,ok⟩ | ⟨_,_,_,bad⟩
  · rw [ok,eq] at pass
    exact ⟨a,pos,ha,pass⟩
  · rw [bad] at pass; contradiction

structure InlineChecks (c : Cx) (call : ActionCall) (recv : Option SExpr) (f : FnItem) : Prop where
  receiver : recv.isSome = f.selfParam.isSome
  result : (call.state == .nat) = false
  fresh : c.active.contains call.key = false
  layouts : ∀ t ∈ call.state :: call.params, ∃ τ, Front.lay c.st Front.layDepth t = some τ

variable {depth : Nat}

theorem InlineScan.checks (seen : InlineScan c depth j call recv args)
    (item : c.st.fnDefs.get? call.key = some (f,home))
    (sig : c.st.callables.get? call.key = some (.action call.params call.state)) :
    InlineChecks c call recv f := by
  obtain ⟨a,pos,ha,pass⟩ := seen
  have caller : a.st = c.st := (congrArg Cx.st ha).trans rfl
  rw [← caller] at sig item
  rw [inlineAction item sig] at pass
  obtain ⟨_,_,rest⟩ := splitRun pass
  dsimp only at rest
  split at rest <;> try contradiction
  rename_i form
  split at rest <;> try contradiction
  rename_i ordinary
  obtain ⟨_,layouts,rest⟩ := splitRun rest
  refine ⟨by simpa using form,Bool.eq_false_iff.mpr ordinary,?_,?_⟩
  · have active : a.active = c.active := (congrArg Cx.active ha).trans rfl
    rw [← active]
    apply Bool.eq_false_iff.mpr
    intro cycle
    split at rest
    · obtain ⟨_,_,last⟩ := splitRun rest
      simp only [cycle,Bool.or_true,↓reduceIte] at last
      contradiction
    · simp only [cycle,Bool.or_true,↓reduceIte] at rest
      contradiction
  · intro t mem
    have checked := BodyLimits.eachScan layouts _ mem
    rw [← caller]
    cases h : Front.lay a.st Front.layDepth t with
    | some τ => exact ⟨τ,rfl⟩
    | none =>
      simp only [BodyLimits.layout,h,Option.isNone_none,↓reduceIte] at checked
      obtain ⟨_,_,impossible⟩ := splitRun checked
      contradiction

theorem StmtReached.boundLayouts
    (selected : BodyLimits.roots st = .ok rs)
    (here : StmtReached rs true (d+1) b (.let_ p ann e s :: xs) tail (j+2) Γ c)
    (plain : ¬ Draw p e) (probe : Probe d b ann e w (some call) z) :
    ∀ t ∈ call.state :: call.params, ∃ τ, Front.lay st Front.layDepth t = some τ := by
  obtain ⟨_,_,sig,_,_,_,_,called,item⟩ := here.positive selected plain probe
  have checks := (here.boundScan selected plain probe called).checks item sig
  rw [← here.finalState]
  exact checks.layouts

open BodyHistory.Pass

theorem Calls.argumentCount {ps name sp vs}
    (checked : (Check.callArgsAt d args ps name sp).run b = .ok (vs,z)) :
    args.length = ps.length := by
  cases d with
  | zero => rw [Check.callArgsAt.eq_def] at checked; contradiction
  | succ d =>
    rw [Check.callArgsAt.eq_def] at checked
    obtain ⟨_,_,_,rest⟩ := bindRun checked
    split at rest
    · obtain ⟨_,_,bad,_⟩ := bindRun rest
      contradiction
    · simpa using ‹¬ (args.length != ps.length) = true›

/-- Use the actual probe for the number of arguments, and the committed
declaration for the number of binders. A method consumes its receiver
before binding any explicit parameter. -/
theorem InlineScan.arity
    (selected : BodyLimits.roots st = .ok rs)
    (checked : ∃ g model, Check.checkModel g model true = .ok st)
    (finalState : c.st = st)
    (run : (Check.actionCallAt d e).run b = .ok (some call,z))
    (called : calledAction c e = some (call.key,recv,args))
    (seen : InlineScan c depth j call recv args)
    (item : c.st.fnDefs.get? call.key = some (f,home))
    (sig : c.st.callables.get? call.key = some (.action call.params call.state)) :
    call.params.length = f.params.length + f.selfParam.toList.length ∧
      args.length = f.params.length := by
  have form := (seen.checks item sig).receiver
  have table : signature (st.callables.get? call.key) = some ⟨call.params,true,call.state⟩ := by
    rw [← finalState,sig]
    rfl
  obtain ⟨_,_,ok⟩ := checked
  obtain ⟨history⟩ := checkedHistory ok
  obtain ⟨i,q,pos,key⟩ := callableCoverage history selected table
  have decl := declarationPreservation selected pos
  rw [finalState] at item
  have arity := decl.arity
  rw [← key] at item table
  have same := Option.some.inj (decl.callable.symm.trans table)
  have fn := congrArg Prod.fst (Option.some.inj (decl.item.symm.trans item))
  dsimp only at fn
  rw [same,fn] at arity
  change call.params.length = _ at arity
  refine ⟨arity,?_⟩
  obtain ⟨_,r,as,_,_,site,_,_,_,_,_,_,_,check⟩ := Calls.probeInputs run
  obtain ⟨hr,hs⟩ := site.actuals called
  subst r as
  have actual := Calls.argumentCount check
  rw [form] at actual
  cases h : f.selfParam <;> simp [h] at actual arity <;> omega

theorem StmtReached.boundArity
    (selected : BodyLimits.roots st = .ok rs)
    (here : StmtReached rs true (d+1) b (.let_ p ann e s :: xs) tail (j+2) Γ c)
    (plain : ¬ Draw p e) (probe : Probe d b ann e w (some call) z)
    (called : calledAction c e = some (call.key,recv,args))
    (item : c.st.fnDefs.get? call.key = some (f,home)) :
    call.params.length = f.params.length + f.selfParam.toList.length ∧
      args.length = f.params.length := by
  obtain ⟨_,_,sig,_⟩ := here.positive selected plain probe
  have seen := here.boundScan selected plain probe called
  obtain ⟨_,_,run⟩ := probe
  exact seen.arity selected here.checked here.finalState run called item sig

/-- After the inline wrapper and the argument binders, the block
scanner still charged a positive budget. -/
theorem InlineScan.room (seen : InlineScan c depth j call recv args)
    (item : c.st.fnDefs.get? call.key = some (f,home))
    (sig : c.st.callables.get? call.key = some (.action call.params call.state)) :
    args.length + 1 < j := by
  obtain ⟨a,pos,ha,pass⟩ := seen
  have caller : a.st = c.st := (congrArg Cx.st ha).trans rfl
  rw [← caller] at sig item
  rw [inlineAction item sig] at pass
  obtain ⟨_,_,rest⟩ := splitRun pass
  dsimp only at rest
  split at rest <;> try contradiction
  split at rest <;> try contradiction
  obtain ⟨_,_,rest⟩ := splitRun rest
  have body : BodyLimits.Failure.actionBody depth a (j+1) call.key f home args call.params = .ok () := by
    split at rest
    · obtain ⟨_,_,rest⟩ := splitRun rest
      split at rest <;> first | contradiction | assumption
    · split at rest <;> first | contradiction | assumption
  unfold BodyLimits.Failure.actionBody at body
  obtain ⟨_,_,visit⟩ := splitRun body
  cases h : j+1-2-args.length with
  | succ => omega
  | zero =>
    rw [h] at visit
    cases eq : f.body
    rw [eq] at visit
    cases depth <;> contradiction

theorem parameterLayouts {ps : List Check.Ty}
    (all : ∀ t ∈ ps, ∃ τ, Front.lay c.st Front.layDepth t = some τ) :
    ∃ pts, ps.mapM c.lay = .ok pts ∧ pts.length = ps.length := by
  induction ps with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons t ts ih =>
    obtain ⟨τ,hit⟩ := all t (.head _)
    obtain ⟨pts,rest,len⟩ := ih (fun x h => all x (.tail _ h))
    have one : c.lay t = .ok τ := by rw [Cx.lay,hit]; rfl
    refine ⟨τ :: pts,?_,by simp [len]⟩
    rw [List.mapM_cons,one,rest]
    rfl

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
