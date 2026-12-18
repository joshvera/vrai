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
def InlineScan (c : Cx) (j : Nat) (call : ActionCall) (recv : Option SExpr)
    (args : List Arg) : Prop :=
  ∃ (a : BodyLimits.ScanCx) (pos : Span), a.toCx = scanCx c ∧
    inlineCall 999 a (j+1) pos call.key recv args = .ok ()

theorem StmtReached.boundScan
    (selected : BodyLimits.roots st = .ok rs)
    (here : StmtReached rs true (d+1) b (.let_ p ann e s :: xs) tail (j+2) Γ c)
    (plain : ¬ Draw p e) (probe : Probe d b ann e w (some call) z)
    (called : calledAction c e = some (call.key,recv,args)) : InlineScan c j call recv args := by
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

theorem InlineScan.checks (seen : InlineScan c j call recv args)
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

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
