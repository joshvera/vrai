import Pipeline.Surface.Tr.Whole.Records.BodyExprConversion
import Pipeline.Surface.Tr.Whole.Records.BodyRecordScanCases

/-! F0012, #440. A recursive getter translates its receiver again
under an extended function environment, with one less unit of fuel.
Keep the original checker path and use the second scan for each cost. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyLimits (Scanned splitRun)
open BodyLimits.Failure (immediate expected charge)

variable {st b a : St} {rs : BodyLimits.RequestRoots st} {c : Cx} {i k n j : Nat}
  {s : Span} {x : SExpr} {f : Ident} {Φ : FnTyEnv} {Γ : TyEnv} {ρ : Ty} {y : V}

/-- Named projections have nominal bases, so their checks exclude a
conversion. A tuple can contain a convertible component. -/
inductive ReplayOperand (b : St) (c : Cx) : SExpr → Prop where
  | direct {e} (seen : BodyRecords.DirectOperand b e) : ReplayOperand b c e
  | stored {e} {f : Ident} {s} (base : ReplayOperand b c e)
      (absent : c.resAtRec c.unit f.span = none) : ReplayOperand b c (.mk (.field e f) s)
  | component {e idx pos s} (base : ReplayOperand b c e) (plain : c.wantAtRec c.unit e.sp = none) :
      ReplayOperand b c (.mk (.component e idx pos) s)

theorem ReplayOperand.regular (seen : ReplayOperand b c x) : immediate c x = false := by
  cases seen with
  | direct h => cases h <;> simp [immediate, _root_.Surface.Expr.k]
  | stored | component => simp [immediate, _root_.Surface.Expr.k]

private theorem replayExpected {q : BodyLimits.ScanCx}
    (seen : ReplayOperand b c x) (same : q.toCx = c)
    (passed : expected j q (n - charge q s - 1) x = .ok ())
    (close : ∀ d fuel job, BodyLimits.Failure.visit d q fuel job = .ok () →
      Scanned d c fuel job) :
    ∃ m, n - charge c s = m+2 ∧ Scanned j c m (.value x) := by
  obtain ⟨_,m,rfl,paid,child⟩ := BodyRecords.expectedValueStart passed (by rw [same]; exact seen.regular)
  rw [same] at paid
  exact ⟨m+1,by omega,close _ _ _ child⟩

theorem ReplayOperand.componentScan {idx pos} (seen : ReplayOperand b c x)
    (scan : Scanned j c n (.value (.mk (.component x idx pos) s))) :
    ∃ m, n - charge c s = m+2 ∧ Scanned (j-1) c m (.value x) := by
  obtain ⟨q,same,ok,close⟩ := BodyRecords.openScan scan
  cases j with
  | zero => contradiction
  | succ j =>
    obtain ⟨_,_,rest⟩ := splitRun ok
    obtain ⟨_,_,passed⟩ := splitRun rest
    exact replayExpected seen same passed close

theorem ReplayOperand.storedScan (seen : ReplayOperand b c x)
    (stored : c.resAtRec c.unit f.span = none)
    (scan : Scanned j c n (.value (.mk (.field x f) s))) :
    ScanTrace.CleanName c f.span ∧ ∃ m, n - charge c s = m+2 ∧ Scanned (j-1) c m (.value x) := by
  obtain ⟨q,same,ok,close⟩ := BodyRecords.openScan scan
  cases j with
  | zero => contradiction
  | succ j =>
    obtain ⟨_,_,rest⟩ := splitRun ok
    obtain ⟨_,_,passed⟩ := splitRun rest
    obtain ⟨_,dispatch,child⟩ := splitRun passed
    obtain ⟨r,read,ret⟩ := splitRun dispatch
    change BodyLimits.resolution q f.span = .ok r at read
    rw [BodyLayout.PathVisit.resolutionRun] at read
    split at read
    · contradiction
    rename_i clean
    refine ⟨?_,?_⟩
    · rw [same] at clean; exact Bool.eq_false_iff.mpr clean
    have empty : BodyLimits.resolved q f.span = none := by rw [same]; exact stored
    rw [empty] at read
    cases read; cases ret
    exact replayExpected seen same child close

/-- Reuse the committed path for the recording and the fresh scan
for fuel. The function environment may already include the getter. -/
def ReceiverReplay (rs : BodyLimits.RequestRoots st) (b : St) (c : Cx)
    (Γ : TyEnv) (Φ : FnTyEnv) (x : SExpr) : Prop :=
  ∀ {i fuel y a ρ j n}, ValuePath rs c i b x none fuel →
    (Check.exprAt i x none).run b = .ok (y,a) →
    Front.lay st Front.layDepth y.ty = some ρ →
    c.wantAtRec c.unit x.sp = none → Scanned j c n (.value x) → Ready n Φ Γ c x ρ

theorem ReplayOperand.directReady (direct : BodyRecords.DirectOperand b x)
    (selected : BodyLimits.roots st = .ok rs) (frame : Frame st b Γ c)
    (scans : ScanTrace rs c) : ReceiverReplay rs b c Γ Φ x := by
  cases direct with
  | self =>
    intro i fuel y a ρ j n _ run layout plain scan
    obtain ⟨d,r,m,rfl,trace⟩ := traceExpr run
    rw [trace.resultEq] at layout
    have raw := trace.body
    cases d with
    | zero => rw [Check.exprBodyAt] at raw; contradiction
    | succ d =>
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (BodyRecords.valueRoom scan).2)
      obtain ⟨x,τ,name,lay,bound⟩ := frame.selfPresent (Δ := Γ) raw (fun _ _ bound => bound)
      cases lay.symm.trans layout
      exact readyOfValue (by simp [_root_.Surface.Expr.k]) ⟨_,receiver plain name bound⟩
  | @path p pos seen =>
    intro i fuel y a ρ j n path run layout plain scan
    obtain ⟨d,r,m,rfl,trace⟩ := traceExpr run
    obtain ⟨name,t,info,seg,hit⟩ := seen
    have raw := trace.body
    have step : r.ty = t ∧ (Check.noteRes p.span (.local_ name.text)).run b = .ok ((),m) := by
      cases d with
      | zero => rw [Check.exprBodyAt] at raw; contradiction
      | succ d =>
        rw [Check.exprBodyAt.eq_def] at raw
        exact BodyRecords.localPathRun seg hit raw
    have record := pathRecorded selected frame.finalState scans (.simple (p := p)) path trace.body
    have read := record.read (path.bodyRecording selected trace.body) step.2
    have room := (PathForm.paid (.simple (p := p)) scan).1
    obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2,by omega⟩
    obtain ⟨σ,lay,term⟩ := lexicalRead (k := k) (Φ := Φ) frame plain read hit
    rw [trace.resultEq] at layout
    change Front.lay st Front.layDepth r.ty = some ρ at layout
    rw [step.1] at layout
    cases lay.symm.trans layout
    exact readyOfValue (by simp [_root_.Surface.Expr.k]) term

theorem ReplayOperand.componentReady {idx pos} (base : ReplayOperand b c x)
    (free : c.wantAtRec c.unit x.sp = none) (ih : ReceiverReplay rs b c Γ Φ x)
    (selected : BodyLimits.roots st = .ok rs) (frame : Frame st b Γ c)
    (scans : ScanTrace rs c) (history : TypeHistory rs c) :
    ReceiverReplay rs b c Γ Φ (.mk (.component x idx pos) s) := by
  intro i fuel y a ρ j n path run layout plain scan
  obtain ⟨d,r,m,rfl,trace⟩ := traceExpr run
  have raw := trace.body
  cases d with
  | zero => rw [Check.exprBodyAt] at raw; contradiction
  | succ d =>
    obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (scans.budgetAt path).2.1)
    obtain ⟨k,cost,seen⟩ := base.componentScan scan
    change c.wantAtRec c.unit s = none at plain
    simp [charge,plain] at cost
    subst n
    obtain ⟨v,cs,child,ty,item⟩ := componentRun raw
    have edge := VisitPath.component path plain
    have read := history.bases selected scans.budgetAt edge child ⟨cs,ty⟩
    obtain ⟨_,lay⟩ := siteLayout (scans.budgetAt edge).1 read
    rw [ty] at read lay
    obtain ⟨ts,σ,rfl,mapped,atIndex,field⟩ := projectionLayout lay item
    rw [frame.finalState] at lay field
    rw [trace.resultEq] at layout
    cases field.symm.trans layout
    obtain ⟨_,term⟩ := (ih edge child (by rw [ty]; exact lay) free seen).2
    exact readyOfValue (by simp [_root_.Surface.Expr.k]) (componentValue plain read mapped atIndex term)

theorem ReplayOperand.storedReady (base : ReplayOperand b c x)
    (stored : c.resAtRec c.unit f.span = none)
    (ih : ReceiverReplay rs b c Γ Φ x)
    (selected : BodyLimits.roots st = .ok rs) (frame : Frame st b Γ c)
    (scans : ScanTrace rs c) (history : TypeHistory rs c) :
    ReceiverReplay rs b c Γ Φ (.mk (.field x f) s) := by
  intro i fuel y a ρ j n path run layout plain scan
  obtain ⟨d,r,m,rfl,trace⟩ := traceExpr run
  have raw := trace.body
  cases d with
  | zero => rw [Check.exprBodyAt] at raw; contradiction
  | succ d =>
    obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (scans.budgetAt path).2.1)
    obtain ⟨_,k,cost,seen⟩ := base.storedScan stored scan
    change c.wantAtRec c.unit s = none at plain
    simp [charge,plain] at cost
    subst n
    obtain ⟨v,z,owner,fs,child,ty,kind,finish⟩ := fieldRun raw
    have record := fieldOwner selected frame.finalState scans path raw child ty kind
    cases finish with
    | derived miss lookup write =>
      simp only [miss,Option.isSome_none,Bool.false_eq_true,↓reduceIte] at record
      have resolved := record.read (path.bodyRecording selected raw) write
      rw [stored] at resolved
      contradiction
    | stored hit result _ =>
      simp only [hit,Option.isSome_some,↓reduceIte] at record
      have global := (path.facts selected).toGlobalCtors.later (((BodyHistory.Pass.step d).exprAt _ _).tables child)
      rw [← frame.finalState] at global
      obtain ⟨_,decl⟩ := (global.retains record).declaration kind (by intro bad; contradiction)
      have visible : c.st.opaqueTys.contains owner = false := by rw [frame.finalState,path.noOpaque]; rfl
      have edge := VisitPath.stored path plain stored
      have read := history.unhinted selected scans.budgetAt edge child (by rw [ty]; intro can; contradiction)
      have free := path.receiverPlain selected child ty read seen
      obtain ⟨_,lay⟩ := siteLayout (scans.budgetAt edge).1 read
      rw [ty] at read lay
      obtain ⟨ts,σ,idx,rfl,mapped,index,item,field⟩ := storedLayout visible decl lay hit
      rw [frame.finalState] at lay field
      rw [trace.resultEq] at layout
      change Front.lay st Front.layDepth r.ty = some ρ at layout
      rw [result] at layout
      cases field.symm.trans layout
      obtain ⟨term,baseTr⟩ := (ih edge child (by rw [ty]; exact lay) free seen).2
      obtain ⟨_,slot⟩ := fieldAt item term
      have checked : c.checkTy x.sp = .ok (.def_ owner) := by rw [Cx.checkTy,read]; rfl
      have ordinary : readsHandler c (.def_ owner) = .ok () := by
        simp only [readsHandler,visible,Bool.false_eq_true,↓reduceIte]; rfl
      have shape : c.structFields (.def_ owner) = .ok fs := by rw [Cx.structFields,decl]; rfl
      exact readyOfValue (by simp [_root_.Surface.Expr.k])
        ⟨_,BodyRecords.storedField plain checked ordinary shape mapped index baseTr slot⟩

theorem ReplayOperand.ready (chain : ReplayOperand b c x)
    (selected : BodyLimits.roots st = .ok rs) (frame : Frame st b Γ c)
    (scans : ScanTrace rs c) (history : TypeHistory rs c) : ReceiverReplay rs b c Γ Φ x := by
  induction chain with
  | direct leaf => exact directReady leaf selected frame scans
  | component base free ih => exact base.componentReady free ih selected frame scans history
  | stored base absent ih => exact base.storedReady absent ih selected frame scans history

/-- Projection checks have no expected type. The committed root
therefore identifies the exact source even when another check left
a destination. Keep its resolution protection for a nested path. -/
theorem Enclosed.replayRead {g model}
    (atSite : Enclosed rs c i b x none)
    (checked : Check.checkModel g model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs) (frame : Frame st b Γ c)
    (run : (Check.exprAt i x none).run b = .ok (y,a))
    (site : BodyLimits.site c x.sp = .ok ()) :
    c.tyAtRec c.unit x.sp = some y.ty ∧
    (∀ dst, c.wantAtRec c.unit x.sp = some dst → BodyRecords.ConversionPair y.ty dst) ∧
    ((a.inMono || a.synthetic) = false → ∀ loc, c.st.monoRes.get? (c.key,loc) = none) := by
  obtain ⟨history⟩ := BodyHistory.checkedHistory checked
  obtain ⟨_,_,_,_,root,lift⟩ := atSite.lift
  obtain ⟨state,_,q,_,saved⟩ := root.committed history selected (lift (.here run))
  obtain ⟨_,unit,owner,_⟩ := exprPreserves run
  have key : c.key = q.key := Option.some.inj ((owner.trans frame.owner).symm.trans saved.owner)
  have caller := unit.trans frame.unit
  have keep := (saved.full run).survives state caller.symm key
  obtain ⟨t,read,_,exactTy⟩ := BodyStmt.TypeWrite.agreement run frame.recording keep
  have source : c.tyAtRec c.unit x.sp = some y.ty := (exactTy rfl) ▸ read
  refine ⟨source,fun dst hit => ?_,fun plain => ?_⟩
  · exact saved.conversion history selected state caller key site (by rw [Cx.checkTy,source]; rfl) hit
  · rw [state,key]
    exact saved.noShadow plain

/-- Pay for a conversion only on re-entry at a different marker.
The scanner reserves that step even when two equal spans share a
marker, so the raw translation may have one spare step. -/
theorem Enclosed.replayValue {g model kind} {mark : Option (Nat × Nat × Nat)}
    (atSite : Enclosed rs c i b (.mk kind s) none)
    (checked : Check.checkModel g model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs) (frame : Frame st b Γ c)
    (run : (Check.exprAt i (.mk kind s) none).run b = .ok (y,a))
    (layout : Front.lay c.st Front.layDepth y.ty = some ρ)
    (scan : Scanned j c n (.value (.mk kind s))) (room : n ≤ k)
    (raw : ∀ (m : Option (Nat × Nat × Nat)) fuel, n - charge c s ≤ fuel →
      (c.wantAtRec c.unit s = none ∨ m = some (c.unit,s.lo,s.hi)) →
      ∃ t, tr fuel Φ Γ {c with met := m} (.mk kind s) = .ok ⟨ρ,t⟩) :
    ∃ t, tr k Φ Γ {c with met := mark} (.mk kind s) = .ok ⟨ρ,t⟩ := by
  cases hit : c.wantAtRec c.unit s with
  | none => exact raw mark k (by omega) (.inl hit)
  | some dst =>
    by_cases same : mark = some (c.unit,s.lo,s.hi)
    · exact raw mark k (by omega) (.inr same)
    obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt
      (Nat.lt_of_lt_of_le (BodyRecords.valueRoom scan).2 room))
    obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (BodyRecords.valueRoom scan).1)
    obtain ⟨q,eq,ok,_⟩ := BodyRecords.openScan scan
    have site := (BodyLimits.Failure.valueSite ok).1
    rw [eq] at site
    obtain ⟨source,pair,_⟩ := atSite.replayRead checked selected frame run site
    have lay := (compatibleLayout (pair dst hit).compatible).symm.trans layout
    have parts : BodyRecords.PartsAt {c with met := mark} 64 y.ty dst ρ :=
      BodyRecords.PartsAt.ofSite (c := {c with met := mark}) (s := s) site source hit lay
    refine parts.convert source hit lay (bne_iff_ne.mpr same) ?_
    exact raw _ p (by simp [charge,hit]; omega) (.inr rfl)

open BodyHistory.Pass (ResFrame)

/-- A local path and a derived-field miss both finish their body
with noteRes. The post-body recording protects the same owner. -/
theorem Enclosed.replayName {g model d v z u sp r}
    (atSite : Enclosed rs c (d+2) b x none)
    (checked : Check.checkModel g model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs) (frame : Frame st b Γ c)
    (facts : VisitFacts b st c.unit)
    (trace : Trace d b x none v z y a)
    (later : BodyHistory.Pass.During z st)
    (site : BodyLimits.site c x.sp = .ok ())
    (note : (Check.noteRes sp r).run u = .ok ((),z))
    (clean : ScanTrace.CleanName c sp) :
    c.resAtRec c.unit sp = some r := by
  obtain ⟨_,_,_,run⟩ := trace.continuation
  obtain ⟨_,_,free⟩ := atSite.replayRead checked selected frame run site
  have value : BodyLayout.ValueRun d b x none a := ⟨_,.inl run⟩
  have same := (Prod.mk.inj (value.afterBody trace.body).2).2
  have post := (facts.body trace.body).recording
  have key := (((Lexical.step d).exprBodyAt _ _).run trace.body).2.trans frame.owner
  have owner := Prod.mk.inj (BodyLayout.PathVisit.resOwner note)
  have pre := (BodyHistory.Pass.Safe.noteRes _ _).progress (b := true) note
  have active := pre.record.symm.trans post.1
  have write : ResFrame.Wrote u z (if z.inMono || z.synthetic then some c.key else none)
      (c.unit,sp.lo,sp.hi) r := by
    rw [owner.2,← post.2,pre.cur]
    split
    · exact ResFrame.specialized note active (by assumption) (owner.1.symm.trans key)
    · exact ResFrame.ordinary note active (Bool.eq_false_iff.mpr (by assumption))
  have recorded := ResolutionAt.ofWrite write (by rw [frame.finalState]; exact later.resolutions)
    (fun plain => free (same.trans plain) _) clean
  exact recorded.read ⟨post,key⟩ note

/-- Fuel can exceed the scan by a step when a conversion marker
already matches. Keep the actual checker exit for resolution writes. -/
def ProjectionReplay (rs : BodyLimits.RequestRoots st) (b : St) (c : Cx)
    (Γ : TyEnv) (Φ : FnTyEnv) (x : SExpr) : Prop :=
  ∀ {i y a ρ j n k mark}, Enclosed rs c i b x none →
    (Check.exprAt i x none).run b = .ok (y,a) → BodyHistory.Pass.During a st →
    Front.lay c.st Front.layDepth y.ty = some ρ → Scanned j c n (.value x) → n ≤ k →
    Ready k Φ Γ {c with met := mark} x ρ

private theorem replayBound {v : Var} (bound : Γ v = some ρ) :
    ∃ t, Tm.var (Φ := Φ) (Γ := Γ) v = .ok ⟨ρ,t⟩ := by
  unfold Tm.var
  split <;> rename_i h <;> rw [bound] at h <;> cases h
  exact ⟨_,rfl⟩

theorem ReplayOperand.directProjection {g model}
    (direct : BodyRecords.DirectOperand b x)
    (checked : Check.checkModel g model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs) (frame : Frame st b Γ c)
    (facts : VisitFacts b st c.unit) : ProjectionReplay rs b c Γ Φ x := by
  cases direct with
  | @self s =>
    intro i y a ρ j n k mark atSite run later layout scan room
    apply readyOfValue (by simp [_root_.Surface.Expr.k])
    apply atSite.replayValue checked selected frame run layout scan room
    intro m fuel enough skip
    obtain ⟨d,r,z,rfl,trace⟩ := traceExpr run
    have raw := trace.body
    cases d with
    | zero => rw [Check.exprBodyAt] at raw; contradiction
    | succ d =>
      obtain ⟨v,σ,name,lay,bound⟩ := frame.selfPresent (Δ := Γ) raw (fun _ _ h => h)
      rw [frame.finalState,trace.resultEq] at layout
      cases lay.symm.trans layout
      obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (BodyRecords.valueRoom scan).1)
      obtain ⟨q,eq,ok,_⟩ := BodyRecords.openScan scan
      have paid := (BodyLimits.Failure.valueSite ok).2
      rw [eq] at paid
      change charge c s < n at paid
      obtain ⟨l,rfl⟩ : ∃ l, fuel = l+1 := ⟨fuel-1,by omega⟩
      rcases skip with plain | rfl
      · exact ⟨_,receiver (cx := {c with met := m}) plain name bound⟩
      let cx := {c with met := some (c.unit,s.lo,s.hi)}
      have same : (cx.met != some (cx.unit,s.lo,s.hi)) = false := by simp [cx]
      change cx.self = some v at name
      change ∃ t, tr (l+1) Φ Γ cx _ = .ok ⟨_,t⟩
      rw [tr]
      simp only [same,Bool.false_eq_true,↓reduceIte,name]
      split <;> exact replayBound bound
  | @path p s seen =>
    intro i y a ρ j n k mark atSite run later layout scan room
    apply readyOfValue (by simp [_root_.Surface.Expr.k])
    apply atSite.replayValue checked selected frame run layout scan room
    intro m fuel enough skip
    obtain ⟨d,r,z,rfl,trace⟩ := traceExpr run
    obtain ⟨name,t,info,seg,hit⟩ := seen
    have raw := trace.body
    have step : r.ty = t ∧ (Check.noteRes p.span (.local_ name.text)).run b = .ok ((),z) := by
      cases d with
      | zero => rw [Check.exprBodyAt] at raw; contradiction
      | succ d =>
        rw [Check.exprBodyAt.eq_def] at raw
        exact BodyRecords.localPathRun seg hit raw
    obtain ⟨paid,clean⟩ := PathForm.paid (.simple (p := p)) scan
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (BodyRecords.valueRoom scan).1)
    obtain ⟨q,eq,ok,_⟩ := BodyRecords.openScan scan
    have site := (BodyLimits.Failure.valueSite ok).1
    rw [eq] at site
    have res := atSite.replayName checked selected frame facts trace
      ((BodyRecords.bodyInterval trace).trans later) site step.2 clean
    obtain ⟨l,rfl⟩ : ∃ l, fuel = l+2 := ⟨fuel-2,by omega⟩
    obtain ⟨v,σ,read,lay,bound⟩ := frame.scope.visible _ _ _ hit
    rw [trace.resultEq] at layout
    rw [← step.1] at lay
    cases lay.symm.trans layout
    let cx := {c with met := m}
    have path : tr (l+2) Φ Γ cx (.mk (.path p) s) = trPath (l+1) Φ Γ cx p.span s := by
      rw [tr]
      rcases skip with plain | rfl
      · change cx.wantAtRec cx.unit s = none at plain
        rw [plain]
      have same : (cx.met != some (cx.unit,s.lo,s.hi)) = false := by simp [cx]
      simp only [same,Bool.false_eq_true,↓reduceIte]
      split <;> rfl
    change cx.resAtRec cx.unit p.span = some (.local_ name.text) at res
    change ∃ t, tr (l+2) Φ Γ cx _ = .ok ⟨_,t⟩
    rw [path,trPath]
    simp only [Cx.res,res,Bind.bind,Except.bind,Pure.pure,Except.pure]
    rcases read with found | ⟨miss,eq,self⟩
    · change cx.locals.lookup name.text = some v at found
      rw [found]; exact replayBound bound
    change cx.locals.lookup name.text = none at miss
    change cx.self = some v at self
    rw [miss]
    simp only [Cx.receiverFor,eq,beq_self_eq_true,↓reduceIte,self]
    exact replayBound bound

private theorem replaySite (scan : Scanned j c n (.value x)) :
    BodyLimits.site c x.sp = .ok () := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (BodyRecords.valueRoom scan).1)
  obtain ⟨q,eq,ok,_⟩ := BodyRecords.openScan scan
  rw [← eq]
  exact (BodyLimits.Failure.valueSite ok).1

theorem ReplayOperand.componentProjection {g model idx pos}
    (base : ReplayOperand b c x) (ih : ProjectionReplay rs b c Γ Φ x)
    (checked : Check.checkModel g model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs) (frame : Frame st b Γ c) :
    ProjectionReplay rs b c Γ Φ (.mk (.component x idx pos) s) := by
  intro i y a ρ j n k mark atSite run later layout scan room
  apply readyOfValue (by simp [_root_.Surface.Expr.k])
  apply atSite.replayValue checked selected frame run layout scan room
  intro m fuel enough skip
  obtain ⟨d,r,z,rfl,trace⟩ := traceExpr run
  have raw := trace.body
  cases d with
  | zero => rw [Check.exprBodyAt] at raw; contradiction
  | succ d =>
    obtain ⟨k',cost,seen⟩ := base.componentScan scan
    obtain ⟨l,rfl⟩ : ∃ l, fuel = l+2 := ⟨fuel-2,by omega⟩
    obtain ⟨v,cs,child,ty,item⟩ := componentRun raw
    have edge := atSite.component
    have site := replaySite seen
    have read := (edge.replayRead checked selected frame child site).1
    obtain ⟨_,lay⟩ := siteLayout site read
    obtain ⟨term,ok⟩ := (ih (mark := m) (k := l) edge child
      ((BodyRecords.bodyInterval trace).trans later) lay seen (by omega)).2
    rw [ty] at read lay
    obtain ⟨ts,σ,rfl,mapped,index,field⟩ := projectionLayout lay item
    rw [trace.resultEq] at layout
    cases field.symm.trans layout
    rcases skip with plain | rfl
    · exact componentValue (cx := {c with met := m}) plain read mapped index ok
    let cx := {c with met := some (c.unit,s.lo,s.hi)}
    change cx.tyAtRec cx.unit x.sp = some (.tuple cs) at read
    change cs.mapM cx.lay = .ok ts at mapped
    change trAt (l+1) Φ Γ cx _ x = .ok term at ok
    have marked : (cx.met != some (cx.unit,s.lo,s.hi)) = false := by simp [cx]
    obtain ⟨t,proj⟩ := fieldAt index term
    refine ⟨t,?_⟩
    change tr (l+2) Φ Γ cx _ = _
    rw [tr.eq_def]
    simp only [marked,Bool.false_eq_true,↓reduceIte,Cx.checkTy,read,Bind.bind,
      Except.bind,Pure.pure,Except.pure,mapped,ok,proj]
    split <;> rfl

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
