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

/-- A computed projection chain may alternate named and positional
fields. The outer receiver's conversion is excluded by its nominal
type. At interior steps keep the unconverted case explicit. -/
inductive ReplayOperand (b : St) (c : Cx) : SExpr → Prop where
  | direct {e} (seen : BodyRecords.DirectOperand b e) : ReplayOperand b c e
  | stored {e} {f : Ident} {s} (base : ReplayOperand b c e) (plain : c.wantAtRec c.unit e.sp = none)
      (absent : c.resAtRec c.unit f.span = none) : ReplayOperand b c (.mk (.field e f) s)
  | component {e idx pos s} (base : ReplayOperand b c e) (plain : c.wantAtRec c.unit e.sp = none) :
      ReplayOperand b c (.mk (.component e idx pos) s)

theorem ReplayOperand.regular (seen : ReplayOperand b c x) : immediate c x = false := by
  cases seen with
  | direct h => cases h <;> simp [immediate, _root_.Surface.Expr.k]
  | stored | component => simp [immediate, _root_.Surface.Expr.k]

private theorem replayExpected {q : BodyLimits.ScanCx}
    (seen : ReplayOperand b c x) (same : q.toCx = c)
    (plain : c.wantAtRec c.unit s = none)
    (passed : expected j q (n - charge q s - 1) x = .ok ())
    (close : ∀ d fuel job, BodyLimits.Failure.visit d q fuel job = .ok () →
      Scanned d c fuel job) :
    ∃ m, n = m+2 ∧ Scanned j c m (.value x) := by
  obtain ⟨_,m,rfl,paid,child⟩ := BodyRecords.expectedValueStart passed (by rw [same]; exact seen.regular)
  have free : charge q s = 0 := by rw [same]; simp [charge,plain]
  exact ⟨m+1,by omega,close _ _ _ child⟩

theorem ReplayOperand.componentScan {idx pos} (seen : ReplayOperand b c x)
    (plain : c.wantAtRec c.unit s = none)
    (scan : Scanned j c n (.value (.mk (.component x idx pos) s))) :
    ∃ m, n = m+2 ∧ Scanned (j-1) c m (.value x) := by
  obtain ⟨q,same,ok,close⟩ := BodyRecords.openScan scan
  cases j with
  | zero => contradiction
  | succ j =>
    obtain ⟨_,_,rest⟩ := splitRun ok
    obtain ⟨_,_,passed⟩ := splitRun rest
    exact replayExpected seen same plain passed close

theorem ReplayOperand.storedScan (seen : ReplayOperand b c x)
    (plain : c.wantAtRec c.unit s = none) (stored : c.resAtRec c.unit f.span = none)
    (scan : Scanned j c n (.value (.mk (.field x f) s))) :
    ∃ m, n = m+2 ∧ Scanned (j-1) c m (.value x) := by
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
    have empty : BodyLimits.resolved q f.span = none := by rw [same]; exact stored
    rw [empty] at read
    cases read; cases ret
    exact replayExpected seen same plain child close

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
    obtain ⟨k,rfl,seen⟩ := base.componentScan plain scan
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
    (free : c.wantAtRec c.unit x.sp = none) (stored : c.resAtRec c.unit f.span = none)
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
    obtain ⟨k,rfl,seen⟩ := base.storedScan plain stored scan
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
  | stored base free absent ih => exact base.storedReady free absent ih selected frame scans history

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
