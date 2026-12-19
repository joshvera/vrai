import Pipeline.Surface.Tr.Whole.Records.BodyExprConstantReplay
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

/-- A conditional checks its guard against Bool and can pass the
nominal receiver type to a sibling. Neither check admits a distinct
source type or changes the checked value. -/
inductive ReplayHint : Option Check.Ty → Prop where
  | free : ReplayHint none
  | guard : ReplayHint (some .bool)
  | owner {id} : ReplayHint (some (.def_ id))

/-- Named projections have nominal bases, so their checks exclude a
conversion. The checker state changes on entry to an empty block,
while the translator keeps its lexical context. -/
inductive ReplayOperand : St → Cx → SExpr → Prop where
  | negative {b c value p s} : ReplayOperand b c (.mk (.unary .neg (.mk (.int value) p)) s)
  | integer {b c value s} : ReplayOperand b c (.mk (.int value) s)
  | boolean {b c val s} : ReplayOperand b c (.mk (.bool val) s)
  | suffix {b c text s} : ReplayOperand b c (.mk (.bitVec text) s)
  | negated {b c e s} (operand : ReplayOperand b c e) : ReplayOperand b c (.mk (.unary .not e) s)
  | direct {b c e} (seen : BodyRecords.DirectOperand b e) : ReplayOperand b c e
  | stored {b c e} {f : Ident} {s} (base : ReplayOperand b c e)
      (absent : c.resAtRec c.unit f.span = none) : ReplayOperand b c (.mk (.field e f) s)
  | component {b c e idx pos s} (base : ReplayOperand b c e) :
      ReplayOperand b c (.mk (.component e idx pos) s)
  | block {b c u e p s} (enter : Check.enter.run b = .ok ((),u))
      (tail : ReplayOperand u c e) : ReplayOperand b c (.mk (.block (.mk [] e p)) s)
  | conditional {b c test tail p other s}
      (stop : FinalElse other)
      (plain : ifElse other ≠ other → c.wantAtRec c.unit other.sp = none)
      (hints : ∀ {d w u hint r}, ReplayHint w →
        IfFirst d b w test (.mk [] tail p) other u hint r →
        ReplayHint hint ∧ ReplayHint (some (inferred hint r)))
      (guard : ∀ {d w a hint}, IfPrefix d b w test (.mk [] tail p) other a hint →
        ReplayOperand a c test)
      (branch : ∀ {d w u hint r a}, IfFirst d b w test (.mk [] tail p) other u hint r →
        Check.enter.run u = .ok ((),a) → ReplayOperand a c tail)
      (fallback : ∀ {d w u hint r a t v}, IfFirst d b w test (.mk [] tail p) other u hint r →
        ElsePosition d b w (.mk [] tail p) other u hint r a t v → ReplayOperand a c (ifElse other)) :
      ReplayOperand b c (.mk (.if_ test (.mk [] tail p) (some other)) s)
  | tuple {b c xs s}
      (children : ∀ {d u e m budget}, Element d b xs (tupleWants xs none) budget u e none m →
        ReplayOperand u c e) : ReplayOperand b c (.mk (.tuple xs) s)

/-- A successful expected-type scan can skip a value only for a
recorded bitvector. The fast path checks the site too, so we can use
the committed read before descending to the value scan. -/
theorem ReplayOperand.regular {q : BodyLimits.ScanCx}
    (read : BodyLimits.site c x.sp = .ok () →
      ∀ sg w, c.tyAtRec c.unit x.sp ≠ some (.bv sg w))
    (same : q.toCx = c) (passed : expected j q n x = .ok ()) :
    immediate q x = false := by
  cases n with
  | zero =>
    obtain ⟨_,bad⟩ := BodyLimits.Failure.expectedZero (d := j) (c := q) (e := x)
    rw [bad] at passed
    contradiction
  | succ n =>
    cases h : immediate q x with
    | false => rfl
    | true =>
      rw [BodyLimits.Failure.expectedSucc,h,ite_eq_left rfl] at passed
      unfold BodyLimits.immediateCheck at passed
      obtain ⟨⟨⟩,site,_⟩ := splitRun passed
      rw [same] at site h
      rw [immediate,BodyLimits.typed] at h
      split at h <;> first | contradiction | exact (read site _ _ (by assumption)).elim

/-- The retry scanner enters the block at the paid budget and
visits its tail one step later. Neither scope has a fixed root depth. -/
theorem replayBlockScan {p}
    (scan : Scanned j c n (.value (.mk (.block (.mk [] x p)) s))) :
    ∃ m, n - charge c s = m+2 ∧ Scanned (j-2) c m (.value x) := by
  obtain ⟨q,same,ok,close⟩ := BodyRecords.openScan scan
  cases j with
  | zero => contradiction
  | succ j =>
    obtain ⟨_,_,rest⟩ := splitRun ok
    obtain ⟨_,_,passed⟩ := splitRun rest
    change BodyLimits.Failure.visit j q (n - charge q s - 1)
      (.block false (.mk [] x p)) = .ok () at passed
    cases j with
    | zero => contradiction
    | succ j =>
      obtain ⟨m,paid⟩ := Nat.exists_eq_succ_of_ne_zero
        (show n - charge q s - 1 ≠ 0 by intro h; rw [h] at passed; contradiction)
      rw [paid] at passed
      rw [same] at paid
      exact ⟨m,by omega,close j m (.value x) passed⟩

open BodyLayout (CollectionLiteral)

/-- Count list steps from the checked position, so duplicated source
values do not conflate the fuel of two different tuple elements. -/
theorem Element.retryIndex {xs ws t m} (pos : Element i b xs ws n a x t m) :
    ∃ idx, xs[idx]? = some x ∧ m = n-1-idx := by
  induction pos with
  | here => exact ⟨0,rfl,by simp⟩
  | later _ _ ih =>
    obtain ⟨idx,hit,eq⟩ := ih
    exact ⟨idx+1,by simpa using hit,by omega⟩

/-- The tuple scanner pays the outer conversion even when the current
translation marker already covers it. Retain its own budget on descent. -/
theorem replayTupleScan {xs}
    (scan : Scanned j c n (.value (.mk (.tuple xs) s))) :
    xs.length < n - charge c s - 1 ∧
    ∀ {d b ws u e w m}, Element d b xs ws (n - charge c s - 1) u e w m →
      Scanned (j-1) c m (.value e) := by
  obtain ⟨q,rfl,ok,close⟩ := BodyRecords.openScan scan
  cases j with
  | zero => contradiction
  | succ j =>
    let items := CollectionLiteral.values .tuple xs
    refine ⟨Nat.lt_of_not_ge fun h =>
      (CollectionLiteral.Issue.spent (a := items) h).rejects (d := j) ok,?_⟩
    intro d b ws u e w m pos
    obtain ⟨idx,hit,rfl⟩ := pos.retryIndex
    have row : (e,idx) ∈ xs.zipIdx := List.mem_zipIdx_iff_getElem?.mpr hit
    exact close _ _ _ ((CollectionLiteral.Entry.item (shape := .tuple) row).passes (d := j) ok)

private theorem replayExpected {q : BodyLimits.ScanCx}
    (read : BodyLimits.site c x.sp = .ok () →
      ∀ sg w, c.tyAtRec c.unit x.sp ≠ some (.bv sg w)) (same : q.toCx = c)
    (passed : expected j q (n - charge q s - 1) x = .ok ())
    (close : ∀ d fuel job, BodyLimits.Failure.visit d q fuel job = .ok () →
      Scanned d c fuel job) :
    ∃ m, n - charge c s = m+2 ∧ Scanned j c m (.value x) := by
  obtain ⟨_,m,rfl,paid,child⟩ :=
    BodyRecords.expectedValueStart passed (ReplayOperand.regular read same passed)
  rw [same] at paid
  exact ⟨m+1,by omega,close _ _ _ child⟩

theorem ReplayOperand.componentScan {idx pos}
    (read : BodyLimits.site c x.sp = .ok () →
      ∀ sg w, c.tyAtRec c.unit x.sp ≠ some (.bv sg w))
    (scan : Scanned j c n (.value (.mk (.component x idx pos) s))) :
    ∃ m, n - charge c s = m+2 ∧ Scanned (j-1) c m (.value x) := by
  obtain ⟨q,same,ok,close⟩ := BodyRecords.openScan scan
  cases j with
  | zero => contradiction
  | succ j =>
    obtain ⟨_,_,rest⟩ := splitRun ok
    obtain ⟨_,_,passed⟩ := splitRun rest
    exact replayExpected read same passed close

theorem ReplayOperand.storedScan
    (read : BodyLimits.site c x.sp = .ok () →
      ∀ sg w, c.tyAtRec c.unit x.sp ≠ some (.bv sg w))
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
    obtain ⟨r,hit,ret⟩ := splitRun dispatch
    change BodyLimits.resolution q f.span = .ok r at hit
    rw [BodyLayout.PathVisit.resolutionRun] at hit
    split at hit
    · contradiction
    rename_i clean
    refine ⟨?_,?_⟩
    · rw [same] at clean; exact Bool.eq_false_iff.mpr clean
    have empty : BodyLimits.resolved q f.span = none := by rw [same]; exact stored
    rw [empty] at hit
    cases hit; cases ret
    exact replayExpected read same child close

theorem ReplayHint.exactType {t u : Check.Ty} (hint : ReplayHint (some t))
    (ok : Check.compatible u t = true) : u = t := by
  rw [Check.compatible.eq_def] at ok
  split at ok
  · exact eq_of_beq (by assumption)
  · cases hint <;> cases u <;> contradiction

theorem ReplayHint.result {w v z} (hint : ReplayHint w)
    (trace : Trace i b x w v z y a) : y = v := by
  rw [trace.resultEq]
  cases w with
  | none => rfl
  | some t =>
    change Check.coerce v t = v
    have ty := hint.exactType (trace.accepts t rfl)
    have skip : Check.needsCoerce v.ty t = false := by
      rw [ty,Check.needsCoerce.eq_def]
      simp
    simp [Check.coerce,skip]

theorem ReplayHint.recorded {w t} (hint : ReplayHint w)
    (run : (Check.exprAt i x w).run b = .ok (y,a))
    (ok : Check.compatible t y.ty = true) (free : w = none → t = y.ty) : t = y.ty := by
  cases w with
  | none => exact free rfl
  | some u =>
    obtain ⟨_,_,_,_,trace⟩ := traceExpr run
    have ty : y.ty = u := by rw [hint.result trace]; exact hint.exactType (trace.accepts u rfl)
    rw [ty] at ok ⊢
    exact hint.exactType ok

/-- Recover the exact source at the committed root, including a guard
or nominal sibling. Keep its resolution protection for a nested path. -/
theorem Enclosed.replayRead {g model w}
    (atSite : Enclosed rs c i b x w) (hint : ReplayHint w)
    (checked : Check.checkModel g model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs) (frame : Frame st b Γ c)
    (run : (Check.exprAt i x w).run b = .ok (y,a))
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
  obtain ⟨t,read,compat,exactTy⟩ := BodyStmt.TypeWrite.agreement run frame.recording keep
  have source : c.tyAtRec c.unit x.sp = some y.ty := (hint.recorded run compat exactTy) ▸ read
  refine ⟨source,fun dst hit => ?_,fun plain => ?_⟩
  · exact saved.conversion history selected state caller key site (by rw [Cx.checkTy,source]; rfl) hit
  · rw [state,key]
    exact saved.noShadow plain

/-- Pay for a conversion only on re-entry at a different marker.
The scanner reserves that step even when two equal spans share a
marker, so the raw translation may have one spare step. -/
theorem Enclosed.replayValue {g model w kind} {mark : Option (Nat × Nat × Nat)}
    (atSite : Enclosed rs c i b (.mk kind s) w) (hint : ReplayHint w)
    (checked : Check.checkModel g model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs) (frame : Frame st b Γ c)
    (run : (Check.exprAt i (.mk kind s) w).run b = .ok (y,a))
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
    obtain ⟨source,pair,_⟩ := atSite.replayRead hint checked selected frame run site
    have lay := (compatibleLayout (pair dst hit).compatible).symm.trans layout
    have parts : BodyRecords.PartsAt {c with met := mark} 64 y.ty dst ρ :=
      BodyRecords.PartsAt.ofSite (c := {c with met := mark}) (s := s) site source hit lay
    refine parts.convert source hit lay (bne_iff_ne.mpr same) ?_
    exact raw _ p (by simp [charge,hit]; omega) (.inr rfl)

open BodyHistory.Pass (ResFrame)

/-- A local path and a derived-field miss both finish their body
with noteRes. The post-body recording protects the same owner. -/
theorem Enclosed.replayName {g model w d v z u sp r}
    (atSite : Enclosed rs c (d+2) b x w) (hint : ReplayHint w)
    (checked : Check.checkModel g model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs) (frame : Frame st b Γ c)
    (facts : VisitFacts b st c.unit)
    (trace : Trace d b x w v z y a)
    (later : BodyHistory.Pass.During z st)
    (site : BodyLimits.site c x.sp = .ok ())
    (note : (Check.noteRes sp r).run u = .ok ((),z))
    (clean : ScanTrace.CleanName c sp) :
    c.resAtRec c.unit sp = some r := by
  obtain ⟨_,_,_,run⟩ := trace.continuation
  obtain ⟨_,_,free⟩ := atSite.replayRead hint checked selected frame run site
  have value : BodyLayout.ValueRun d b x w a := ⟨_,.inl run⟩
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
  ∀ {i y a ρ j n k mark w}, ReplayHint w → Enclosed rs c i b x w →
    (Check.exprAt i x w).run b = .ok (y,a) → BodyHistory.Pass.During a st →
    Front.lay c.st Front.layDepth y.ty = some ρ → Scanned j c n (.value x) → n ≤ k →
    Ready k Φ Γ {c with met := mark} x ρ

/-- On a non-bitvector result the expected-type wrapper spends a
step before translating the child. Recover the source from the
committed occurrence even when the retry changes the signature. -/
theorem ProjectionReplay.atExpected {g model w} {mark : Option (Nat × Nat × Nat)}
    (replay : ProjectionReplay rs b c Γ Φ x) (hint : ReplayHint w)
    (checked : Check.checkModel g model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs) (frame : Frame st b Γ c)
    (edge : Enclosed rs c i b x w)
    (run : (Check.exprAt i x w).run b = .ok (y,a))
    (later : BodyHistory.Pass.During a st)
    (noBits : ∀ sg width, y.ty ≠ .bv sg width)
    (layout : Front.lay c.st Front.layDepth y.ty = some ρ)
    (scan : BodyLimits.AtTypeScan j c n x) (room : n ≤ k) :
    ∃ t, trAt k Φ Γ {c with met := mark} ρ x = .ok t := by
  obtain ⟨q,same,job,atType,_⟩ := BodyRecords.contextOf c
  have passed := (atType _ _ _).mpr scan
  have regular := ReplayOperand.regular (fun site sg width => by
    rw [(edge.replayRead hint checked selected frame run site).1]
    exact fun eq => noBits sg width (Option.some.inj eq)) same passed
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (ScanTrace.atTypeRoom scan))
  rw [BodyLimits.Failure.expectedSucc,regular] at passed
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  exact (replay (mark := mark) (k := l) hint edge run later layout
    ((job _ _ _).mp passed) (by omega)).2

/-- Replay the actual Bool check, including its expected-type step.
The first guard may begin after an inference seed. -/
theorem ProjectionReplay.guard {g model yes other} {mark : Option (Nat × Nat × Nat)}
    (replay : ProjectionReplay rs b c Γ Φ x)
    (checked : Check.checkModel g model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs) (frame : Frame st b Γ c)
    (edge : Enclosed rs c i b x (some .bool))
    (run : (Check.exprAt i x (some .bool)).run b = .ok (y,a))
    (later : BodyHistory.Pass.During a st)
    (scan : IfScan j c n x yes other) (room : n ≤ k) :
    ∃ t, trAt k Φ Γ {c with met := mark} .bool x = .ok t := by
  obtain ⟨_,_,_,_,trace⟩ := traceExpr run
  have ty : y.ty = .bool := by
    rw [ReplayHint.guard.result trace]
    exact ReplayHint.guard.exactType (trace.accepts _ rfl)
  exact replay.atExpected .guard checked selected frame edge run later
    (by intros; rw [ty]; simp) trace.boolLayout scan.guard room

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
    intro i y a ρ j n k mark w hint atSite run later layout scan room
    apply readyOfValue (by simp [_root_.Surface.Expr.k])
    apply atSite.replayValue hint checked selected frame run layout scan room
    intro m fuel enough skip
    obtain ⟨d,r,z,rfl,trace⟩ := traceExpr run
    have raw := trace.body
    cases d with
    | zero => rw [Check.exprBodyAt] at raw; contradiction
    | succ d =>
      obtain ⟨v,σ,name,lay,bound⟩ := frame.selfPresent (Δ := Γ) raw (fun _ _ h => h)
      rw [frame.finalState,hint.result trace] at layout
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
    intro i y a ρ j n k mark w hint atSite run later layout scan room
    apply readyOfValue (by simp [_root_.Surface.Expr.k])
    apply atSite.replayValue hint checked selected frame run layout scan room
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
    have res := atSite.replayName hint checked selected frame facts trace
      ((BodyRecords.bodyInterval trace).trans later) site step.2 clean
    obtain ⟨l,rfl⟩ : ∃ l, fuel = l+2 := ⟨fuel-2,by omega⟩
    obtain ⟨v,σ,read,lay,bound⟩ := frame.scope.visible _ _ _ hit
    rw [hint.result trace] at layout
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

theorem replaySite (scan : Scanned j c n (.value x)) :
    BodyLimits.site c x.sp = .ok () := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (BodyRecords.valueRoom scan).1)
  obtain ⟨q,eq,ok,_⟩ := BodyRecords.openScan scan
  rw [← eq]
  exact (BodyLimits.Failure.valueSite ok).1

theorem ReplayOperand.componentProjection {g model idx pos}
    (ih : ProjectionReplay rs b c Γ Φ x)
    (checked : Check.checkModel g model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs) (frame : Frame st b Γ c) :
    ProjectionReplay rs b c Γ Φ (.mk (.component x idx pos) s) := by
  intro i y a ρ j n k mark w hint atSite run later layout scan room
  apply readyOfValue (by simp [_root_.Surface.Expr.k])
  apply atSite.replayValue hint checked selected frame run layout scan room
  intro m fuel enough skip
  obtain ⟨d,r,z,rfl,trace⟩ := traceExpr run
  have raw := trace.body
  cases d with
  | zero => rw [Check.exprBodyAt] at raw; contradiction
  | succ d =>
    obtain ⟨v,cs,child,ty,item⟩ := componentRun raw
    have edge := atSite.component
    obtain ⟨k',cost,seen⟩ := componentScan (fun site sg w => by
      rw [(edge.replayRead .free checked selected frame child site).1,ty]
      simp) scan
    obtain ⟨l,rfl⟩ : ∃ l, fuel = l+2 := ⟨fuel-2,by omega⟩
    have site := replaySite seen
    have read := (edge.replayRead .free checked selected frame child site).1
    obtain ⟨_,lay⟩ := siteLayout site read
    obtain ⟨term,ok⟩ := (ih (mark := m) (k := l) .free edge child
      ((BodyRecords.bodyInterval trace).trans later) lay seen (by omega)).2
    rw [ty] at read lay
    obtain ⟨ts,σ,rfl,mapped,index,field⟩ := projectionLayout lay item
    rw [hint.result trace] at layout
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

/-- The stored-field branch reads the record layout in declaration
order before selecting a projection. -/
def storedTypes (c : Cx) (x : SExpr) : E (List Ty) := do
  let fs ← c.structFields (← c.checkTy x.sp)
  fs.mapM (c.lay ·.ty)

/-- Recover the checked base and the exact projection performed by
translation. The same evidence serves forward replay and inversion
of a successful translation, including a singleton record. -/
theorem Enclosed.storedReplay {g model w}
    (atSite : Enclosed rs c i b (.mk (.field x f) s) w) (hint : ReplayHint w)
    (stored : c.resAtRec c.unit f.span = none)
    (checked : Check.checkModel g model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs) (frame : Frame st b Γ c)
    (facts : VisitFacts b st c.unit)
    (run : (Check.exprAt i (.mk (.field x f) s) w).run b = .ok (y,a))
    (later : BodyHistory.Pass.During a st)
    (scan : Scanned j c n (.value (.mk (.field x f) s))) :
    ∃ d v z owner m ts idx σ,
      Enclosed rs c d b x none ∧ (Check.exprAt d x none).run b = .ok (v,z) ∧
      v.ty = .def_ owner ∧ BodyHistory.Pass.During z st ∧
      n - charge c s = m+2 ∧ Scanned (j-1) c m (.value x) ∧
      Front.lay c.st Front.layDepth v.ty = some (Front.tupTy ts) ∧
      storedTypes c x = .ok ts ∧ ts[idx]? = some σ ∧ Front.lay c.st Front.layDepth y.ty = some σ ∧
      ∀ (Φ : FnTyEnv) (mark : Option (Nat × Nat × Nat)) (l : Nat),
        (c.wantAtRec c.unit s = none ∨ mark = some (c.unit,s.lo,s.hi)) →
        let cx := {c with met := mark}
        tr (l+2) Φ Γ cx (.mk (.field x f) s) =
          (trAt (l+1) Φ Γ cx (Front.tupTy ts) x >>= Tm.field ts idx) := by
  obtain ⟨d,r,z,rfl,trace⟩ := traceExpr run
  have raw := trace.body
  cases d with
  | zero => rw [Check.exprBodyAt] at raw; contradiction
  | succ d =>
    obtain ⟨v,u,owner,fs,child,ty,kind,finish⟩ := fieldRun raw
    have edge := atSite.field
    obtain ⟨clean,k',cost,seen⟩ := ReplayOperand.storedScan (fun site sg w => by
      rw [(edge.replayRead .free checked selected frame child site).1,ty]
      simp) stored scan
    have tail := (BodyRecords.bodyInterval trace).trans later
    cases finish with
    | derived _ _ note =>
      have hit := atSite.replayName hint checked selected frame facts trace tail (replaySite scan) note clean
      rw [stored] at hit
      contradiction
    | stored hit result last =>
      subst u
      have global := facts.toGlobalCtors.later (((BodyHistory.Pass.step d).exprAt _ _).tables child)
      have rows : UnlistedRows z st (.def_ owner) := fun id _ _ bound => tail.toTables.rows id bound
      obtain ⟨_,decl⟩ := (global.retains rows).declaration kind (by intro bad; contradiction)
      obtain ⟨history⟩ := BodyHistory.checkedHistory checked
      have visible : c.st.opaqueTys.contains owner = false := by
        rw [frame.finalState,BodyHistory.Pass.noOpaque history]; rfl
      rw [← frame.finalState] at decl
      have site := replaySite seen
      have read := (edge.replayRead .free checked selected frame child site).1
      obtain ⟨_,lay⟩ := siteLayout site read
      rw [ty] at read lay
      obtain ⟨ts,σ,idx,rfl,mapped,index,item,field⟩ := storedLayout visible decl lay hit
      rw [← result] at field
      refine ⟨d,v,z,owner,k',ts,idx,σ,edge,child,ty,tail,cost,seen,by rw [ty]; exact lay,
        ?_,item,by rw [hint.result trace]; exact field,?_⟩
      · simp only [storedTypes,Cx.checkTy,read,Cx.structFields,decl,Bind.bind,Except.bind,
          Pure.pure,Except.pure,mapped]
      intro Φ m l skip
      let cx := {c with met := m}
      have check : cx.checkTy x.sp = .ok (.def_ owner) := by
        change cx.tyAtRec cx.unit x.sp = _ at read
        rw [Cx.checkTy,read]; rfl
      have safe : readsHandler cx (.def_ owner) = .ok () := by
        change cx.st.opaqueTys.contains owner = false at visible
        simp only [readsHandler,visible,Bool.false_eq_true,↓reduceIte]; rfl
      have fields : cx.structFields (.def_ owner) = .ok fs := by
        change cx.st.types[owner]? = _ at decl
        rw [Cx.structFields,decl]; rfl
      change fs.mapM (cx.lay ·.ty) = .ok ts at mapped
      change tr (l+2) Φ Γ cx _ = _
      rw [tr.eq_def]
      rcases skip with plain | same
      · change cx.wantAtRec cx.unit s = none at plain
        simp only [plain,Bind.bind,Except.bind,check,safe,fields,mapped,index]
        rfl
      have marked : (cx.met != some (cx.unit,s.lo,s.hi)) = false := by simp [cx,same]
      simp only [marked,Bool.false_eq_true,↓reduceIte,Bind.bind,Except.bind,check,safe,
        fields,mapped,index]
      split <;> rfl

theorem ReplayOperand.storedProjection {g model}
    (stored : c.resAtRec c.unit f.span = none)
    (ih : ProjectionReplay rs b c Γ Φ x)
    (checked : Check.checkModel g model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs) (frame : Frame st b Γ c)
    (facts : VisitFacts b st c.unit) :
    ProjectionReplay rs b c Γ Φ (.mk (.field x f) s) := by
  intro i y a ρ j n k mark w hint atSite run later layout scan room
  apply readyOfValue (by simp [_root_.Surface.Expr.k])
  apply atSite.replayValue hint checked selected frame run layout scan room
  intro m fuel enough skip
  obtain ⟨_,_,_,_,_,ts,idx,_,edge,child,_,tail,cost,seen,lay,_,item,field,project⟩ :=
    atSite.storedReplay hint stored checked selected frame facts run later scan
  obtain ⟨l,rfl⟩ : ∃ l, fuel = l+2 := ⟨fuel-2,by omega⟩
  obtain ⟨term,ok⟩ := (ih (mark := m) (k := l) .free edge child tail lay seen (by omega)).2
  cases field.symm.trans layout
  obtain ⟨t,proj⟩ := fieldAt item term
  refine ⟨t,?_⟩
  rw [project Φ m l skip,ok]
  exact proj

theorem Enclosed.bindingPlain {g model}
    (atSite : Enclosed rs c i b x none)
    (checked : Check.checkModel g model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs) (frame : Frame st b Γ c)
    (run : (Check.exprAt i x none).run b = .ok (y,a))
    (safe : ¬ BodyRecords.ConversionSource y.ty) (scan : Scanned j c n (.value x)) :
    c.wantAtRec c.unit x.sp = none := by
  cases hit : c.wantAtRec c.unit x.sp with
  | none => rfl
  | some dst =>
    have pair := (atSite.replayRead .free checked selected frame run (replaySite scan)).2.1 dst hit
    exact (safe pair.source).elim

/-- Even below a converted tuple, a named field's receiver has
a nominal type, so its own address needs no conversion step. -/
theorem Enclosed.nominalPlain {g model id}
    (atSite : Enclosed rs c i b x none)
    (checked : Check.checkModel g model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs) (frame : Frame st b Γ c)
    (run : (Check.exprAt i x none).run b = .ok (y,a))
    (ty : y.ty = .def_ id) (scan : Scanned j c n (.value x)) :
    c.wantAtRec c.unit x.sp = none := by
  apply atSite.bindingPlain checked selected frame run _ scan
  rw [ty]
  exact BodyRecords.nominalSource

/-- A block without statements still enters and leaves a checker
scope. Replay its tail at that entry and transport the later writes
through the leave and the enclosing expression's own recording. -/
theorem ReplayOperand.blockProjection {g model p u}
    (enter : Check.enter.run b = .ok ((),u))
    (ih : ProjectionReplay rs u c Γ Φ x)
    (checked : Check.checkModel g model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs) (frame : Frame st b Γ c) :
    ProjectionReplay rs b c Γ Φ (.mk (.block (.mk [] x p)) s) := by
  intro i y a ρ j n k mark w hint atSite run later layout scan room
  apply readyOfValue (by simp [_root_.Surface.Expr.k])
  apply atSite.replayValue hint checked selected frame run layout scan room
  intro m fuel enough skip
  obtain ⟨d,r,z,rfl,trace⟩ := traceExpr run
  have raw := trace.body
  cases d with
  | zero => rw [Check.exprBodyAt] at raw; contradiction
  | succ d =>
    obtain ⟨h,_,mid,rfl,start,child,leave⟩ := emptyBlockRun raw
    rw [enter] at start
    cases start
    have edge := atSite.anchored.blockChild enter (.tailValue (n := n))
    obtain ⟨k',cost,seen⟩ := replayBlockScan scan
    obtain ⟨l,rfl⟩ : ∃ l, fuel = l+2 := ⟨fuel-2,by omega⟩
    have post := ((BodyHistory.Pass.Safe.leave.progress (b := true) leave).during).trans
      ((BodyRecords.bodyInterval trace).trans later)
    rw [hint.result trace] at layout
    obtain ⟨term,ok⟩ := (ih (mark := m) (k := l) hint edge child post layout seen (by omega)).1
    refine ⟨term,?_⟩
    rcases skip with plain | rfl
    · exact BodyStmt.valueBlock p s plain (BodyStmt.valueNil ok)
    have marked : (some (c.unit,s.lo,s.hi) != some (c.unit,s.lo,s.hi)) = false := by simp
    rw [tr.eq_def]
    simp only [marked,Bool.false_eq_true,↓reduceIte]
    split <;> exact BodyStmt.valueNil ok

/-- Translate an unhinted tuple in order. The tail runs after the
head check, and the head recording survives the tail's interval. -/
theorem Items.replayTuple {d xs vs ts z depth} {mark : Option (Nat × Nat × Nat)}
    (items : Items d b xs (tupleWants xs none) z vs)
    (frame : Frame st b Γ c) (facts : VisitFacts b st c.unit)
    (later : BodyHistory.Pass.During z st)
    (room : xs.length < n) (fits : n ≤ k)
    (children : ∀ {u e m}, Element d b xs (tupleWants xs none) n u e none m →
      Frame st u Γ c → VisitFacts u st c.unit →
      Enclosed rs c d u e none ∧ Scanned j c m (.value e) ∧ ProjectionReplay rs u c Γ Φ e)
    (le : depth ≤ Front.layDepth)
    (layout : Front.layAll c.st depth (vs.map (·.ty)) = some ts) :
    ∃ terms, trList k Φ Γ {c with met := mark} xs = .ok terms ∧ terms.map (·.ty) = ts := by
  generalize hints : tupleWants xs none = ws at items
  induction items generalizing n k depth ts with
  | nil =>
    cases k with
    | zero => omega
    | succ =>
      cases depth with
      | zero => contradiction
      | succ => cases layout; exact ⟨[],by rw [trList]; rfl,rfl⟩
  | @cons b e w v a xs ws z vs run rest ih =>
    change none :: tupleWants xs none = _ at hints
    obtain ⟨rfl,rfl⟩ := List.cons.inj hints
    obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    cases depth with
    | zero => contradiction
    | succ depth =>
      simp only [List.map_cons] at layout
      obtain ⟨σ,_,head,tail,rfl⟩ := layoutCons layout
      obtain ⟨edge,seen,replay⟩ := children .here frame facts
      obtain ⟨t,term⟩ := (replay (mark := mark) (k := q) .free edge run
        (rest.interval.toDuring.trans later) (layoutMore (Nat.le_of_succ_le le) head) seen (by omega)).1
      have step := ((BodyHistory.Pass.step d).exprAt _ _).progress (b := true) run
      obtain ⟨terms,more,types⟩ := ih (frame.transport (exprPreserves run)) (facts.advance step) later
        (Nat.lt_of_succ_lt_succ room) (Nat.le_of_succ_le_succ fits)
        (fun pos => children (.later run pos)) (Nat.le_of_succ_le le) tail rfl
      refine ⟨⟨σ,t⟩ :: terms,?_,by simp only [List.map_cons,types]⟩
      rw [trList,term,more]
      rfl

/-- Rebuild a tuple under the retry signature, including when its
outer projection installed a conversion marker. -/
theorem ReplayOperand.tupleProjection {g model xs}
    (ih : ∀ {d u e m budget}, Element d b xs (tupleWants xs none) budget u e none m →
      Frame st u Γ c → VisitFacts u st c.unit → ProjectionReplay rs u c Γ Φ e)
    (checked : Check.checkModel g model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs)
    (frame : Frame st b Γ c) (facts : VisitFacts b st c.unit) :
    ProjectionReplay rs b c Γ Φ (.mk (.tuple xs) s) := by
  intro i y a ρ j n k mark w hint atSite run later layout scan room
  apply readyOfValue (by simp [_root_.Surface.Expr.k])
  apply atSite.replayValue hint checked selected frame run layout scan room
  intro m fuel enough skip
  obtain ⟨d,r,z,rfl,trace⟩ := traceExpr run
  have raw := trace.body
  cases d with
  | zero => rw [Check.exprBodyAt] at raw; contradiction
  | succ d =>
    obtain ⟨vs,items,ty⟩ := tupleRun raw
    have free : w = none := by
      cases w with
      | none => rfl
      | some t =>
        have eq := hint.exactType (trace.accepts t rfl)
        rw [ty] at eq
        cases hint <;> contradiction
    subst w
    rw [hint.result trace] at layout
    change Front.lay c.st Front.layDepth r.ty = some ρ at layout
    rw [ty] at layout
    obtain ⟨ts,lay,rfl⟩ := tupleLayout layout
    obtain ⟨fits,seen⟩ := replayTupleScan scan
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show fuel ≠ 0 by omega)
    obtain ⟨terms,translated,types⟩ := items.replayTuple (k := l) (mark := m)
      (rs := rs) (j := j-1) (Φ := Φ) frame facts ((BodyRecords.bodyInterval trace).trans later)
      fits (by omega) (fun pos fr ctx => ⟨atSite.item pos,seen pos,ih pos fr ctx⟩)
      (Nat.sub_le _ _) lay
    subst ts
    rcases skip with plain | rfl
    · have no : ({c with met := m} : Cx).wantAtRec c.unit s = none := plain
      rw [tr]
      simp only [no,translated]
      exact ⟨_,rfl⟩
    have marked : (some (c.unit,s.lo,s.hi) != some (c.unit,s.lo,s.hi)) = false := by simp
    rw [tr.eq_def]
    simp only [marked,Bool.false_eq_true,↓reduceIte,translated]
    split <;> exact ⟨_,rfl⟩

/-- No successful conversion write starts at Bool or a fixed-width
type. Use the source of this occurrence, including a keyed recording. -/
theorem Enclosed.scalarPlain {g model w}
    (edge : Enclosed rs c i b x w) (hint : ReplayHint w)
    (checked : Check.checkModel g model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs) (frame : Frame st b Γ c)
    (run : (Check.exprAt i x w).run b = .ok (y,a))
    (scalar : y.ty = .bool ∨ ∃ sg w, y.ty = .bv sg w)
    (scan : Scanned j c n (.value x)) :
    c.wantAtRec c.unit x.sp = none ∧ c.tyAtRec c.unit x.sp = some y.ty := by
  obtain ⟨read,pairs,_⟩ := edge.replayRead hint checked selected frame run (replaySite scan)
  refine ⟨?_,read⟩
  cases hit : c.wantAtRec c.unit x.sp with
  | none => rfl
  | some dst =>
    have source := (pairs dst hit).source
    rcases scalar with eq | ⟨_,_,eq⟩ <;> rw [eq] at source <;>
      rcases source with bad | ⟨t,bad⟩ <;> try contradiction
    all_goals
      rw [Check.needsCoerce.eq_def] at bad
      split at bad <;> first | contradiction | (cases t <;> contradiction)

theorem ReplayOperand.booleanProjection {g model val}
    (checked : Check.checkModel g model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs) (frame : Frame st b Γ c) :
    ProjectionReplay rs b c Γ Φ (.mk (.bool val) s) := by
  intro i y a ρ j n k mark w hint edge run _ layout scan room
  obtain ⟨d,r,z,rfl,trace⟩ := traceExpr run
  have raw := trace.body
  rw [Check.exprBodyAt.eq_def] at raw
  cases d with
  | zero => contradiction
  | succ d =>
    change Except.ok (ε := Check.Diag) (({ ty := .bool } : V),b) = .ok (r,z) at raw
    cases raw
    have ty : y.ty = .bool := by rw [hint.result trace]
    have plain := (edge.scalarPlain hint checked selected frame run (.inl ty) scan).1
    rw [ty] at layout
    cases layout
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt
      (Nat.lt_of_lt_of_le (BodyRecords.valueRoom scan).2 room))
    exact readyOfValue (by simp [_root_.Surface.Expr.k]) ⟨_,boolValue val plain⟩

theorem ReplayOperand.suffixProjection {g model text}
    (checked : Check.checkModel g model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs) (frame : Frame st b Γ c) :
    ProjectionReplay rs b c Γ Φ (.mk (.bitVec text) s) := by
  intro i y a ρ j n k mark w hint edge run _ layout scan room
  obtain ⟨d,r,z,rfl,trace⟩ := traceExpr run
  have raw := trace.body
  cases d with
  | zero => rw [Check.exprBodyAt.eq_def] at raw; contradiction
  | succ d =>
    have ty : ∃ sg w, y.ty = .bv sg w := by rw [hint.result trace]; exact bitRun raw
    obtain ⟨plain,read⟩ := edge.scalarPlain hint checked selected frame run (.inr ty) scan
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt
      (Nat.lt_of_lt_of_le (BodyRecords.valueRoom scan).2 room))
    obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (BodyRecords.valueRoom scan).1)
    obtain ⟨q,rfl,ok,_⟩ := BodyRecords.openScan scan
    obtain ⟨_,_,rest⟩ := splitRun ok
    obtain ⟨_,_,digits⟩ := splitRun rest
    change BodyLimits.literalCheck q.toCx s (.bitVec text) = .ok () at digits
    have valid : BodyLimits.validLiteral q.toCx s (.bitVec text) = true := by
      unfold BodyLimits.literalCheck at digits
      split at digits <;> first | contradiction | assumption
    have recorded : NumericRead q.toCx s ρ := by
      unfold NumericRead
      change q.toCx.tyAtRec q.unit s = _ at read
      rw [read]
      exact layout
    rw [hint.result trace] at layout
    exact readyOfValue (by simp [_root_.Surface.Expr.k]) (suffixTerm raw layout recorded plain valid)

theorem ReplayOperand.intSource {w} (hint : ReplayHint w) {value}
    (run : (Check.exprAt i (.mk (.int value) s) w).run b = .ok (y,a)) :
    y.ty = .int := by
  obtain ⟨d,r,z,rfl,trace⟩ := traceExpr run
  have raw := trace.body
  rw [hint.result trace]
  cases d with
  | zero => rw [Check.exprBodyAt.eq_def] at raw; contradiction
  | succ d =>
    rcases intRun raw with eq | ⟨_,_,bits,bad⟩
    · exact eq
    rw [bits] at bad
    cases hint <;> cases bad

/-- With no expected width the negative literal checks its magnitude.
The retry still translates the whole literal in one step. -/
theorem ReplayOperand.negSource {w} (hint : ReplayHint w) {value p}
    (run : (Check.exprAt i (.mk (.unary .neg (.mk (.int value) p)) s) w).run b =
      .ok (y,a)) : y.ty = .int := by
  obtain ⟨d,r,z,rfl,trace⟩ := traceExpr run
  have raw := trace.body
  rw [hint.result trace]
  rw [Check.exprBodyAt.eq_def] at raw
  cases d with
  | zero => contradiction
  | succ d =>
    simp only [_root_.Surface.Expr.k] at raw
    obtain ⟨opt,u,probe,rest⟩ := BodyHistory.bindRun raw
    cases hint <;> cases probe
    all_goals
      obtain ⟨v,t,child,finish⟩ := BodyHistory.bindRun rest
      rw [intSource .free child] at finish
      cases finish
      rfl

/-- Tuple elements are checked without a hint. An unsuffixed
integer therefore keeps its Int source even with a recorded conversion. -/
theorem ReplayOperand.integerProjection {g model kind}
    (lit : Check.untypedLiteral (.mk kind s) = true)
    (checked : Check.checkModel g model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs) (frame : Frame st b Γ c) :
    ProjectionReplay rs b c Γ Φ (.mk kind s) := by
  intro i y a ρ j n k mark w hint edge run _ layout scan room
  rw [Check.untypedLiteral.eq_def] at lit
  apply readyOfValue (by
    split at lit <;> first | contradiction | (rename_i eq; cases eq; simp [_root_.Surface.Expr.k]))
  apply edge.replayValue hint checked selected frame run layout scan room
  intro m fuel enough skip
  have ty : y.ty = .int := by
    split at lit
    · rename_i eq; cases eq; exact intSource hint run
    · rename_i eq; cases eq; exact negSource hint run
    · contradiction
  rw [ty] at layout
  cases layout
  obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (BodyRecords.valueRoom scan).1)
  obtain ⟨q,eq,ok,_⟩ := BodyRecords.openScan scan
  obtain ⟨site,paid⟩ := BodyLimits.Failure.valueSite ok
  rw [eq] at site paid
  change charge c s < n at paid
  obtain ⟨l,rfl⟩ : ∃ l, fuel = l+1 := ⟨fuel-1,by omega⟩
  have read := (edge.replayRead hint checked selected frame run site).1
  let cx := {c with met := m}
  change cx.tyAtRec cx.unit s = some y.ty at read
  have ordinary : bvAt cx s = none := by rw [bvAt,read,ty]; rfl
  have bypass : cx.wantAtRec cx.unit s = none ∨
      (cx.met != some (cx.unit,s.lo,s.hi)) = false := by
    rcases skip with plain | same
    · exact .inl plain
    · exact .inr (by simp [cx,same])
  change ∃ t, tr (l+1) Φ Γ cx _ = .ok ⟨_,t⟩
  split at lit <;> try contradiction
  all_goals
    rename_i eq
    cases eq
    rw [tr.eq_def]
    rcases bypass with off | off <;> simp only [off,Bool.false_eq_true,↓reduceIte,ordinary]
    all_goals first | exact ⟨_,rfl⟩ | (split <;> exact ⟨_,rfl⟩)

/-- The guard against bitwise negation excludes the immediate
bitvector path as well, so the retry scans the entire operand. -/
theorem ReplayOperand.notScan
    (scan : Scanned j c n (.value (.mk (.unary .not x) s))) :
    (BodyLimits.typed c x.sp).any Check.isBv = false ∧
      ∃ m, n - charge c s = m+2 ∧ Scanned (j-1) c m (.value x) := by
  obtain ⟨q,same,ok,close⟩ := BodyRecords.openScan scan
  cases j with
  | zero => contradiction
  | succ j =>
    obtain ⟨_,_,rest⟩ := splitRun ok
    obtain ⟨_,_,passed⟩ := splitRun rest
    change (if (BodyLimits.typed q x.sp).any Check.isBv then
      BodyLimits.stop q s .bitNot "bit-vector not"
      else expected j q (n - charge q s - 1) x) = .ok () at passed
    split at passed
    · contradiction
    rename_i guard
    rw [same] at guard
    refine ⟨Bool.eq_false_iff.mpr guard,replayExpected ?_ same passed close⟩
    intro _ sg w hit
    rw [BodyLimits.typed,hit] at guard
    exact guard rfl

theorem ReplayOperand.notProjection {g model}
    (ih : ProjectionReplay rs b c Γ Φ x)
    (checked : Check.checkModel g model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs) (frame : Frame st b Γ c) :
    ProjectionReplay rs b c Γ Φ (.mk (.unary .not x) s) := by
  intro i y a ρ j n k mark w hint edge run later layout scan room
  obtain ⟨d,r,z,rfl,trace⟩ := traceExpr run
  have raw := trace.body
  cases d with
  | zero => rw [Check.exprBodyAt.eq_def] at raw; contradiction
  | succ d =>
    obtain ⟨off,m,cost,seen⟩ := notScan scan
    obtain ⟨v,u,child,shape⟩ := notRun raw
    have site := edge.unary (by intro eq; contradiction)
    rcases shape with bits | ⟨arg,ty⟩
    · have read := (site.replayRead .free checked selected frame child (replaySite seen)).1
      simp only [BodyLimits.typed,read,Option.any_some,bits] at off
      contradiction
    obtain ⟨_,last⟩ := unaryEnd (by intro eq; contradiction) raw
    rw [child] at last
    cases last
    have out : y.ty = .bool := by rw [hint.result trace]; exact ty
    have plain := (edge.scalarPlain hint checked selected frame run (.inl out) scan).1
    rw [out] at layout
    cases layout
    obtain ⟨l,rfl⟩ : ∃ l, k = l+2 := ⟨k-2,by omega⟩
    obtain ⟨term,ok⟩ := (ih (mark := mark) (k := l) (ρ := .bool) .free site child
      ((BodyRecords.bodyInterval trace).trans later) (by rw [arg]; rfl) seen (by omega)).2
    exact readyOfValue (by simp [_root_.Surface.Expr.k]) ⟨_,negation plain ok⟩

/-- Retain the charge at the conditional itself, including a marker
installed by an enclosing projection. The scanner then pays for the
two expected-type checks and the then-block at the same depth. -/
theorem replayIfScan {yes other}
    (scan : Scanned j c n (.value (.mk (.if_ x yes (some other)) s))) :
    IfScan (j-1) c (n - charge c s - 1) x yes other := by
  obtain ⟨q,rfl,job,atType,_⟩ := BodyRecords.contextOf c
  have ok := (job _ _ _).mpr scan
  cases j with
  | zero => contradiction
  | succ j =>
    obtain ⟨_,_,rest⟩ := splitRun ok
    obtain ⟨_,_,passed⟩ := splitRun rest
    obtain ⟨_,test,branches⟩ := splitRun passed
    obtain ⟨_,block,tail⟩ := splitRun branches
    have testScan := (atType j (n - charge q s - 1) x).mp test
    exact ⟨ScanTrace.atTypeRoom testScan,testScan,(job _ _ _).mp block,(atType _ _ _).mp tail⟩

/-- Recover the guard from the first branch the checker actually
visited. Cross the then-block and the rest of the chain before using
the final recording, even when a sibling supplied the initial hint. -/
theorem IfFirst.replayGuard {g model yes other w hint u r v z}
    {mark : Option (Nat × Nat × Nat)}
    (first : IfFirst i b w x yes other u hint r)
    (parent : Enclosed rs c (i+4) b (.mk (.if_ x yes (some other)) s) w)
    (body : (Check.exprBodyAt (i+2) (.mk (.if_ x yes (some other)) s) w).run b = .ok (v,z))
    (later : BodyHistory.Pass.During z st)
    (checked : Check.checkModel g model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs)
    (frame : Frame st b Γ c) (facts : VisitFacts b st c.unit)
    (scan : IfScan j c n x yes other) (room : n ≤ k)
    (child : ∀ {a}, IfPrefix i b w x yes other a hint →
      Frame st a Γ c → VisitFacts a st c.unit → ProjectionReplay rs a c Γ Φ x) :
    ∃ t, trAt k Φ Γ {c with met := mark} .bool x = .ok t := by
  obtain ⟨_,_,_,start,guard,_⟩ := first
  obtain ⟨_,_,block,after⟩ := start.blockAfter guard body
  have step := ((BodyHistory.Pass.step i).blockAt _ _).progress (b := true) block
  have edge := parent.anchored.ifGuard start guard
  have fr := frame.transport start.preserves
  exact ProjectionReplay.guard (child start fr (facts.advance start.progress)) checked selected fr edge guard
    (step.during.trans (after.toDuring.trans later)) scan room

/-- An empty then-block enters a scope after the guard and leaves
it before any later branch. The scanner and translator each pay for
the expected block and for the block's own tail step. -/
theorem IfFirst.replayThen {test p other w hint u r v z}
    {mark : Option (Nat × Nat × Nat)}
    (first : IfFirst i b w test (.mk [] x p) other u hint r)
    (parent : Enclosed rs c (i+4) b (.mk (.if_ test (.mk [] x p) (some other)) s) w)
    (body : (Check.exprBodyAt (i+2) (.mk (.if_ test (.mk [] x p) (some other)) s) w).run b =
      .ok (v,z))
    (later : BodyHistory.Pass.During z st)
    (frame : Frame st b Γ c) (facts : VisitFacts b st c.unit)
    (typed : ReplayHint hint) (layout : Front.lay c.st Front.layDepth r.ty = some ρ)
    (scan : IfScan j c n test (.mk [] x p) other) (room : n ≤ k)
    (child : ∀ {a}, Check.enter.run u = .ok ((),a) →
      Frame st a Γ c → VisitFacts a st c.unit → ProjectionReplay rs a c Γ Φ x) :
    ∃ t, trBlockAt k Φ Γ {c with met := mark} ρ [] x = .ok t := by
  obtain ⟨_,_,_,start,guard,checked⟩ := id first
  obtain ⟨_,_,block,after⟩ := start.blockAfter guard body
  rw [checked] at block
  cases block
  obtain ⟨d,a,mid,rfl,enter,run,leave⟩ := emptyBlockRun (d := i) (tail := x)
    (sp := p) (p := p) (want := hint) (before := u) (v := r) (by
      rw [Check.exprBodyAt.eq_def]; exact checked)
  have edge := parent.anchored.ifThen first enter (.tailValue (n := n))
  have post := (BodyHistory.Pass.Safe.leave.progress (b := true) leave).during.trans
    (after.toDuring.trans later)
  have fr := (frame.transport first.preserves).entered enter
  have step := ((BodyHistory.Pass.step (d+1)).exprAt _ _).progress (b := true) guard
  have ctx := ((facts.advance start.progress).advance step).advance
    (BodyHistory.Pass.Safe.enter.progress enter)
  have seen := scan.branch
  cases j with
  | zero => contradiction
  | succ j =>
    obtain ⟨m,cost⟩ := Nat.exists_eq_succ_of_ne_zero
      (show n-1 ≠ 0 by intro eq; rw [eq] at seen; contradiction)
    rw [cost] at seen
    have tail : Scanned j c m (.value x) := seen
    obtain ⟨l,rfl⟩ : ∃ l, k = l+2 := ⟨k-2,by omega⟩
    obtain ⟨t,ok⟩ := (child enter fr ctx (mark := mark) (k := l) typed edge run post
      layout tail (by omega)).1
    refine ⟨t,?_⟩
    rw [trBlockAt,BodyStmt.valueNil ok]
    simp [STm.at,Tm.at?,Tm.cast,Bind.bind,Except.bind,pure,Except.pure]

/-- A then-branch returning the receiver needs no inference seed.
When the receiver is nominal it supplies an exact sibling hint too. -/
theorem IfFirst.selfHints {w test p other u hint r id}
    (first : IfFirst i b w test (.mk [] (.mk .selfValue s) p) other u hint r)
    (typed : ReplayHint w) (owner : b.body.selfTy = .def_ id) :
    ReplayHint hint ∧ ReplayHint (some (inferred hint r)) := by
  have same := first.preserves.1
  obtain ⟨_,_,_,⟨rows,_,_,_,seed⟩,_,block⟩ := first
  have eq : hint = w := by
    cases seed with
    | direct => rfl
    | search probe =>
      have head : (#[(test,_root_.Surface.Block.mk [] (.mk .selfValue s) p)] ++ rows)[0]! =
          (test,_root_.Surface.Block.mk [] (.mk .selfValue s) p) := by
        simp [getElem!_def,← Array.getElem?_toList]
      rw [head] at probe
      change Except.ok (ε := Check.Diag) (false,b) = _ at probe
      cases probe
  subst hint
  refine ⟨typed,?_⟩
  cases typed with
  | guard => exact .guard
  | owner => exact .owner
  | free =>
    obtain ⟨d,a,_,_,enter,child,_⟩ := emptyBlockRun (d := i) (tail := .mk .selfValue s)
      (sp := p) (p := p) (want := none) (before := u) (v := r) (by
        rw [Check.exprBodyAt.eq_def]; exact block)
    obtain ⟨l,_,_,_,trace⟩ := traceExpr child
    have raw := trace.body
    cases l with
    | zero => rw [Check.exprBodyAt.eq_def] at raw; contradiction
    | succ l =>
      have ty : r.ty = .def_ id := by
        rw [trace.resultEq,(selfRun raw).2]
        cases enter
        change u.body.selfTy = _
        rw [same,owner]
      rw [inferred,ty,Check.siblingTy.eq_def]
      exact .owner

/-- A statement-free else wrapper is stripped only by the checker.
Replay the tail in the original scope and charge both wrapper steps.
A separate destination at the stripped address remains outside this case. -/
theorem ProjectionReplay.terminal {g model w other} {mark : Option (Nat × Nat × Nat)}
    (replay : ProjectionReplay rs b c Γ Φ (ifElse other)) (hint : ReplayHint w)
    (checked : Check.checkModel g model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs) (frame : Frame st b Γ c)
    (edge : Enclosed rs c i b (ifElse other) w)
    (run : (Check.exprAt i (ifElse other) w).run b = .ok (y,a))
    (later : BodyHistory.Pass.During a st)
    (noBits : ∀ sg width, y.ty ≠ .bv sg width)
    (layout : Front.lay c.st Front.layDepth y.ty = some ρ)
    (scan : BodyLimits.AtTypeScan j c n other) (room : n ≤ k)
    (plain : ifElse other ≠ other → c.wantAtRec c.unit other.sp = none) :
    ∃ t, trAt k Φ Γ {c with met := mark} ρ other = .ok t := by
  by_cases same : ifElse other = other
  · rw [same] at replay edge run
    exact replay.atExpected hint checked selected frame edge run later noBits layout scan room
  have absent := plain same
  obtain ⟨e,p,q,rfl⟩ := strippedElse same
  change c.wantAtRec c.unit q = none at absent
  obtain ⟨sc,eq,job,atType,_⟩ := BodyRecords.contextOf c
  obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (ScanTrace.atTypeRoom scan))
  have passed := (atType _ _ _).mpr scan
  rw [BodyLimits.Failure.expectedSucc] at passed
  have off : immediate sc (.mk (.block (.mk [] e p)) q) = false := by
    simp [immediate,_root_.Surface.Expr.k]
  rw [off] at passed
  obtain ⟨m,cost,seen⟩ := replayBlockScan (j := j) (n := h) (x := e) (s := q) (p := p)
    ((job _ _ _).mp passed)
  simp [charge,absent] at cost
  obtain ⟨l,rfl⟩ : ∃ l, k = l+3 := ⟨k-3,by omega⟩
  obtain ⟨t,ok⟩ := (replay (mark := mark) (k := l) hint edge run later layout seen (by omega)).1
  have value := BodyStmt.valueBlock p q (cx := {c with met := mark}) absent
    (BodyStmt.valueNil (k := l) ok)
  exact (readyOfValue (by rintro ⟨_,bad⟩; cases bad) ⟨t,value⟩).2

/-- If the else expression provided the sibling type, its check was
unhinted. Otherwise the then value determined its expected type. -/
theorem ElsePosition.replayHints {yes other w u hint r t result}
    (pos : ElsePosition i b w yes other u hint r a t result)
    (firstHint : ReplayHint hint) (sibling : ReplayHint (some (inferred hint r))) :
    ReplayHint t ∧ ∀ sg width, result.ty ≠ .bv sg width := by
  cases pos with
  | early _ seed _ =>
    refine ⟨.free,?_⟩
    intro sg width bad
    rw [seed,bad,Check.siblingTy.eq_def] at firstHint
    cases firstHint
  | later _ _ run =>
    refine ⟨sibling,?_⟩
    obtain ⟨_,_,_,_,trace⟩ := traceExpr run
    have eq : result.ty = inferred hint r := by
      rw [sibling.result trace]
      exact sibling.exactType (trace.accepts _ rfl)
    intro sg width bad
    rw [← eq,bad] at sibling
    cases sibling

theorem ElsePosition.replayElse {g model w u hint r t result test yes other v z}
    {mark : Option (Nat × Nat × Nat)}
    (pos : ElsePosition i b w yes other u hint r a t result)
    (first : IfFirst i b w test yes other u hint r) (stop : FinalElse other)
    (parent : Enclosed rs c (i+4) b (.mk (.if_ test yes (some other)) s) w)
    (body : (Check.exprBodyAt (i+2) (.mk (.if_ test yes (some other)) s) w).run b = .ok (v,z))
    (later : BodyHistory.Pass.During z st)
    (checked : Check.checkModel g model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs)
    (frame : Frame st b Γ c) (facts : VisitFacts b st c.unit)
    (typed : ReplayHint hint) (sibling : ReplayHint (some (inferred hint r)))
    (layout : Front.lay c.st Front.layDepth r.ty = some ρ)
    (scan : IfScan j c n test yes other) (room : n ≤ k)
    (plain : ifElse other ≠ other → c.wantAtRec c.unit other.sp = none)
    (child : Frame st a Γ c → VisitFacts a st c.unit → ProjectionReplay rs a c Γ Φ (ifElse other)) :
    ∃ t, trAt k Φ Γ {c with met := mark} ρ other = .ok t := by
  obtain ⟨_,run,align⟩ := pos.checked first
  obtain ⟨hintOk,noBits⟩ := pos.replayHints typed sibling
  have fr := frame.transport (pos.preserves first)
  have edge := parent.anchored.terminalElse first stop pos
  exact ProjectionReplay.terminal (child fr (facts.advance (pos.progress first))) hintOk
    checked selected fr edge run ((pos.afterCheck first stop body run).toDuring.trans later) noBits
    ((align _ _).trans layout) scan.tail room plain

/-- Rebuild a conditional from the three checks at their own states.
A marked parent can have more fuel than its scanned children. -/
theorem ReplayOperand.conditionalProjection {g model test tail p other}
    (stop : FinalElse other)
    (plain : ifElse other ≠ other → c.wantAtRec c.unit other.sp = none)
    (hints : ∀ {d w u hint r}, ReplayHint w →
      IfFirst d b w test (.mk [] tail p) other u hint r →
      ReplayHint hint ∧ ReplayHint (some (inferred hint r)))
    (guard : ∀ {d w a hint}, IfPrefix d b w test (.mk [] tail p) other a hint →
      Frame st a Γ c → VisitFacts a st c.unit → ProjectionReplay rs a c Γ Φ test)
    (branch : ∀ {d w u hint r a}, IfFirst d b w test (.mk [] tail p) other u hint r →
      Check.enter.run u = .ok ((),a) →
      Frame st a Γ c → VisitFacts a st c.unit → ProjectionReplay rs a c Γ Φ tail)
    (fallback : ∀ {d w u hint r a t v}, IfFirst d b w test (.mk [] tail p) other u hint r →
      ElsePosition d b w (.mk [] tail p) other u hint r a t v →
      Frame st a Γ c → VisitFacts a st c.unit → ProjectionReplay rs a c Γ Φ (ifElse other))
    (checked : Check.checkModel g model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs)
    (frame : Frame st b Γ c) (facts : VisitFacts b st c.unit) :
    ProjectionReplay rs b c Γ Φ (.mk (.if_ test (.mk [] tail p) (some other)) s) := by
  intro i y a ρ j n k mark w hint parent run later layout scan room
  apply readyOfValue (by simp [_root_.Surface.Expr.k])
  apply parent.replayValue hint checked selected frame run layout scan room
  intro m fuel enough skip
  let cx := {c with met := m}
  have read := (parent.replayRead hint checked selected frame run (replaySite scan)).1
  have result : cx.tyAt s = .ok ρ := by
    apply collectionRead
    unfold RecordedLayout
    change cx.tyAtRec cx.unit s = some y.ty at read
    rw [read]
    exact layout
  obtain ⟨d,v,z,rfl,trace⟩ := traceExpr run
  have raw := trace.body
  cases d with
  | zero => rw [Check.exprBodyAt.eq_def] at raw; contradiction
  | succ d =>
    obtain ⟨i,u,h,r,rfl,first,align,last⟩ := valueChainRun raw
    obtain ⟨_,_,_,pos⟩ := last stop
    obtain ⟨typed,sibling⟩ := hints hint first
    have post := (BodyRecords.bodyInterval trace).trans later
    have seen := replayIfScan scan
    have paid := seen.room
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show fuel ≠ 0 by omega)
    have fit : n - charge c s - 1 ≤ l := by omega
    rw [hint.result trace] at layout
    have joined := (align c.st Front.layDepth).trans layout
    obtain ⟨cond,testOk⟩ := first.replayGuard (mark := m) parent raw post checked selected
      frame facts seen fit (fun start => guard start)
    obtain ⟨left,thenOk⟩ := first.replayThen (mark := m) parent raw post frame facts
      typed joined seen fit (branch first)
    obtain ⟨right,elseOk⟩ := pos.replayElse (mark := m) first stop parent raw post checked selected
      frame facts typed sibling joined seen fit plain (fallback first pos)
    rcases skip with vacant | same
    · exact ⟨_,BodyStmt.valueIf p s (cx := cx) vacant result testOk thenOk elseOk⟩
    have marked : (cx.met != some (cx.unit,s.lo,s.hi)) = false := by simp [cx,same]
    change trAt l Φ Γ cx .bool test = .ok cond at testOk
    change trBlockAt l Φ Γ cx ρ [] tail = .ok left at thenOk
    change trAt l Φ Γ cx ρ other = .ok right at elseOk
    change ∃ t, tr (l+1) Φ Γ cx _ = .ok ⟨_,t⟩
    rw [tr.eq_def]
    simp only [marked,Bool.false_eq_true,↓reduceIte,result,Bind.bind,Except.bind,testOk,thenOk,elseOk]
    split <;> exact ⟨_,rfl⟩

theorem ReplayOperand.ready {g model} (chain : ReplayOperand b c x)
    (checked : Check.checkModel g model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs) (frame : Frame st b Γ c)
    (facts : VisitFacts b st c.unit) : ProjectionReplay rs b c Γ Φ x := by
  induction chain with
  | conditional stop plain hints _ _ _ guard branch fallback =>
    exact conditionalProjection stop plain hints guard branch fallback checked selected frame facts
  | tuple _ ih => exact tupleProjection ih checked selected frame facts
  | negated _ ih => exact notProjection (ih frame facts) checked selected frame
  | boolean => exact booleanProjection checked selected frame
  | integer | negative => exact integerProjection rfl checked selected frame
  | suffix => exact suffixProjection checked selected frame
  | direct leaf => exact directProjection leaf checked selected frame facts
  | component _ ih => exact componentProjection (ih frame facts) checked selected frame
  | stored _ absent ih => exact storedProjection absent (ih frame facts) checked selected frame facts
  | block enter _ ih =>
    exact blockProjection enter (ih (frame.entered enter)
      (facts.advance (BodyHistory.Pass.Safe.enter.progress enter))) checked selected frame

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
