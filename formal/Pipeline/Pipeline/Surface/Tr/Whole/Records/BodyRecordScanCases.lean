import Pipeline.Surface.Tr.Whole.Records.BodyRecordArmSlot
import Pipeline.Surface.Tr.Whole.Records.BodyExprIndices
import Pipeline.Surface.Tr.Fuel
import Pipeline.Surface.Tr.Whole.Records.BodyExprDispatch
import Pipeline.Surface.Tr.Whole.Records.BodyRecordShortSlot
import Pipeline.Surface.Tr.Whole.Records.BodyRecordWantRun

/-! F0019, #440. Induction over checked values with a local scan
budget. The struct case uses the ordered field proof for all rows. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyLimits (Scanned)
open ValueScan (scanCx)

variable {st b mid after : St} {rs : BodyLimits.RequestRoots st} {Γ : TyEnv}
  {Φ : FnTyEnv} {c : Cx} {w : Option Check.Ty} {raw result : V} {τ : Ty}
  {depth d n fuel : Nat} {e : SExpr} {s : Span}

/-- A marker inherited by a receiver belongs to a recorded conversion. -/
theorem ValuePath.marker (path : ValuePath rs Γ c d b e w fuel) :
    c.met = none ∨ ∃ s : Span, ∃ dst, c.met = some (c.unit,s.lo,s.hi) ∧
      c.wantAtRec c.unit s = some dst := by
  induction path with
  | predicate site | returned site _ _ | rhs site _ | guard site =>
    exact .inl (ValueScan.unmarkedStatements site.path)
  | markedGetter _ hit _ _ | markedField _ hit _ _ | markedComponent _ hit _ => exact .inr ⟨_,_,rfl,hit⟩
  | field _ _ _ ih | getter _ _ _ ih | component _ _ ih | spread _ _ _ ih
  | written _ _ _ ih | computed _ _ _ _ ih | firstField _ _ _ _ _ ih => exact ih
  | scrutinee _ entry ih | element _ entry _ _ ih =>
    cases entry with
    | plain => exact ih
    | marked hit => exact .inr ⟨_,_,rfl,hit⟩

/-- The option constructor can be resolved with braces, but the
record scan rules it out, even when a destination is recorded. -/
theorem Visit.scannedOwner {p args gs base}
    (here : Visit rs (d+1) b (.mk (.struct p args gs base) s) w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs)
    (scan : Scanned depth (scanCx c) n (.value (.mk (.struct p args gs base) s))) :
    ∃ id, raw.ty = .def_ id := by
  have checked := here.body
  rw [Check.exprBodyAt.eq_def] at checked
  dsimp only [Expr.k] at checked
  cases d with
  | zero => rw [Check.structExprAt] at checked; contradiction
  | succ d =>
    obtain ⟨construction,_⟩ := structChecks checked
    cases construction with
    | record => exact ⟨_,rfl⟩
    | variant start ctor ctors rows complete note =>
      have payload := here.namedPayload selected start ctor ctors rows note
      exact here.namedOwner selected scan rfl payload

/-- A conversion at a selected struct must come from an ordinary
fallback under a specialized type. The checker cannot have written
that destination while checking the nominal value. -/
theorem Visit.structConversion {p args gs base}
    (here : Visit rs (d+1) b (.mk (.struct p args gs base) s) w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs)
    (scan : Scanned depth (scanCx c) n (.value (.mk (.struct p args gs base) s)))
    (hit : c.wantAtRec c.unit s ≠ none) :
    BodyExpr.Registry.FormulaOverlap c.st c.key c.unit s ∧
    c.st.monoWant.get? (c.key,c.unit,s.lo,s.hi) = none ∧
    c.st.wantAt.get? (c.unit,s.lo,s.hi) ≠ none ∧
    c.st.tyAt.get? (c.unit,s.lo,s.hi) ≠ none := by
  obtain ⟨_,ty⟩ := here.scannedOwner selected scan
  obtain ⟨specific,miss,ordinary,written⟩ := here.conversionSources.crossed here.site
    (here.readDef selected trivial ty) nominalSource hit
  exact ⟨here.typeOverlap selected trivial specific ordinary,miss,written,ordinary⟩

open BodyExpr.Registry BodyHistory.Slots

/-- Both ordinary observations must have changed by the end of the
second queue drain. The same history supplies the signature, formula
and direct-body separation needed for the expression frame proof. -/
private theorem changedSlots {g model}
    (selected : BodyLimits.roots st = .ok rs)
    (overlap : FormulaOverlap st c.key c.unit s)
    (want : st.wantAt.get? (c.unit,s.lo,s.hi) ≠ none)
    (typed : st.tyAt.get? (c.unit,s.lo,s.hi) ≠ none)
    {h : BodyHistory.History g model st} (ph : BodyHistory.Phases h) :
    let k := quiet ⟨c.unit,none,s,none,none⟩
    let a := (c.unit,s.lo,s.hi)
    SignatureSupport k st ∧ RegisteredBodySupport k st ∧ DirectWritesApart k h ∧
      ph.drained.tyAt.get? a ≠ h.source.tyAt.get? a ∧
      ph.drained.wantAt.get? a ≠ h.source.wantAt.get? a := by
  have inj := BodyLimits.roots_spanInjective selected
  have uniq := BodyHistory.Pass.unique (BodyLimits.roots_distinctDeclarations selected)
  refine ⟨overlap.signatureSupport inj rfl rfl,overlap.registeredBodySupport inj rfl rfl,
    overlap.directWritesApart ph uniq rfl rfl,?_⟩
  rw [h.output] at typed want
  rw [← ph.finished,BodyHistory.recordingStartOfStable (w := h)
    (BodyHistory.resolvedInputStability h)]
  simpa [BodyEntry.recordingStart] using And.intro typed want

theorem Visit.structInterval {p args gs base g model}
    (here : Visit rs (d+1) b (.mk (.struct p args gs base) s) w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs)
    (scan : Scanned depth (scanCx c) n (.value (.mk (.struct p args gs base) s)))
    (hit : c.wantAtRec c.unit s ≠ none)
    {h : BodyHistory.History g model st} (ph : BodyHistory.Phases h) :
    let k := quiet ⟨c.unit,none,s,none,none⟩
    let a := (c.unit,s.lo,s.hi)
    SignatureSupport k st ∧ RegisteredBodySupport k st ∧ DirectWritesApart k h ∧
      ph.drained.tyAt.get? a ≠ h.source.tyAt.get? a ∧
      ph.drained.wantAt.get? a ≠ h.source.wantAt.get? a := by
  obtain ⟨overlap,_,want,typed⟩ := here.structConversion selected scan hit
  rw [here.finalState] at overlap want typed
  exact changedSlots selected overlap want typed ph

open BodyExpr.Ordinary BodyHistory BodyHistory.RecordingFrame in
/-- A child recording remains tied to the same checked path even
when the translation context is about to change its marker. -/
theorem Visit.slotPair {t dst u} {x : SExpr}
    (here : Visit rs d b e w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs) (kind : Enclosing e.k)
    (slot : ValueSlot x u (d+2) b e w)
    (site : BodyLimits.site c x.sp = .ok ()) (hit : c.wantAtRec c.unit x.sp = some dst)
    (read : c.checkTy x.sp = .ok t) : ConversionPair t dst := by
  apply (here.conversionSources.pairOrCrossed site read hit).resolve_right
  rintro ⟨specific,_,ordinary,_⟩
  have overlap := here.path.slotOverlap selected kind slot specific ordinary
  rw [here.finalState] at overlap ordinary
  have keep := ordinaryFrames st fun j pos =>
    let values := pairValues (a := ⟨j,none,pos,none,none⟩) rfl
    RecordingFrame.Rules.ofIntrinsic passive values (intrinsic passive values)
  exact ordinary (overlap.absent selected (.inl rfl) keep.1)

/-- The effective type and destination form a checked conversion
pair. The only possible mismatch would change both ordinary slots. -/
theorem Visit.conversionPair {t dst}
    (here : Visit rs d b e w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs) (kind : Enclosing e.k)
    (hit : c.wantAtRec c.unit e.sp = some dst)
    (read : c.checkTy e.sp = .ok t) : ConversionPair t dst := by
  exact here.slotPair selected kind (ValueSlot.here here.effective) here.site hit read

private theorem nominalReceiver {x : SExpr} {f v id u k}
    (here : Visit rs (d+1) b (.mk (.field x f) s) w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs)
    (run : (Check.exprAt d x none).run b = .ok (v,u))
    (scan : Scanned depth (scanCx c) k (.value x))
    (read : c.checkTy x.sp = .ok (.def_ id)) : c.wantAtRec c.unit x.sp = none := by
  cases hit : c.wantAtRec c.unit x.sp with
  | none => rfl
  | some dst =>
    obtain ⟨a,same,job,_⟩ := contextOf (scanCx c)
    have site := scannedValueSite same ((job _ _ _).mpr scan)
    have pair := here.slotPair selected trivial (ValueSlot.here run).field site hit read
    exact (nominalSource pair.source).elim

/-- The getter writes its resolution after the receiver returns.
Use the receiver's own post-state for the protected child slot. -/
theorem DerivedSite.receiverPlain {f k j id key σ}
    (site : DerivedSite c d b e f raw mid j k id key σ)
    (selected : BodyLimits.roots st = .ok rs)
    (here : Visit rs (d+1) b (.mk (.field e f) s) w raw mid result after fuel Γ c τ) :
    c.wantAtRec c.unit e.sp = none := by
  obtain ⟨_,_,_,_,run,_⟩ := site.checked
  exact nominalReceiver here selected run site.scan.1 site.base

/-- The child finishes immediately before the field writes its key.
The path budget can exceed the local scan budget at a let binding. -/
theorem DerivedSite.operand {f k j id key σ}
    (site : DerivedSite c d b e f raw mid j k id key σ)
    (here : Visit rs (d+1) b (.mk (.field e f) s) w raw mid result after fuel Γ c τ)
    (plain : c.wantAtRec c.unit s = none) (fits : k+1 ≤ fuel) :
    ∃ i p m v u, d = i+2 ∧ Visit rs i b e none p m v u (fuel-1) Γ c σ ∧
      (Check.noteRes f.span (.fn key)).run u = .ok ((),mid) := by
  obtain ⟨v,u,_,_,run,ty,_,_,_,note,_⟩ := site.checked
  have path : ValuePath rs Γ c d b e none (fuel-1) := by
    refine .getter (f := f) (s := s) (w := w) ?_ plain site.resolved
    rw [Nat.sub_add_cancel (by omega : 1 ≤ fuel)]
    exact here.path
  obtain ⟨i,p,m,ρ,dep,sub⟩ := here.operand path run (by rw [ty]; exact site.base) site.scan.1
  have layout := site.layout
  rw [here.finalState,← ty,sub.layout] at layout
  cases layout
  exact ⟨_,_,_,_,_,dep,sub,note⟩

/-- The smaller checked value supplies both translations at the
scanner's budget, including when the receiver is itself a call. -/
theorem DerivedSite.receiverReady {f k j id key σ}
    (site : DerivedSite c d b e f raw mid j k id key σ)
    (here : Visit rs (d+1) b (.mk (.field e f) s) w raw mid result after fuel Γ c τ)
    (plain : c.wantAtRec c.unit s = none) (fits : k+1 ≤ fuel)
    (go : SmallerValues rs Φ Γ c d) : BodyExpr.Ready k Φ Γ c e σ := by
  obtain ⟨i,p,m,v,u,dep,sub,_⟩ := site.operand here plain fits
  exact go (by omega) sub (by omega) site.scan.1

/-- Enter the receiver with the caller's conversion marker. The getter
writes its resolution after this checked child, as in the plain case. -/
theorem DerivedSite.markedReceiverReady {f k j id key σ dst}
    (site : DerivedSite c d b e f raw mid j k id key σ)
    (here : Visit rs (d+1) b (.mk (.field e f) s) w raw mid result after fuel Γ c τ)
    (hit : c.wantAtRec c.unit s = some dst) (fits : k+2 ≤ fuel)
    (go : SmallerValues rs Φ Γ {c with met := some (c.unit,s.lo,s.hi)} d) :
    BodyExpr.Ready k Φ Γ {c with met := some (c.unit,s.lo,s.hi)} e σ := by
  obtain ⟨v,u,_,_,run,ty,_⟩ := site.checked
  have path : ValuePath rs Γ {c with met := some (c.unit,s.lo,s.hi)} d b e none (fuel-2) := by
    refine .markedGetter (f := f) (s := s) (w := w) ?_ hit site.resolved
    rw [Nat.sub_add_cancel (by omega : 2 ≤ fuel)]
    exact here.path
  obtain ⟨i,p,m,ρ,dep,sub⟩ := here.operand (mark := some (c.unit,s.lo,s.hi)) path run
    (by rw [ty]; exact site.base) site.scan.1
  have layout := site.layout
  rw [here.finalState,← ty,sub.layout] at layout
  cases layout
  exact go (by omega) sub (by omega) site.scan.1

theorem DerivedSite.finish {f} {k j id : Nat} {key : String} {σ : Ty}
    {mark : Option (Nat × Nat × Nat)}
    (site : DerivedSite c d b e f raw mid j k id key σ)
    (selected : BodyLimits.roots st = .ok rs)
    (here : Visit rs (d+1) b (.mk (.field e f) s) w raw mid result after fuel Γ c τ)
    (pending : c.wantAtRec c.unit e.sp = none → ∀ {ps}, c.st.callables.get? key = some (.fn ps raw.ty) →
      PendingCall Φ Γ {c with met := mark} b k e key σ τ) :
    DerivedCall Φ Γ {c with met := mark} k id e f key σ τ := by
  obtain ⟨method,ps,sig⟩ := site.dispatch selected here
  have free := site.receiverPlain selected here
  have rest := pending free sig
  have recv : ∃ base, tr k Φ Γ {c with met := mark} e = .ok ⟨σ,base⟩ := by
    by_cases direct : DirectOperand b e
    · exact site.receiver (mark := mark) selected here (direct.receiver free)
    exact rest.receiver direct
  obtain ⟨base,term⟩ := recv
  exact ⟨method,base,term,rest.invoke base term⟩

/-- Nominal receivers cannot carry a second conversion under the
parent's marker. The field edge supplies the recorded slot. -/
theorem Visit.receiverPlain {x : SExpr} {f v id σ k}
    (here : Visit rs (d+1) b (.mk (.field x f) s) w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs)
    (base : ProjectionBase c d b x v mid depth k σ) (ty : v.ty = .def_ id) :
    c.wantAtRec c.unit x.sp = none := by
  exact nominalReceiver here selected base.run base.scan (by rw [Cx.checkTy,base.read,ty]; rfl)

/-- Both projection forms check the base with no expected type.
Use its recorded layout and keep the marker from the path for trAt. -/
theorem ProjectionBase.fromPath {x v σ k mark}
    (base : ProjectionBase c d b x v mid depth n σ)
    (here : Visit rs (d+1) b e w raw mid result after fuel Γ c τ)
    (path : ValuePath rs Γ {c with met := mark} d b x none k)
    (fits : n ≤ k) (go : SmallerValues rs Φ Γ {c with met := mark} d) :
    BodyExpr.Ready n Φ Γ {c with met := mark} x σ := by
  obtain ⟨i,p,m,ρ,dep,sub⟩ := here.operand (mark := mark) path base.run
    (by rw [Cx.checkTy,base.read]; rfl) base.scan
  have layout := base.layout
  rw [here.finalState,sub.layout] at layout
  cases layout
  exact go (by omega) sub fits base.scan

/-- A receiver read depends on the intrinsic layout. A surrounding
expected check may have recorded a different compatible type. -/
theorem checkedReceiver {σ mark}
    (body : (Check.exprBodyAt d (.mk .selfValue s) w).run b = .ok (raw,mid))
    (target : Front.lay c.st Front.layDepth raw.ty = some σ)
    (scope : BodyEntry.Scope b Γ c)
    (skip : c.wantAtRec c.unit s = none ∨ mark = some (c.unit,s.lo,s.hi)) :
    BodyExpr.Ready (n+1) Φ Γ {c with met := mark} (.mk .selfValue s) σ := by
  cases d with
  | zero => rw [Check.exprBodyAt] at body; contradiction
  | succ d =>
    obtain ⟨has,ty⟩ := BodyExpr.selfRun body
    obtain ⟨x,t,name,layout,bound⟩ := scope.receiver has
    rw [← ty,target] at layout
    cases layout
    refine BodyExpr.readyOfValue (by rintro ⟨_,bad⟩; contradiction) ⟨⟨.var x,.var bound⟩,?_⟩
    rcases skip with plain | rfl
    · exact BodyExpr.receiver (cx := {c with met := mark}) plain name bound
    let cx := {c with met := some (c.unit,s.lo,s.hi)}
    have marked : (cx.met != some (cx.unit,s.lo,s.hi)) = false := by simp [cx]
    change cx.self = some x at name
    change tr (n+1) Φ Γ cx _ = _
    rw [tr]
    simp only [marked,Bool.false_eq_true,↓reduceIte,name]
    have value : Tm.var (Φ := Φ) (Γ := Γ) x = .ok ⟨σ,⟨.var x,.var bound⟩⟩ := by
      unfold Tm.var
      split <;> rename_i eq <;> rw [bound] at eq <;> cases eq
      rfl
    split <;> exact value

/-- The checker obtains self from the receiver slot, independent
of the conversion marker at the enclosing projection. -/
theorem ProjectionBase.selfInner {v σ mark}
    (base : ProjectionBase c d b (.mk .selfValue s) v mid depth n σ)
    (scope : BodyEntry.Scope b Γ c)
    (skip : c.wantAtRec c.unit s = none ∨ mark = some (c.unit,s.lo,s.hi)) :
    BodyExpr.Ready (n - BodyLimits.Failure.charge c s) Φ Γ {c with met := mark}
      (.mk .selfValue s) σ := by
  obtain ⟨j,r,m,_,trace⟩ := BodyExpr.traceExpr base.run
  obtain ⟨a,same,ok,_⟩ := openScan base.scan
  cases depth with
  | zero => contradiction
  | succ depth =>
    have paid := (BodyLimits.Failure.valueSite ok).2
    rw [same] at paid
    obtain ⟨k,budget⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.sub_pos_of_lt paid))
    change n - BodyLimits.Failure.charge c s = _ at budget
    rw [budget]
    exact checkedReceiver trace.body (trace.intrinsicLayout.trans base.layout) scope skip

theorem ProjectionBase.selfValue {v σ mark}
    (base : ProjectionBase c d b (.mk .selfValue s) v mid depth n σ)
    (scope : BodyEntry.Scope b Γ c) (plain : c.wantAtRec c.unit s = none) :
    BodyExpr.Ready n Φ Γ {c with met := mark} (.mk .selfValue s) σ := by
  simpa [BodyLimits.Failure.charge,plain] using
    base.selfInner (Φ := Φ) (mark := mark) scope (.inl plain)

/-- Both direct receivers are read from the same checked scope.
The converted parent supplies the marker for the smaller call. -/
theorem Visit.directBase {x f v σ k}
    (here : Visit rs (d+1) b (.mk (.field x f) s) w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs)
    (base : ProjectionBase c d b x v mid depth k σ) (direct : DirectReceiver b c x) :
    BodyExpr.Ready k Φ Γ {c with met := some (c.unit,s.lo,s.hi)} x σ := by
  cases direct with
  | self plain => exact base.selfValue here.frame.scope plain
  | path seen plain =>
    simpa [BodyLimits.Failure.charge,plain] using
      here.localBase (Φ := Φ) (mark := some (c.unit,s.lo,s.hi)) selected (.inl ⟨_,rfl⟩) base seen (.inl plain)

/-- A selected child can use the enclosing visit's recording history
without treating the enclosing expression as its checker input. -/
theorem Visit.slotDestination {dst x u i hint m y σ}
    (here : Visit rs d b e w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs) (kind : Enclosing e.k)
    (slot : ValueSlot x u (d+2) b e w)
    (run : (Check.exprAt i x hint).run m = .ok (y,u)) (record : m.record = true)
    (layout : Front.lay st Front.layDepth y.ty = some σ)
    (site : BodyLimits.site c x.sp = .ok ()) (hit : c.wantAtRec c.unit x.sp = some dst) :
    ∃ src, c.tyAtRec c.unit x.sp = some src ∧ ConversionPair src dst ∧
      Front.lay c.st Front.layDepth dst = some σ := by
  obtain ⟨src,stored,ok,_⟩ := here.path.slotAgreement selected kind slot run record
  have read : c.checkTy x.sp = .ok src := by rw [Cx.checkTy,stored]; rfl
  have pair := here.slotPair selected kind slot site hit read
  refine ⟨src,stored,pair,?_⟩
  rw [here.finalState,← BodyExpr.compatibleLayout pair.compatible,
    BodyExpr.compatibleLayout ok,layout]

/-- A Boolean result fixes the recorded source even when an expectation
was supplied. Neither a Nat rewrite nor a coercion can start there. -/
theorem Visit.booleanSlot {x u i hint m y}
    (here : Visit rs d b e w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs) (kind : Enclosing e.k)
    (slot : ValueSlot x u (d+2) b e w)
    (run : (Check.exprAt i x hint).run m = .ok (y,u)) (record : m.record = true)
    (boolean : y.ty = .bool) (site : BodyLimits.site c x.sp = .ok ()) :
    c.tyAtRec c.unit x.sp = some .bool ∧ c.wantAtRec c.unit x.sp = none := by
  obtain ⟨src,stored,ok,_⟩ := here.path.slotAgreement selected kind slot run record
  rw [boolean,Check.compatible.eq_def] at ok
  have eq : src = .bool := by cases src <;> first | rfl | contradiction
  subst src
  refine ⟨stored,?_⟩
  cases hit : c.wantAtRec c.unit x.sp with
  | none => rfl
  | some dst =>
    have read : c.checkTy x.sp = .ok .bool := by rw [Cx.checkTy,stored]; rfl
    rcases here.slotPair selected kind slot site hit read with ⟨bad,_⟩ | ⟨need,_⟩
    · contradiction
    rw [Check.needsCoerce.eq_def] at need
    cases dst <;> contradiction

/-- Translation needs the destination's layout at this visit. The
checker permits distinct source and destination types at that layout. -/
theorem Visit.destination {dst}
    (here : Visit rs d b e w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs) (kind : Enclosing e.k)
    (hit : c.wantAtRec c.unit e.sp = some dst) :
    ∃ src, c.tyAtRec c.unit e.sp = some src ∧ ConversionPair src dst ∧
      Front.lay c.st Front.layDepth dst = some τ :=
  here.slotDestination selected kind (ValueSlot.here here.effective) here.effective
    here.frame.recording here.layout here.site hit

/-- The site charges every recursive conversion except the scalar
Nat case. For Nat the comparison terminates at the first step. -/
theorem PartsAt.ofSite {sc : Cx} {src dst}
    (site : BodyLimits.site sc s = .ok ()) (stored : sc.tyAtRec sc.unit s = some src)
    (hit : sc.wantAtRec sc.unit s = some dst)
    (layout : Front.lay c.st Front.layDepth dst = some τ) : PartsAt c 64 src dst τ := by
  refine PartsAt.ofScan (sc := sc) (s := s) ?_ layout
  by_cases nat : dst = .nat
  · subst dst
    cases src <;> rfl
  have clean := BodyExpr.siteNoClash site
  unfold BodyLimits.site at site
  obtain ⟨_,_,rest⟩ := BodyLimits.splitRun site
  obtain ⟨_,_,rest⟩ := BodyLimits.splitRun rest
  simp only [clean,Bool.false_eq_true,↓reduceIte,
    BodyLimits.typed,stored] at rest
  obtain ⟨_,_,last⟩ := BodyLimits.splitRun rest
  simpa only [hit,bne_iff_ne.mpr nat,↓reduceIte] using last

theorem Visit.conversionParts {dst}
    (here : Visit rs d b e w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs) (kind : Enclosing e.k)
    (hit : c.wantAtRec c.unit e.sp = some dst) :
    ∃ src, c.tyAtRec c.unit e.sp = some src ∧ ConversionPair src dst ∧
      Front.lay c.st Front.layDepth dst = some τ ∧ PartsAt c 64 src dst τ := by
  obtain ⟨src,stored,pair,layout⟩ := here.destination selected kind hit
  exact ⟨src,stored,pair,layout,PartsAt.ofSite here.site stored hit layout⟩

private theorem missingItem {cs : List Check.Ty} {t : Check.Ty}
    (item : t ∈ cs) (missing : ∀ i < n, Front.lay st i t = none) :
    Front.layAll st n cs = none := by
  induction cs generalizing n with
  | nil => contradiction
  | cons v vs ih =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [Front.layAll]
      rcases List.mem_cons.mp item with rfl | tail
      · rw [missing n (by omega)]; rfl
      rw [ih tail (fun i h => missing i (by omega))]
      cases Front.lay st n v <;> rfl

/-- Even a singleton tuple spends depth before reaching its item,
although the two final layouts can be equal. -/
private theorem tupleDepth {cs : List Check.Ty} {t : Check.Ty}
    (item : t ∈ cs)
    (same : ∀ i, Front.lay st i (.tuple cs) = Front.lay st i t) :
    Front.lay st n (.tuple cs) = none := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => rfl
    | succ n =>
      have miss : Front.layAll st n cs = none := missingItem item fun i h =>
        (same i).symm.trans (ih i (by omega))
      rw [Front.lay,miss]; rfl

/-- The component and operand cannot share a recording address.
Agreement there would give identical layout results at every
depth, contradicting the successful layout of the tuple. -/
theorem Visit.tupleFresh {x j pos v σ k cs}
    (here : Visit rs (d+1) b (.mk (.component x j pos) s) w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs)
    (base : ProjectionBase c d b x v mid depth k σ)
    (ty : v.ty = .tuple cs) (item : cs[j]? = some raw.ty) :
    (some (c.unit,s.lo,s.hi) != some (c.unit,x.sp.lo,x.sp.hi)) = true := by
  apply bne_iff_ne.mpr
  intro eq
  obtain ⟨lo,hi⟩ := Prod.mk.inj (Prod.mk.inj (Option.some.inj eq)).2
  have read : c.checkTy s = .ok (.tuple cs) := by
    have hit := base.read.trans (congrArg some ty)
    unfold Cx.checkTy Cx.tyAtRec
    unfold Cx.tyAtRec at hit
    rw [lo,hi,hit]; rfl
  have ok := (BodyStmt.TypeWrite.read here.effective here.frame.recording
    (here.survives selected trivial) read).1
  obtain ⟨_,_,meet⟩ := here.recorded
  obtain ⟨accepts,eq⟩ := BodyExpr.expectedResult meet
  have compat : Check.compatible raw.ty result.ty = true := by
    rw [eq]
    cases w with
    | none => exact BodyStmt.TypeWrite.compatibleSelf _
    | some t => exact BodyStmt.TypeWrite.coerced (accepts t rfl)
  have miss : Front.lay c.st Front.layDepth (.tuple cs) = none :=
    tupleDepth (List.mem_of_getElem? item) fun _ =>
      (BodyExpr.compatibleLayout ok).trans (BodyExpr.compatibleLayout compat).symm
  rw [← ty,base.layout] at miss
  contradiction

/-- The tuple operand has its own conversion address. Even under
a marked projection, its actual pair must have the operand layout. -/
theorem Visit.tupleDestination {x j pos v σ k dst}
    (here : Visit rs (d+1) b (.mk (.component x j pos) s) w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs)
    (base : ProjectionBase c d b x v mid depth k σ)
    (hit : c.wantAtRec c.unit x.sp = some dst) :
    ConversionPair v.ty dst ∧ Front.lay c.st Front.layDepth dst = some σ ∧
      PartsAt c 64 v.ty dst σ := by
  obtain ⟨a,same,job,_⟩ := contextOf (scanCx c)
  have site := scannedValueSite same ((job _ _ _).mpr base.scan)
  have read : c.checkTy x.sp = .ok v.ty := by rw [Cx.checkTy,base.read]; rfl
  have pair := here.slotPair selected trivial (ValueSlot.here base.run).component site hit read
  have layout := (BodyExpr.compatibleLayout pair.compatible).symm.trans base.layout
  exact ⟨pair,layout,PartsAt.ofSite site base.read hit layout⟩

/-- Re-enter a conversion when the current marker differs from
this address. The marker can belong to an enclosing projection. -/
theorem PartsAt.convert {k src dst}
    (parts : PartsAt c 64 src dst τ)
    (stored : c.tyAtRec c.unit s = some src) (hit : c.wantAtRec c.unit s = some dst)
    (layout : Front.lay c.st Front.layDepth dst = some τ)
    (fresh : (c.met != some (c.unit,s.lo,s.hi)) = true)
    (inner : ∃ a, tr n Φ Γ {c with met := some (c.unit,s.lo,s.hi)} (.mk k s) = .ok ⟨τ,a⟩) :
    ∃ a, tr (n+1) Φ Γ c (.mk k s) = .ok ⟨τ,a⟩ := by
  obtain ⟨a,run⟩ := inner
  rw [tr.eq_def]
  simp only [hit,fresh,stored,↓reduceIte]
  by_cases scalar : dst == .nat
  · have eq := eq_of_beq scalar
    subst dst
    change some Ty.int = some τ at layout
    cases layout
    obtain ⟨z,ok⟩ := natField (c.temp "n") a
    exact ⟨z,by simp [run,ok,Tm.at?,Tm.cast,Bind.bind,Except.bind,pure,Except.pure]⟩
  obtain ⟨z,ok⟩ := parts.meet a
  exact ⟨z,by simp only [run,scalar,Bool.false_eq_true,↓reduceIte,ok,Bind.bind,Except.bind]⟩

/-- An unannotated set literal cannot be a nominal receiver or a
tuple. In particular the empty literal has no expected type here. -/
theorem ProjectionBase.ready {x v σ k mark}
    (base : ProjectionBase c d b x v mid depth k σ)
    (other : ∀ t, v.ty ≠ .set t)
    (term : ∃ a, tr k Φ Γ {c with met := mark} x = .ok ⟨σ,a⟩) :
    BodyExpr.Ready k Φ Γ {c with met := mark} x σ := by
  refine BodyExpr.readyOfValue ?_ term
  obtain ⟨kind,pos⟩ := x
  rintro ⟨xs,rfl⟩
  obtain ⟨i,r,m,_,trace⟩ := BodyExpr.traceExpr base.run
  have body := trace.body
  cases i with
  | zero => rw [Check.exprBodyAt] at body; contradiction
  | succ i =>
    cases xs with
    | nil =>
      rw [Check.exprBodyAt.eq_def] at body
      simp only [Expr.k,List.isEmpty_nil,↓reduceIte] at body
      contradiction
    | cons x xs =>
      obtain ⟨_,t,_,ty,_⟩ := BodyExpr.setRun body
      exact other t (by rw [trace.resultEq]; exact ty)

/-- The smaller call translates the operand at its own address
only when the checker recorded a destination there. -/
theorem Visit.tupleArgument {x j pos v σ k cs}
    (here : Visit rs (d+1) b (.mk (.component x j pos) s) w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs)
    (base : ProjectionBase c d b x v mid depth k σ)
    (ty : v.ty = .tuple cs) (item : cs[j]? = some raw.ty)
    (inner : let sp := if (c.wantAtRec c.unit x.sp).isSome then x.sp else s
      ∃ a, tr (k - BodyLimits.Failure.charge c x.sp) Φ Γ
        {c with met := some (c.unit,sp.lo,sp.hi)} x = .ok ⟨σ,a⟩) :
    BodyExpr.Ready k Φ Γ {c with met := some (c.unit,s.lo,s.hi)} x σ := by
  apply base.ready (fun t => by rw [ty]; intro h; contradiction)
  cases hit : c.wantAtRec c.unit x.sp with
  | none => simpa only [BodyLimits.Failure.charge,hit,Option.isSome_none,
      Bool.false_eq_true,↓reduceIte,Nat.sub_zero] using inner
  | some dst =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (valueRoom base.scan).2)
    obtain ⟨kind,p⟩ := x
    obtain ⟨_,layout,_⟩ := here.tupleDestination selected base hit
    obtain ⟨a,same,job,_⟩ := contextOf (scanCx c)
    have site := scannedValueSite same ((job _ _ _).mpr base.scan)
    have parts : PartsAt {c with met := some (c.unit,s.lo,s.hi)} 64 v.ty dst σ :=
      PartsAt.ofSite (c := {c with met := some (c.unit,s.lo,s.hi)}) (s := p)
        site base.read hit layout
    refine parts.convert base.read hit layout (here.tupleFresh selected base ty item) ?_
    change c.wantAtRec c.unit p = some dst at hit
    simpa only [Expr.sp,BodyLimits.Failure.charge,hit,Option.isSome_some,↓reduceIte,
      Nat.succ_sub_one] using inner

/-- A local tuple operand reads the path resolution even when
its own destination changes both the marker and the value budget. -/
theorem Visit.tupleLocal {p x j pos v σ k cs}
    (here : Visit rs (d+1) b (.mk (.component (.mk (.path p) x) j pos) s)
      w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs)
    (base : ProjectionBase c d b (.mk (.path p) x) v mid depth k σ)
    (ty : v.ty = .tuple cs) (item : cs[j]? = some raw.ty)
    (seen : LocalPath b p) :
    BodyExpr.Ready k Φ Γ {c with met := some (c.unit,s.lo,s.hi)} (.mk (.path p) x) σ := by
  apply here.tupleArgument selected base ty item
  dsimp only [Expr.sp]
  apply (here.localBase (Φ := Φ) selected (.inr ⟨_,_,rfl⟩) base seen ?_).1
  by_cases plain : c.wantAtRec c.unit x = none
  · exact .inl plain
  right
  simp [Option.isSome_iff_ne_none,plain]

/-- A tuple-valued self expression uses the receiver slot even if
the checker recorded a destination at the operand's address. -/
theorem Visit.tupleSelf {x j pos v σ k cs}
    (here : Visit rs (d+1) b (.mk (.component (.mk .selfValue x) j pos) s)
      w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs)
    (base : ProjectionBase c d b (.mk .selfValue x) v mid depth k σ)
    (ty : v.ty = .tuple cs) (item : cs[j]? = some raw.ty) :
    BodyExpr.Ready k Φ Γ {c with met := some (c.unit,s.lo,s.hi)} (.mk .selfValue x) σ := by
  apply here.tupleArgument selected base ty item
  dsimp only [Expr.sp]
  apply (base.selfInner (Φ := Φ) here.frame.scope ?_).1
  by_cases plain : c.wantAtRec c.unit x = none
  · exact .inl plain
  right
  simp [Option.isSome_iff_ne_none,plain]

theorem Visit.directTuple {x j pos v σ k cs}
    (here : Visit rs (d+1) b (.mk (.component x j pos) s) w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs)
    (base : ProjectionBase c d b x v mid depth k σ)
    (ty : v.ty = .tuple cs) (item : cs[j]? = some raw.ty) (direct : DirectOperand b x) :
    BodyExpr.Ready k Φ Γ {c with met := some (c.unit,s.lo,s.hi)} x σ := by
  cases direct with
  | self => exact here.tupleSelf selected base ty item
  | path seen => exact here.tupleLocal selected base ty item seen

/-- An enclosing form has no literal shortcut in trAt. Recover its
translation when a caller has already paid this span's conversion. -/
theorem Enclosing.more {k} (kind : Enclosing k)
    (inner : ∃ a, tr n Φ Γ c (.mk k s) = .ok ⟨τ,a⟩) :
    BodyExpr.Ready (n+1) Φ Γ c (.mk k s) τ := by
  obtain ⟨a,run⟩ := (BodyExpr.readyOfValue (by
    rintro ⟨_,eq⟩
    change k = .set _ at eq
    subst k
    contradiction) inner).2
  have lifted := Fuel.atType (k' := n+2) (by omega) run
  refine ⟨?_,a,lifted⟩
  simp only [trAt.eq_def] at lifted
  split at lifted
  · rename_i eq; cases eq; contradiction
  · rename_i eq; cases eq; contradiction
  · rename_i eq; cases eq; contradiction
  cases value : tr (n+1) Φ Γ c (.mk k s) with
  | error err => rw [value] at lifted; contradiction
  | ok t =>
    obtain ⟨ty,term⟩ := t
    simp only [value,Bind.bind,Except.bind,STm.at,Tm.at?] at lifted
    split at lifted
    · rename_i same
      subst ty
      exact ⟨term,rfl⟩
    contradiction

/-- Reassemble the translator's conversion wrapper from its marked
recursive call. Scalar Nat and nested conversions share the same
destination proof and consume a single translation step. -/
theorem Visit.converted {k dst}
    (here : Visit rs d b (.mk k s) w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs) (kind : Enclosing k)
    (hit : c.wantAtRec c.unit s = some dst)
    (inner : ∃ a, tr n Φ Γ {c with met := some (c.unit,s.lo,s.hi)} (.mk k s) = .ok ⟨τ,a⟩) :
    BodyExpr.Ready (n+1) Φ Γ c (.mk k s) τ := by
  by_cases same : c.met = some (c.unit,s.lo,s.hi)
  · rw [← same] at inner
    exact kind.more inner
  apply BodyExpr.readyOfValue
  · rintro ⟨es,eq⟩
    change k = .set es at eq
    subst k
    contradiction
  obtain ⟨src,stored,_,layout,parts⟩ := here.conversionParts selected kind hit
  exact parts.convert stored hit layout (by simpa using same) inner

/-- A stored self projection needs no recursive translation
hypothesis, even if the projected field has a destination. -/
theorem Visit.convertedSelfField {x f dst}
    (here : Visit rs (d+1) b (.mk (.field (.mk .selfValue x) f) s)
      w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs)
    (scan : Scanned depth (scanCx c) n (.value (.mk (.field (.mk .selfValue x) f) s)))
    (hit : c.wantAtRec c.unit s = some dst) :
    DerivedRun d b (.mk .selfValue x) f raw mid ∨
      BodyExpr.Ready n Φ Γ c (.mk (.field (.mk .selfValue x) f) s) τ := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (valueRoom scan).2)
  refine (here.markedField (Φ := Φ) selected scan hit ?_).imp_right
    (here.converted selected trivial hit)
  intro _ _ v σ id base ty
  exact (base.selfValue (Φ := Φ) (mark := some (c.unit,s.lo,s.hi)) here.frame.scope
    (here.receiverPlain selected base ty)).2

/-- At an enclosing visit the effective source of a recorded
conversion is eligible, even when the lookups use different tables. -/
theorem Visit.convertible {t}
    (here : Visit rs d b e w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs) (kind : Enclosing e.k)
    (hit : c.wantAtRec c.unit e.sp ≠ none)
    (read : c.checkTy e.sp = .ok t) : ConversionSource t := by
  obtain ⟨_,eq⟩ := Option.ne_none_iff_exists'.mp hit
  exact (here.conversionPair selected kind eq read).source

theorem Visit.conversionRead
    (here : Visit rs d b e w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs)
    (hit : c.wantAtRec c.unit e.sp ≠ none) (kind : Enclosing e.k) :
    ∃ t, c.checkTy e.sp = .ok t ∧ ConversionSource t := by
  obtain ⟨_,eq⟩ := Option.ne_none_iff_exists'.mp hit
  obtain ⟨_,stored,pair,_⟩ := here.destination selected kind eq
  exact ⟨_,by rw [Cx.checkTy,stored]; rfl,pair.source⟩

theorem Visit.structPlain {p args gs base}
    (here : Visit rs (d+1) b (.mk (.struct p args gs base) s) w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs)
    (scan : Scanned depth (scanCx c) n (.value (.mk (.struct p args gs base) s))) : c.wantAtRec c.unit s = none := by
  apply Classical.byContradiction
  intro hit
  obtain ⟨_,ty⟩ := here.scannedOwner selected scan
  exact nominalSource (here.convertible selected trivial hit (here.readDef selected trivial ty))

/-- For records and variants the checker supplies the owner,
field order, spread and conversion information at the original visit. -/
theorem Visit.scannedStruct {p args gs base}
    (here : Visit rs (d+1) b (.mk (.struct p args gs base) s) w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs)
    (fits : n ≤ fuel)
    (scan : Scanned depth (scanCx c) n (.value (.mk (.struct p args gs base) s)))
    (smaller : ∀ {Δ cx}, SmallerValues rs Φ Δ cx d) :
    BodyExpr.Ready n Φ Γ c (.mk (.struct p args gs base) s) τ := by
  cases d with
  | zero =>
    have checked := here.body
    rw [Check.exprBodyAt.eq_def] at checked
    dsimp only [Expr.k] at checked
    rw [Check.structExprAt] at checked
    contradiction
  | succ d =>
    exact here.orderedStruct selected (here.structPlain selected scan) fits scan smaller

/-- A recorded destination spends one unit from both budgets.
The prefix proof and each child use the resulting caller context. -/
theorem Visit.tupleReady {xs}
    (here : Visit rs (d+1) b (.mk (.tuple xs) s) w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs) (fits : n ≤ fuel)
    (scan : Scanned depth (scanCx c) n (.value (.mk (.tuple xs) s)))
    (go : ∀ {mark i a x t p m v z σ k f}, x ∈ xs → d = i+2 → k < n →
      Visit rs i a x t p m v z f Γ {c with met := mark} σ → k ≤ f →
      Scanned (depth-1) (scanCx c) k (.value x) →
      BodyExpr.Ready k Φ Γ {c with met := mark} x σ) :
    BodyExpr.Ready n Φ Γ c (.mk (.tuple xs) s) τ := by
  cases target : c.wantAtRec c.unit s with
  | none =>
    refine scannedTuple here fits scan target tuplePrefixScope ?_
    intro i a x t p m v z σ k pathFuel mem eq lt room sub child
    exact (go (mark := c.met) mem eq lt sub room child).1
  | some dst =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (valueRoom scan).2)
    obtain ⟨fuel,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
    apply here.converted selected trivial target
    refine (ValueEntry.marked target).tupleTerm (fuel := fuel) here (by omega) scan tuplePrefixScope ?_
    intro i a x t p m v z σ k pathFuel mem eq lt room sub child
    exact (go (mark := some (c.unit,s.lo,s.hi)) mem eq (by omega) sub room child).1

open BodyStmt.MatchRhs.Sibling (Route)

/-- Replay a translated queue position against its source row. A
skipped conditional and a disjunction each consume one queue step. -/
theorem QueueAt.route {σ : Ty} {t : Check.Ty} {xs : Arms} {k : Nat} {input : Open Φ σ} {queue : Arms}
    (path : QueueAt c t input n xs k queue) :
    ∀ {p body pos}, _root_.Surface.Arm.mk p body pos ∈ queue →
      ∀ {leaf j}, Route leaf j k p →
        ∃ orig, _root_.Surface.Arm.mk orig body pos ∈ xs ∧ Route leaf j n orig := by
  induction path with
  | start =>
    intro p body pos mem leaf j route
    exact ⟨p,mem,route⟩
  | expand _ ih =>
    intro p body pos mem leaf j route
    rcases List.mem_append.mp mem with head | tail
    · obtain ⟨q,pick,eq⟩ := List.mem_map.mp head
      cases eq
      exact ih (.head _) (.expand pick route)
    exact ih (List.mem_cons_of_mem _ tail) (.skip route)
  | next _ _ _ _ ih =>
    intro p body pos mem leaf j route
    exact ih (List.mem_cons_of_mem _ mem) (.skip route)

open BodyHistory BodyStmt.MatchRhs in
private theorem Visit.armFacts {caller : Cx} {mark xs v u}
    (here : Visit rs (d+1) b (.mk (.match_ e xs) s) w raw mid result after fuel Γ caller τ)
    (selected : BodyLimits.roots st = .ok rs)
    (context : c = {caller with met := mark})
    (expr : (Check.exprAt d e none).run b = .ok (v,u)) :
    BodyExpr.ArmSchedule d xs v.ty s u w raw mid ∧ BodyStmt.RhsIndices u w ∧
    Index.Good (Index.extent u) v.ty ∧ Pass.Tables mid c.st ∧
    BodyStmt.Guard.Registry c.st ∧ ConstructorNames c.st v.ty ∧ c.st.opaqueTys = [] ∧
    c.unit < c.st.units.size ∧ fuel ≤ d ∧ u.cur = c.unit ∧ ReflectsLocals u c := by
  obtain ⟨_,_,test,schedule⟩ := BodyExpr.matchRun here.body
  rw [expr] at test
  cases test
  obtain ⟨state,ty⟩ := BodyExpr.matchIndices (here.path.index selected) expr
  obtain ⟨_,_,hc⟩ := here.checked
  obtain ⟨history⟩ := checkedHistory hc
  obtain ⟨unit,room⟩ := here.path.room hc selected
  have registry := BodyStmt.Guard.registered history selected
  have names : ConstructorNames st v.ty := (Tags.checked hc).names v.ty
  have clear := Pass.noOpaque history
  rw [← here.finalState] at unit registry names clear
  subst c
  exact ⟨schedule,state,ty,here.tables selected,registry,names,clear,unit,by omega,
    (BodyExpr.exprPreserves expr).2.1.trans here.frame.unit,
    (here.path.reflectsLocals selected here.clear).restore (BodyExpr.exprPreserves expr).1⟩

open BodyStmt.MatchRhs in
/-- A flat branch uses the row selected by the successful constructor
probe. The installed field names are the ones visible to its body. -/
theorem ValueChain.payloadRow {caller : Cx} {mark xs v u cs pts env ctor p rest binds body}
    (selected : BodyLimits.roots st = .ok rs)
    (here : Visit rs (d+1) b (.mk (.match_ e xs) s) w raw mid result after fuel Γ caller τ)
    (context : c = {caller with met := mark}) (fits : n+2 ≤ fuel)
    (expr : (Check.exprAt d e none).run b = .ok (v,u))
    (table : c.ctorInfo v.ty = .ok cs) (flat : flatNames c v.ty xs = true)
    (path : ValueChain c n xs Γ (cs.zip pts) env ((ctor,p)::rest))
    (hit : ctorArm ctor.1 (ctor.2.map c.patternField) n xs = .ok (binds,body)) :
    ∃ pat pos a m hint last, _root_.Surface.Arm.mk pat body pos ∈ xs ∧
      patBinds ctor.1 (ctor.2.map c.patternField) n pat = some (.ok binds) ∧
      BodyExpr.RowAt d xs v.ty raw.ty u w pat body a m hint ∧
      BodyExpr.FieldWrites ctor.2 binds a last ∧ BodyExpr.Exports last m ∧
      ReflectsLocals m (binds.foldl (fun scope item => scope.bind item.2) c) := by
  obtain ⟨schedule,state,ty,tables,registry,names,clear,unit,room,home,before⟩ :=
    here.armFacts selected context expr
  have mem : ctor ∈ cs := (List.of_mem_zip (path.member _ (.head _))).1
  obtain ⟨pat,pos,a,m,hint,last,member,pick,row,writes,out,back⟩ :=
    schedule.selectedFlat state.1 ty state.2 tables home registry unit clear names
      (by omega) table flat mem hit
  exact ⟨pat,pos,a,m,hint,last,member,pick,row,writes,out,back before⟩

theorem ValuePath.matchSpace (path : ValuePath rs Γ c d b e w fuel)
    (selected : BodyLimits.roots st = .ok rs) : BodyStmt.MatchSpace c := by
  induction path with
  | predicate site | returned site _ _ | rhs site _ | guard site =>
    obtain ⟨_,_,hc⟩ := site.checked
    obtain ⟨history⟩ := BodyHistory.checkedHistory hc
    exact site.matchScope (by rw [site.finalState]; exact BodyStmt.MatchRhs.Tags.checked hc)
      (site.path.matchBounds history selected).1
  | computed _ _ _ _ ih => exact ih.deeper
  | scrutinee _ _ ih | markedField _ _ _ ih | markedGetter _ _ _ ih
  | markedComponent _ _ ih | element _ _ _ _ ih =>
    exact ⟨ih.tags,ih.unit,⟨ih.scope.active,ih.scope.separate,ih.scope.spare,
      ih.scope.self,ih.scope.locals,ih.scope.flat⟩,ih.unused⟩
  | _ => assumption

/-- Sum suffixes and the selected payload preserve all caller reads,
even below a computed spread with its own temporary. -/
theorem ValueChain.keep {caller : Cx} {mark xs cs env tail k} {role : String}
    (source : ValuePath rs Γ caller d b e w fuel)
    (selected : BodyLimits.roots st = .ok rs)
    (context : c = {caller with met := mark})
    (path : ValueChain c k xs Γ cs env tail)
    (kind : role = "ignore" ∨ role = "p") (ty : Ty) :
    BodyStmt.Preserves c Γ (env.extend (generated role) ty) := by
  have chain : BodyExpr.ChainEnv Γ env := by
    induction path with
    | start => exact .root
    | next _ _ ih => exact .next ih
  have scope := (source.matchSpace selected).scope
  subst c
  exact chain.keep (c := caller) scope role kind ty

private theorem Visit.rowFrame {caller : Cx} {mark xs v u pat body a m hint}
    (here : Visit rs (d+1) b (.mk (.match_ e xs) s) w raw mid result after fuel Γ caller τ)
    (context : c = {caller with met := mark})
    (expr : (Check.exprAt d e none).run b = .ok (v,u))
    (row : BodyExpr.RowAt d xs v.ty raw.ty u w pat body a m hint) :
    BodyStmt.Frame a Γ c := by
  obtain ⟨_,_,_,q,_,_,pre,_,enter⟩ := row.start
  obtain ⟨lex,unit,owner,record,_⟩ := pre.restore
  obtain ⟨same,home,key,on,_⟩ := BodyExpr.exprPreserves expr
  subst c
  have atQ : BodyStmt.Frame q Γ caller := by
    refine ⟨unit.trans (home.trans here.frame.unit),owner.trans (key.trans here.frame.owner),
      here.frame.active,record.trans (on.trans here.frame.recording),?_,?_⟩
    · rw [lex,same]; exact here.frame.scope.receiver
    · rw [lex,same]; exact here.frame.scope.visible
  cases enter
  exact ⟨atQ.unit,atQ.owner,atQ.active,atQ.recording,⟨atQ.scope.receiver,atQ.scope.visible⟩⟩

open BodyStmt.MatchRhs.Sibling in
/-- Reconcile the ordered translator's actual result with the checker's
source row, including retries that bind a later alternative. -/
theorem QueueAt.orderedRow {caller : Cx} {mark xs k p body pos rest v u σ} {r : PRes Φ}
    (selected : BodyLimits.roots st = .ok rs)
    (here : Visit rs (d+1) b (.mk (.match_ e xs) s) w raw mid result after fuel Γ caller τ)
    (context : c = {caller with met := mark}) (fits : n ≤ fuel)
    (expr : (Check.exprAt d e none).run b = .ok (v,u))
    (layout : Front.lay c.st Front.layDepth v.ty = some σ)
    (path : QueueAt c.deeper v.ty (fun _ => varAt (Φ := Φ) (c.temp "ms") σ)
      n xs (k+1) (.mk p body pos :: rest))
    (scan : BodyLimits.pattern c false k v.ty p = .ok ())
    (hit : matchPat .testing k c.deeper p v.ty σ (fun _ => varAt (c.temp "ms") σ) = .ok r) :
    ∃ orig a m hint, _root_.Surface.Arm.mk orig body pos ∈ xs ∧ Route p k n orig ∧
      BodyExpr.RowAt d xs v.ty raw.ty u w orig body a m hint ∧
      BodyStmt.Frame m (BodyStmt.letEnv r.lets (Γ.extend (c.temp "ms") σ)) r.cx ∧
      ReflectsLocals m r.cx := by
  obtain ⟨orig,mem,route⟩ := path.route (.head _) .here
  obtain ⟨schedule,state,ty,tables,registry,_,clear,unit,room,home,before⟩ :=
    here.armFacts selected context expr
  obtain ⟨a,m,hint,row,indices⟩ :=
    BodyStmt.MatchRhs.checkedRow schedule state.1 ty state.2 tables mem
  have start := here.rowFrame context expr row
  have scope := (here.path.matchSpace selected).scope
  have fresh : BodyExpr.MatchScope c := by
    rw [context]
    exact ⟨scope.active,scope.separate,scope.spare,scope.self,scope.locals,scope.flat⟩
  have unused : c.temp "ms" ∉ c.live := by
    rw [context]
    exact (here.path.matchSpace selected).unused _
  have kept : BodyStmt.Frame a (Γ.extend (c.temp "ms") σ) c := by
    apply start.preserve
    intro x live
    have ne : x ≠ c.temp "ms" := fun eq => unused (eq ▸ live)
    simp [TyEnv.extend,ne]
  have opened : BodyStmt.Frame a (Γ.extend (c.temp "ms") σ) c.deeper :=
    ⟨kept.unit,kept.owner,kept.active,kept.recording,⟨kept.scope.receiver,kept.scope.visible⟩⟩
  obtain ⟨_,_,_,_,_,_,_,_,entered⟩ := row.start
  have empty : locals a = [] := by cases entered; rfl
  obtain ⟨_,run⟩ := row.pattern
  obtain ⟨j,_,_,_,origin,blank,check,look,agree⟩ := route.checked empty run (by omega)
    indices.state indices.input start.unit indices.tables registry unit clear scan
  obtain ⟨initial,exported⟩ := installed run origin blank empty
    ((patternFrame check).1.trans (origin.trans (patternFrame run).1.symm)) agree
  obtain ⟨r',matched,ok⟩ := BodyStmt.Guard.checked c j check look (c := c.deeper)
    (v := fun _ => varAt (Φ := Φ) (c.temp "ms") σ)
    rfl rfl layout (BodyExpr.msProtected c) BodyStmt.Guard.variableRead scan
  rw [hit] at matched
  cases matched
  obtain ⟨post,_⟩ := ok.postAt (some a.body.scopes.tail)
    (initial.frame opened) fresh.separate fresh.spare.deeper
  exact ⟨orig,a,m,hint,mem,route,row,exported.frame post,row.orderedLocals before route (by omega)
    indices home registry unit clear (.inl rfl) layout scan hit⟩

/-- Both directions of the body scope refer to the same selected row.
The payload slot and the field lets are installed in translation order. -/
theorem ValueChain.payloadFrame {caller : Cx} {mark xs v u cs pts env ctor p rest binds body ts}
    (selected : BodyLimits.roots st = .ok rs)
    (here : Visit rs (d+1) b (.mk (.match_ e xs) s) w raw mid result after fuel Γ caller τ)
    (context : c = {caller with met := mark}) (fits : n+2 ≤ fuel)
    (expr : (Check.exprAt d e none).run b = .ok (v,u))
    (table : c.ctorInfo v.ty = .ok cs) (flat : flatNames c v.ty xs = true)
    (path : ValueChain c n xs Γ (cs.zip pts) env ((ctor,p)::rest))
    (hit : ctorArm ctor.1 (ctor.2.map c.patternField) n xs = .ok (binds,body))
    (fields : ctor.2.mapM (c.lay ·.ty) = .ok ts) (slot : p = Front.payloadTy ts) :
    let x := if binds.isEmpty then generated "ignore" else generated "p"
    let pair := fieldLets (Φ := Φ) c ts x binds
    ∃ pat a m hint, BodyExpr.RowAt d xs v.ty raw.ty u w pat body a m hint ∧
      BodyStmt.Ready pair.1 (env.extend x p) ∧
      BodyStmt.Frame m (BodyStmt.letEnv pair.1 (env.extend x p)) pair.2 ∧
      ReflectsLocals m pair.2 ∧ pair.2.st = st := by
  obtain ⟨pat,pos,a,m,hint,last,_,_,row,writes,out,back⟩ :=
    path.payloadRow selected here context fits expr table flat hit
  have frame := here.rowFrame context expr row
  have sep : BodyStmt.Separate c := by rw [context]; exact (here.path.matchSpace selected).scope.separate
  have state : c.st = st := by rw [context]; exact here.finalState
  let role := if binds.isEmpty then "ignore" else "p"
  have kind : role = "ignore" ∨ role = "p" := by unfold role; split <;> simp
  have keep := path.keep here.path selected context kind p
  have read : env.extend (generated role) p (generated role) = some (Front.tupTy ts) := by
    cases ts <;> simp [TyEnv.extend,slot,Front.payloadTy,Front.tupTy]
  obtain ⟨ready,installed,same⟩ :=
    writes.install (Φ := Φ) fields (frame.preserve keep) sep read
  have name : (if binds.isEmpty then generated "ignore" else generated "p") = generated role := by
    unfold role; split <;> rfl
  dsimp only
  rw [name]
  exact ⟨pat,a,m,hint,row,ready,out.frame installed,back,same.trans state⟩

private theorem booleanLiteralCheck {x : Bool}
    (run : (Check.exprAt d (.mk (.bool x) s) w).run b = .ok (result,after)) :
    result.ty = .bool ∧ (∀ t, w = some t → t = .bool) := by
  obtain ⟨i,v,z,_,trace⟩ := BodyExpr.traceExpr run
  have body := trace.body
  cases i with
  | zero => rw [Check.exprBodyAt] at body; contradiction
  | succ i =>
    rw [Check.exprBodyAt.eq_def] at body
    change Except.ok (ε := Check.Diag) (({ ty := .bool } : V),b) = .ok (v,z) at body
    cases body
    rw [trace.resultEq]
    cases w with
    | none => exact ⟨rfl,by simp⟩
    | some t =>
      have ok : Check.compatible .bool t = true := trace.accepts t rfl
      rw [Check.compatible.eq_def] at ok
      have eq : t = .bool := by cases t <;> first | rfl | contradiction
      subst t
      exact ⟨rfl,by simp⟩

/-- A literal keeps its Boolean type whether the arm determines the
result or is checked against another arm's inferred type. -/
theorem booleanLiteralResult {x : Bool}
    (run : (Check.exprAt d (.mk (.bool x) s) w).run b = .ok (result,after)) :
    result.ty = .bool :=
  (booleanLiteralCheck run).1

/-- A selected row's child pays both recording wrappers. Retain
the same layout before and after its own expected-type conversion. -/
def ArmTrace (st : St) (d : Nat) (m : St) (body : SExpr) (hint : Option Check.Ty)
    (τ : Ty) : Prop :=
  ∃ i r z v out, d = i+2 ∧ BodyExpr.Trace i m body hint r z v out ∧
    Front.lay st Front.layDepth r.ty = some τ ∧ Front.lay st Front.layDepth v.ty = some τ

theorem Visit.armTrace {xs input u pat body a m hint}
    (here : Visit rs (d+1) b (.mk (.match_ e xs) s) w raw mid result after fuel Γ c τ)
    (row : BodyExpr.RowAt d xs input raw.ty u w pat body a m hint) :
    ArmTrace st d m body hint τ := by
  obtain ⟨y,out,run,lay⟩ := row.body
  obtain ⟨i,r,z,level,trace⟩ := BodyExpr.traceExpr run
  have target := (lay st Front.layDepth).trans here.rawLayout
  exact ⟨i,r,z,y,out,level,trace,trace.intrinsicLayout.trans target,target⟩

open BodyLimits.Failure in
/-- A path body can use the scan at the arm's caller. Local resolution
reads only the context, and a constant opens its own declaration source. -/
theorem armPathScan {a : BodyLimits.ScanCx} {p : _root_.Surface.Path}
    (same : a.toCx = scanCx c)
    (passed : expected depth a n (.mk (.path p) s) = .ok ()) :
    ∃ k, n = k+2 ∧ Scanned depth (scanCx c) (k+1) (.value (.mk (.path p) s)) := by
  have regular : immediate a (.mk (.path p) s) = false := by
    simp only [immediate,_root_.Surface.Expr.k]
    split <;> first | contradiction | rfl
  obtain ⟨j,k,rfl,rfl,child⟩ := expectedValueStart passed regular
  obtain ⟨sc,base,jobs,_⟩ := contextOf (scanCx c)
  refine ⟨k,rfl,(jobs _ _ _).mp ?_⟩
  obtain ⟨site,room⟩ := valueSite child
  have eq := base.trans same.symm
  have clean : BodyLimits.site sc s = .ok () := by rw [eq]; exact site
  have paid : charge sc s < k+1 := by rw [eq]; exact room
  rw [BodyLayout.PathVisit.Form.plain.run (s := s) site room] at child
  rw [BodyLayout.PathVisit.Form.plain.run (s := s) clean paid]
  cases sc
  cases a
  cases eq
  exact child

open BodyLimits.Failure in
/-- A checked receiver body uses only the caller's tables. The
expected wrapper and conversion charge leave positive read fuel. -/
theorem armSelfScan {a : BodyLimits.ScanCx}
    (same : a.toCx = scanCx c)
    (passed : expected depth a n (.mk .selfValue s) = .ok ()) :
    ∃ k, n = k+2 ∧ charge c s < k+1 ∧
      Scanned depth (scanCx c) (k+1) (.value (.mk .selfValue s)) := by
  have regular : immediate a (.mk .selfValue s) = false := by
    simp only [immediate,_root_.Surface.Expr.k]
    split <;> first | contradiction | rfl
  obtain ⟨j,k,rfl,rfl,child⟩ := expectedValueStart passed regular
  have paid := (valueSite child).2
  rw [same] at paid
  refine ⟨k,rfl,paid,?_⟩
  change (BodyLimits.site a.toCx s >>= fun _ => BodyLimits.budget a.toCx s
    (k+1 - charge a.toCx s) "expression" >>= fun _ => Except.ok ()) = .ok () at child
  rw [same] at child
  exact child

open BodyHistory.Pass in
/-- Follow the checker's actual inference order from a body exit
through the remaining arms, exhaustiveness and the enclosing visit. -/
theorem Visit.armDuring {xs v u pat body a m hint y out}
    (here : Visit rs (d+1) b (.mk (.match_ e xs) s) w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs)
    (expr : (Check.exprAt d e none).run b = .ok (v,u))
    (row : BodyExpr.RowAt d xs v.ty raw.ty u w pat body a m hint)
    (run : (Check.exprAt d body hint).run m = .ok (y,out)) :
    During out c.st := by
  obtain ⟨_,_,test,schedule⟩ := BodyExpr.matchRun here.body
  rw [expr] at test
  cases test
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,leave,later,finish⟩ := row.suffix schedule run
  exact (BodyHistory.Pass.Safe.leave.progress (b := true) leave).during.trans
    (later.interval.trans (((BodyHistory.Pass.Safe.exhaustive _ _ _).progress (b := true) finish).during.trans
      (here.during selected)))

open BodyExpr.Lexical in
private theorem prefixRecording {xs t is q hint}
    (pre : BodyExpr.Prefix d xs t b is w q hint) : recording q = recording b := by
  induction pre with
  | nil => rfl
  | cons enter pattern body leave _ ih =>
    have pat := ((BodyExpr.Lexical.step d).patternAt _ _ _ _ ⟨rfl,rfl⟩ pattern).2
    have child := ((BodyExpr.Lexical.step d).exprAt _ _ false _ ⟨rfl,rfl⟩ body).2
    cases enter
    cases leave
    exact ih.trans (child.trans pat)

open BodyExpr.Lexical in
/-- The recording mode at the arm exit is the mode of the enclosing
match, including after an inference prefix and a scope entry. -/
theorem Visit.armFree {xs v u pat body a m hint y out}
    (here : Visit rs (d+1) b (.mk (.match_ e xs) s) w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs)
    (expr : (Check.exprAt d e none).run b = .ok (v,u))
    (row : BodyExpr.RowAt d xs v.ty raw.ty u w pat body a m hint)
    (run : (Check.exprAt d body hint).run m = .ok (y,out))
    (off : (out.inMono || out.synthetic) = false) :
    ∀ site, c.st.monoRes.get? (c.key,site) = none := by
  obtain ⟨_,_,_,_,_,_,pre,_,entered⟩ := row.start
  obtain ⟨_,pattern⟩ := row.pattern
  have first := ((BodyExpr.Lexical.step d).exprAt _ _ false _ ⟨rfl,rfl⟩ expr).2
  have pat := ((BodyExpr.Lexical.step d).patternAt _ _ _ _ ⟨rfl,rfl⟩ pattern).2
  have child := ((BodyExpr.Lexical.step d).exprAt _ _ false _ ⟨rfl,rfl⟩ run).2
  have parent := ((BodyExpr.Lexical.step (d+3)).exprAt _ _ false _ ⟨rfl,rfl⟩ here.effective).2
  have same : recording after = recording out := by
    cases entered
    exact parent.trans (child.trans (pat.trans ((prefixRecording pre).trans first))).symm
  apply here.noShadow selected trivial
  exact (congrArg (fun flags => flags.2.1 || flags.2.2) same).trans off

open BodyLimits.Failure in
/-- The arm's checked result fixes both lookups in the installed
context. The scan may have started under the enclosing match marker. -/
theorem Visit.armBoolean {xs v u pat body a m hint y out mark} {cx : Cx} {sc : BodyLimits.ScanCx}
    (here : Visit rs (d+1) b (.mk (.match_ e xs) s) w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs)
    (expr : (Check.exprAt d e none).run b = .ok (v,u))
    (row : BodyExpr.RowAt d xs v.ty raw.ty u w pat body a m hint)
    (run : (Check.exprAt d body hint).run m = .ok (y,out)) (boolean : y.ty = .bool)
    (record : m.record = true)
    (caller : BodyStmt.caller cx = BodyStmt.caller {c with met := mark})
    (same : sc.toCx = scanCx c)
    (passed : expected depth sc n body = .ok ()) (regular : immediate sc body = false) :
    cx.tyAtRec cx.unit body.sp = some .bool ∧ cx.wantAtRec cx.unit body.sp = none := by
  obtain ⟨_,_,_,_,child⟩ := expectedValueStart passed regular
  have site := scannedValueSite same child
  obtain ⟨stored,plain⟩ := here.booleanSlot selected trivial (ValueSlot.arm expr row run record)
    run record boolean site
  exact ⟨(congrArg (fun q => q.tyAtRec q.unit body.sp) caller).trans stored,
    (congrArg (fun q => q.wantAtRec q.unit body.sp) caller).trans plain⟩

/-- Recover the recorded conversion in the installed arm context.
Caller equality leaves the local bindings and temporary depth free. -/
theorem Visit.armDestination {xs v u pat body a m hint Δ dst mark} {cx : Cx}
    (here : Visit rs (d+1) b (.mk (.match_ e xs) s) w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs)
    (expr : (Check.exprAt d e none).run b = .ok (v,u))
    (row : BodyExpr.RowAt d xs v.ty raw.ty u w pat body a m hint)
    (frame : BodyStmt.Frame m Δ cx)
    (caller : BodyStmt.caller cx = BodyStmt.caller {c with met := mark})
    (scan : Scanned depth (scanCx cx) n (.value body))
    (hit : cx.wantAtRec cx.unit body.sp = some dst) :
    ∃ src, cx.tyAtRec cx.unit body.sp = some src ∧ ConversionPair src dst ∧
      Front.lay cx.st Front.layDepth dst = some τ ∧ PartsAt cx 64 src dst τ := by
  obtain ⟨y,out,run,layout⟩ := row.body
  have saved : c.wantAtRec c.unit body.sp = some dst :=
    (congrArg (fun q => q.wantAtRec q.unit body.sp) caller.symm).trans hit
  have same : scanCx cx = scanCx c := by
    change scanCx (BodyStmt.caller cx) = scanCx c
    rw [caller]
    rfl
  rw [same] at scan
  obtain ⟨q,base,jobs,_⟩ := contextOf (scanCx c)
  have site := scannedValueSite base ((jobs _ _ _).mpr scan)
  have slot := ValueSlot.arm (s := s) expr row run frame.recording
  obtain ⟨src,stored,pair,target⟩ := here.slotDestination selected trivial slot run
    frame.recording ((layout st Front.layDepth).trans here.rawLayout) site saved
  have final : Front.lay cx.st Front.layDepth dst = some τ :=
    (congrArg (fun q => Front.lay q.st Front.layDepth dst) caller).trans target
  exact ⟨src,(congrArg (fun q => q.tyAtRec q.unit body.sp) caller).trans stored,pair,final,
    PartsAt.ofSite site stored saved final⟩

/-- Reinstall the destination around an arm body translated under its
own marker. When the caller already carries that marker, only the
expected translation needs lifting to the original budget. -/
theorem Visit.convertedArm {xs v u pat kind pos a m hint Δ dst mark} {cx : Cx}
    (here : Visit rs (d+1) b (.mk (.match_ e xs) s) w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs)
    (expr : (Check.exprAt d e none).run b = .ok (v,u))
    (row : BodyExpr.RowAt d xs v.ty raw.ty u w pat (.mk kind pos) a m hint)
    (frame : BodyStmt.Frame m Δ cx)
    (caller : BodyStmt.caller cx = BodyStmt.caller {c with met := mark})
    (scan : Scanned depth (scanCx cx) (n+1) (.value (.mk kind pos)))
    (hit : cx.wantAtRec cx.unit pos = some dst) (other : ¬ ∃ es, kind = .set es)
    (inner : BodyExpr.Ready n Φ Δ {cx with met := some (cx.unit,pos.lo,pos.hi)} (.mk kind pos) τ) :
    ArmAt Φ τ Δ cx (n+2) (.mk kind pos) := by
  by_cases current : cx.met = some (cx.unit,pos.lo,pos.hi)
  · rw [← current] at inner
    obtain ⟨t,run⟩ := inner.2
    exact ⟨t,Fuel.atType (by omega) run⟩
  obtain ⟨_,stored,_,lay,parts⟩ :=
    here.armDestination selected expr row frame caller scan hit
  exact (BodyExpr.readyOfValue (e := .mk kind pos) other
    (parts.convert (s := pos) stored hit lay (by simpa using current) inner.1)).2

/-- The row's body runs at the installed pattern state. Recover its
layout, suffix and recording mode without a separate path visit. -/
theorem Visit.armLocal {xs v u pat p pos a m hint Δ cx mark} {parent : Cx} {sc : BodyLimits.ScanCx}
    (here : Visit rs (d+1) b (.mk (.match_ e xs) s) w raw mid result after fuel Γ parent τ)
    (selected : BodyLimits.roots st = .ok rs)
    (context : c = {parent with met := mark})
    (expr : (Check.exprAt d e none).run b = .ok (v,u))
    (row : BodyExpr.RowAt d xs v.ty raw.ty u w pat (.mk (.path p) pos) a m hint)
    (frame : BodyStmt.Frame m Δ cx) (caller : BodyStmt.caller cx = BodyStmt.caller c)
    (same : sc.toCx = scanCx c)
    (passed : BodyLimits.Failure.expected depth sc n (.mk (.path p) pos) = .ok ())
    (seen : LocalPath m p) :
    ArmAt Φ τ Δ cx n (.mk (.path p) pos) := by
  obtain ⟨y,out,run,layout⟩ := row.body
  have site : sc.toCx = scanCx cx := by
    rw [same]
    change scanCx c = scanCx (BodyStmt.caller cx)
    rw [caller]
    rfl
  obtain ⟨k,rfl,scan⟩ := armPathScan site passed
  rw [context] at caller
  have state := congrArg Cx.st caller
  change cx.st = parent.st at state
  have key := congrArg Cx.key caller
  change cx.key = parent.key at key
  have target : Front.lay cx.st Front.layDepth y.ty = some τ := by
    rw [state,here.finalState]
    exact (layout st Front.layDepth).trans here.rawLayout
  have later : BodyHistory.Pass.During out cx.st := by
    rw [state]
    exact here.armDuring selected expr row run
  have free : (out.inMono || out.synthetic) = false →
      ∀ site, cx.st.monoRes.get? (cx.key,site) = none := by
    rw [state,key]
    exact here.armFree selected expr row run
  cases hit : cx.wantAtRec cx.unit pos with
  | none => exact localArmValue frame seen run target later free scan hit
  | some dst =>
    exact here.convertedArm selected expr row frame caller scan hit
      (by rintro ⟨_,bad⟩; contradiction)
      (localArmReady frame seen run target later free scan (.marked hit))

/-- An unconverted receiver in an arm reads the installed frame.
The expected scan pays for both the wrapper and receiver read. -/
theorem ArmTrace.receiver {a : BodyLimits.ScanCx}
    (trace : ArmTrace st d b (.mk .selfValue s) w τ)
    (frame : BodyStmt.Frame b Γ c) (state : c.st = st)
    (passed : BodyLimits.Failure.expected depth a n (.mk .selfValue s) = .ok ())
    (plain : c.wantAtRec c.unit s = none) :
    ArmAt Φ τ Γ c n (.mk .selfValue s) := by
  have regular : BodyLimits.Failure.immediate a (.mk .selfValue s) = false := by
    simp only [BodyLimits.Failure.immediate,_root_.Surface.Expr.k]
    split <;> first | contradiction | rfl
  obtain ⟨_,k,_,rfl,_⟩ := expectedValueStart passed regular
  obtain ⟨i,r,z,v,out,_,checked,target,_⟩ := trace
  rw [← state] at target
  exact (checkedReceiver (n := k) (mark := c.met) checked.body target frame.scope (.inl plain)).2

/-- A receiver in either arm strategy reads the installed frame. A
recorded conversion uses the destination recovered from this row. -/
theorem Visit.armReceiver {xs v u pat pos a m hint Δ mark} {parent cx : Cx} {sc : BodyLimits.ScanCx}
    (here : Visit rs (d+1) b (.mk (.match_ e xs) s) w raw mid result after fuel Γ parent τ)
    (selected : BodyLimits.roots st = .ok rs)
    (context : c = {parent with met := mark})
    (expr : (Check.exprAt d e none).run b = .ok (v,u))
    (row : BodyExpr.RowAt d xs v.ty raw.ty u w pat (.mk .selfValue pos) a m hint)
    (frame : BodyStmt.Frame m Δ cx) (caller : BodyStmt.caller cx = BodyStmt.caller c)
    (same : sc.toCx = scanCx c)
    (passed : BodyLimits.Failure.expected depth sc n (.mk .selfValue pos) = .ok ()) :
    ArmAt Φ τ Δ cx n (.mk .selfValue pos) := by
  have site : sc.toCx = scanCx cx := by
    rw [same]
    change scanCx c = scanCx (BodyStmt.caller cx)
    rw [caller]
    rfl
  rw [context] at caller
  have state : cx.st = st := (congrArg Cx.st caller).trans here.finalState
  cases hit : cx.wantAtRec cx.unit pos with
  | none => exact (here.armTrace row).receiver frame state passed hit
  | some dst =>
    obtain ⟨k,rfl,paid,scan⟩ := armSelfScan site passed
    simp [BodyLimits.Failure.charge,hit] at paid
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    obtain ⟨_,_,_,_,_,_,checked,target,_⟩ := here.armTrace row
    rw [← state] at target
    exact here.convertedArm selected expr row frame caller scan hit
      (by rintro ⟨_,bad⟩; contradiction)
      (checkedReceiver (n := j) checked.body target frame.scope (.inr rfl))

/-- Exclude plain receivers from both branch obligations. -/
def RemainingArm (Φ : FnTyEnv) (τ : Ty) (Γ : TyEnv) (c : Cx) (n : Nat) (body : SExpr) : Prop :=
  (∀ s, body = .mk .selfValue s → c.wantAtRec c.unit s ≠ none) → PendingArm Φ τ Γ c n body

theorem ArmTrace.pending {a : BodyLimits.ScanCx}
    (trace : ArmTrace st d b e w τ) (frame : BodyStmt.Frame b Γ c) (state : c.st = st)
    (passed : BodyLimits.Failure.expected depth a n e = .ok ())
    (other : RemainingArm Φ τ Γ c n e) : PendingArm Φ τ Γ c n e := by
  by_cases self : ∃ s, e = .mk .selfValue s ∧ c.wantAtRec c.unit s = none
  · obtain ⟨s,rfl,plain⟩ := self
    exact fun _ => trace.receiver frame state passed plain
  exact other fun s eq free => self ⟨s,eq,free⟩

/-- Both dispatch strategies handle local reads, receivers and Boolean literals. -/
def OtherArm (m : St) (Φ : FnTyEnv) (τ : Ty) (Γ : TyEnv) (c : Cx) (n : Nat) (body : SExpr) : Prop :=
  (∀ p s, body = .mk (.path p) s → ¬ LocalPath m p) →
    (∀ s, body ≠ .mk .selfValue s) → (∀ x s, body ≠ .mk (.bool x) s) → ArmAt Φ τ Γ c n body

theorem Visit.closeArm {xs v u pat body a m hint Δ cx mark} {parent : Cx} {sc : BodyLimits.ScanCx}
    (here : Visit rs (d+1) b (.mk (.match_ e xs) s) w raw mid result after fuel Γ parent τ)
    (selected : BodyLimits.roots st = .ok rs)
    (context : c = {parent with met := mark})
    (expr : (Check.exprAt d e none).run b = .ok (v,u))
    (row : BodyExpr.RowAt d xs v.ty raw.ty u w pat body a m hint)
    (frame : BodyStmt.Frame m Δ cx) (caller : BodyStmt.caller cx = BodyStmt.caller c)
    (same : sc.toCx = scanCx c)
    (passed : BodyLimits.Failure.expected depth sc n body = .ok ())
    (other : OtherArm m Φ τ Δ cx n body) : PendingArm Φ τ Δ cx n body := by
  by_cases localRead : ∃ p s, body = .mk (.path p) s ∧ LocalPath m p
  · obtain ⟨p,s,rfl,seen⟩ := localRead
    exact fun _ => here.armLocal selected context expr row frame caller same passed seen
  by_cases self : ∃ s, body = .mk .selfValue s
  · obtain ⟨s,rfl⟩ := self
    exact fun _ => here.armReceiver selected context expr row frame caller same passed
  intro pending
  apply other (fun p s eq seen => localRead ⟨p,s,eq,seen⟩) (fun s eq => self ⟨s,eq⟩)
  intro x pos eq
  subst body
  obtain ⟨y,out,run,_⟩ := row.body
  rw [context] at caller same
  apply pending x pos rfl
  have regular : BodyLimits.Failure.immediate sc (.mk (.bool x) pos) = false := by
    simp only [BodyLimits.Failure.immediate,_root_.Surface.Expr.k]
    split <;> first | contradiction | rfl
  exact (here.armBoolean selected expr row run (booleanLiteralResult run)
    frame.recording caller same passed regular).2

/-- The remaining flat obligation is a body at the selected row, with
the field lets already installed. -/
def PayloadBodies (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx) (st b : St) (d : Nat)
    (e : SExpr) (xs : Arms) (w : Option Check.Ty) (raw : V) (τ : Ty) (depth k : Nat) : Prop :=
  ∀ {v u}, (Check.exprAt d e none).run b = .ok (v,u) →
    ∀ {a : BodyLimits.ScanCx}, a.toCx = scanCx c →
    ∀ {cs pts}, c.ctorInfo v.ty = .ok cs → c.payloadTys v.ty = .ok pts →
    flatNames c v.ty xs = true → ∀ {env ctor p rest binds body ts pat start m hint},
    ValueChain c k xs Γ (cs.zip pts) env ((ctor,p)::rest) →
    ctorArm ctor.1 (ctor.2.map c.patternField) k xs = .ok (binds,body) →
    ctor.2.mapM (c.lay ·.ty) = .ok ts → p = Front.payloadTy ts →
    BodyLimits.Failure.expected depth a k body = .ok () →
    BodyExpr.RowAt d xs v.ty raw.ty u w pat body start m hint → ArmTrace st d m body hint τ →
    let x := if binds.isEmpty then generated "ignore" else generated "p"
    let pair := fieldLets (Φ := Φ) c ts x binds
    let Δ := BodyStmt.letEnv pair.1 (env.extend x p)
    BodyStmt.Frame m Δ pair.2 → ReflectsLocals m pair.2 → pair.2.st = st →
    OtherArm m Φ τ Δ pair.2 k body

theorem Visit.payloadChildren {caller : Cx} {mark xs}
    (here : Visit rs (d+1) b (.mk (.match_ e xs) s) w raw mid result after fuel Γ caller τ)
    (selected : BodyLimits.roots st = .ok rs)
    (context : c = {caller with met := mark}) (fits : n-2+2 ≤ fuel)
    (child : PayloadBodies Φ Γ c st b d e xs w raw τ (depth-1) (n-2)) :
    ValuePayloadChildren Φ Γ c st b d e xs w τ depth n := by
  intro _ v u expr sc same cs pts names types flat env ctor p rest binds body pat pos k ts
    path hit passed branch _ _ _ _ mapped target _
  obtain ⟨orig,start,m,hint,row,_,frame,back,state⟩ :=
    path.payloadFrame (Φ := Φ) selected here context fits expr names flat hit mapped target
  apply branch.atExpected passed
  have mem : ctor ∈ cs := (List.of_mem_zip (path.member _ (.head _))).1
  have scope : BodyExpr.ArmContext c v.ty p xs orig body (n-2)
      (binds.foldl (fun scope item => scope.bind item.2) c) := .flat names mem hit
  apply here.closeArm selected context expr row frame scope.sameCaller same passed
  exact child expr same names types flat path hit mapped target passed
    row (here.armTrace row) frame back state

/-- Discharge both queues from the source bodies alone. Inference may
check the arms out of order, and retries may expand the head pattern. -/
theorem Visit.booleanArms {caller : Cx} {mark xs}
    (here : Visit rs (d+1) b (.mk (.match_ e xs) s) w raw mid result after fuel Γ caller τ)
    (selected : BodyLimits.roots st = .ok rs)
    (context : c = {caller with met := mark}) (fits : n-2+2 ≤ fuel)
    (all : ∀ {i : Nat} {p body pos}, xs[i]? = some (.mk p body pos) →
      ∃ x q, body = .mk (.bool x) q) :
    ValuePayloadChildren Φ Γ c st b d e xs w τ depth n ∧
    OrderedValueChildren Φ Γ c st b d e xs w τ depth n := by
  have solve : ∀ {t u pat body a m hint Δ cx k},
      BodyExpr.RowAt d xs t raw.ty u w pat body a m hint → OtherArm m Φ τ Δ cx k body := by
    intro t u pat body a m hint Δ cx k row _ _ skip
    obtain ⟨pre,i,post,_,pos,order,_,hit,_⟩ := row.start
    have lt := List.mem_range.mp (order.perm.mem_iff.mp (show i ∈ pre ++ i :: post by simp))
    have source : xs[i]? = some (.mk pat body pos) := by
      rw [← hit]
      simp [List.getElem?_eq_getElem lt]
    obtain ⟨x,q,eq⟩ := all source
    exact False.elim (skip x q eq)
  constructor
  · apply here.payloadChildren selected context fits
    intro v u expr sc same cs pts names types flat env ctor p rest binds body ts pat start m hint
      path hit fields slot passed row trace x pair Δ frame back state
    exact solve row
  intro v u σ expr layout sc same k p body pos rest r path le single passed branch test hit ready
  obtain ⟨_,_,_,_,_,_,row,frame,_⟩ :=
    path.orderedRow selected here context (by omega) expr layout test hit
  apply branch.atExpected passed
  exact here.closeArm selected context expr row frame
    ((BodyStmt.patternCaller Φ k).1 c.deeper _ _ _ _ _ hit) same passed (solve row)

/-- For a nonempty Boolean literal match the first checked arm fixes
the result. The checker's sibling join cannot introduce a conversion. -/
theorem Visit.booleanMatchPlain {xs}
    (here : Visit rs (d+1) b (.mk (.match_ e xs) s) w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs) (nonempty : xs ≠ [])
    (all : ∀ {i : Nat} {pat body pos}, xs[i]? = some (.mk pat body pos) →
      ∃ y q, body = .mk (.bool y) q) :
    c.wantAtRec c.unit s = none := by
  suffices boolean : result.ty = .bool from
    (here.booleanSlot selected trivial (.here here.effective) here.effective
      here.frame.recording boolean here.site).2
  obtain ⟨_,_,_,_,_,_,_,order,runs,_,join,_⟩ := valueMatch here
  obtain ⟨_,_,check⟩ := here.recorded
  rw [(BodyExpr.expectedResult check).2]
  cases runs with
  | done => exact False.elim (nonempty (by simpa using order.perm.length_eq.symm))
  | cons source _ _ child _ _ =>
    obtain ⟨x,q,rfl⟩ := all source
    obtain ⟨first,hint⟩ := booleanLiteralCheck child
    cases w with
    | none =>
      simp only [joined,seed,List.head?_cons,Option.isNone_none,↓reduceIte,
        Option.map_some,Option.orElse_some,first,Check.joinSiblings] at join
      split at join <;> simpa [Check.siblingTy] using (Option.some.inj join).symm
    | some t =>
      have eq := hint t rfl
      subst t
      have ty : raw.ty = .bool := (Option.some.inj join).symm
      simp only [Check.coerce,ty,Check.needsCoerce.eq_def,beq_self_eq_true,↓reduceIte,
        Bool.not_false]

/-- The caller only translates the scrutinee at its smaller budget.
The source shape suffices for every Boolean literal arm. -/
theorem Visit.literalMatch {xs mark fee}
    (here : Visit rs (d+1) b (.mk (.match_ e xs) s) w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs) (entry : ValueEntry c s mark fee)
    (fits : n+fee ≤ fuel)
    (scan : Scanned depth (scanCx c) (n+fee) (.value (.mk (.match_ e xs) s)))
    (all : ∀ {i : Nat} {pat body pos}, xs[i]? = some (.mk pat body pos) →
      ∃ y q, body = .mk (.bool y) q)
    (child : n-1 < n → ∀ {i p m v u σ}, d = i+2 →
      Visit rs i b e none p m v u (fuel-(1+fee)) Γ {c with met := mark} σ →
      Scanned (depth-1) (scanCx c) (n-1) (.value e) →
      ∃ x : Tm Φ Γ σ, tr (n-1) Φ Γ {c with met := mark} e = .ok ⟨σ,x⟩) :
    BodyExpr.Ready (n+fee) Φ Γ c (.mk (.match_ e xs) s) τ := by
  obtain ⟨_,_,_,budget,_⟩ := entry.matchStart scan
  obtain ⟨payload,ordered⟩ := here.booleanArms (Φ := Φ) (depth := depth) (n := n)
    (mark := mark) selected rfl (by omega) all
  have term := scannedValueMatch selected here entry rfl fits scan child payload ordered
  cases entry with
  | plain => exact BodyExpr.readyOfValue (by rintro ⟨_,bad⟩; contradiction) term
  | marked hit => exact here.converted selected trivial hit term

/-- Match a Boolean literal with Boolean literal bodies. The smaller
scrutinee visit and the arm rows supply all child lookups. -/
theorem Visit.booleanMatch {x p xs mark fee}
    (here : Visit rs (d+1) b (.mk (.match_ (.mk (.bool x) p) xs) s)
      w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs) (entry : ValueEntry c s mark fee)
    (fits : n+fee ≤ fuel)
    (scan : Scanned depth (scanCx c) (n+fee)
      (.value (.mk (.match_ (.mk (.bool x) p) xs) s)))
    (all : ∀ {i : Nat} {pat body pos}, xs[i]? = some (.mk pat body pos) →
      ∃ y q, body = .mk (.bool y) q) :
    BodyExpr.Ready (n+fee) Φ Γ c (.mk (.match_ (.mk (.bool x) p) xs) s) τ := by
  apply here.literalMatch selected entry fits scan all
  intro _ i a z v u σ eq sub test
  subst d
  obtain ⟨_,same,jobs,_⟩ := contextOf (scanCx c)
  have site := scannedValueSite same ((jobs _ _ _).mpr test)
  have plain := (here.booleanSlot selected trivial (ValueSlot.here sub.effective).scrutinee
    sub.effective sub.frame.recording (booleanLiteralResult sub.effective) site).2
  exact (scannedBool sub test plain).1

/-- A specialized constructor follows its own recorded destination.
The constructor name is resolved under the same caller in both cases. -/
theorem Visit.genericReady {p args member}
    (here : Visit rs (d+1) b (.mk (.genericPath p args member) s)
      w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs)
    (scan : Scanned depth (scanCx c) n (.value (.mk (.genericPath p args member) s))) :
    BodyExpr.Ready n Φ Γ c (.mk (.genericPath p args member) s) τ := by
  cases hit : c.wantAtRec c.unit s with
  | none => exact scannedGeneric selected here scan (.plain hit)
  | some dst =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (valueRoom scan).2)
    exact here.converted selected trivial hit (scannedGeneric selected here scan (.marked hit)).1

/-- A marked atom would require a conversion from a nominal type. Only
a checked constant definition can leave a marked path obligation. -/
theorem Visit.markedPath {p dst}
    (here : Visit rs (d+1) b (.mk (.path p) s) w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs)
    (scan : Scanned depth (scanCx c) (n+1) (.value (.mk (.path p) s)))
    (hit : c.wantAtRec c.unit s = some dst)
    (constant : ∀ {j key u pos}, d = j+1 → ¬ LocalPath b p →
      (Check.noteRes p.span (.const key)).run b = .ok ((),u) →
      (Check.constTyAt j key pos).run u = .ok (raw.ty,mid) →
      c.resAtRec c.unit p.span = some (.const key) →
      ∃ a, tr n Φ Γ {c with met := some (c.unit,s.lo,s.hi)} (.mk (.path p) s) = .ok ⟨τ,a⟩) :
    ∃ a, tr n Φ Γ {c with met := some (c.unit,s.lo,s.hi)} (.mk (.path p) s) = .ok ⟨τ,a⟩ := by
  refine (scannedPath selected here scan (.marked hit) ?_).1
  intro unseen _ j dep other
  rcases other with ⟨key,u,pos,note,checked⟩ | ⟨id,i,ty,_⟩
  · exact BodyExpr.readyOfValue (by rintro ⟨_,bad⟩; contradiction)
      (constant dep unseen note checked (here.constantWrite selected scan note checked).2)
  exact False.elim (nominalSource (here.convertible selected trivial
    (by change c.wantAtRec c.unit s ≠ none; simp [hit]) (here.readDef selected trivial ty)))

/-- Translate a local or constructor read at the caller's full budget.
A local needs no premise about the final name table. -/
theorem Visit.pathReady {p}
    (here : Visit rs d b (.mk (.path p) s) w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs)
    (scan : Scanned depth (scanCx c) n (.value (.mk (.path p) s)))
    (source : LocalPath b p ∨ ¬ PendingPath c p) :
    BodyExpr.Ready n Φ Γ c (.mk (.path p) s) τ := by
  cases d with
  | zero => have bad := here.body; rw [Check.exprBodyAt] at bad; contradiction
  | succ d =>
    have closed : ¬ LocalPath b p → PendingPath c p → False :=
      fun miss other => source.elim miss (fun free => free other)
    cases hit : c.wantAtRec c.unit s with
    | none =>
      exact scannedPath selected here scan (.plain hit) fun miss other => False.elim (closed miss other)
    | some dst =>
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (valueRoom scan).2)
      apply here.converted selected trivial hit
      exact here.markedPath selected scan hit fun _ miss _ _ res =>
        False.elim (closed miss (.inl ⟨_,res⟩))

/-- A path scrutinee can have its own conversion independently of
the match. Obtain both entries from the respective checked scans. -/
theorem Visit.pathMatch {p q xs}
    (here : Visit rs (d+1) b (.mk (.match_ (.mk (.path p) q) xs) s)
      w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs) (fits : n ≤ fuel)
    (scan : Scanned depth (scanCx c) n (.value (.mk (.match_ (.mk (.path p) q) xs) s)))
    (source : LocalPath b p ∨ ¬ PendingPath c p)
    (all : ∀ {i : Nat} {pat body pos}, xs[i]? = some (.mk pat body pos) →
      ∃ y sp, body = .mk (.bool y) sp) :
    BodyExpr.Ready n Φ Γ c (.mk (.match_ (.mk (.path p) q) xs) s) τ := by
  obtain ⟨k,fee,mark,rfl,entry⟩ : ∃ k fee mark, n = k+fee ∧ ValueEntry c s mark fee := by
    cases hit : c.wantAtRec c.unit s with
    | none => exact ⟨n,0,_,rfl,.plain hit⟩
    | some dst =>
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (valueRoom scan).2)
      exact ⟨k,1,_,rfl,.marked hit⟩
  refine here.literalMatch selected entry fits scan all ?_
  intro _ i a m v u σ _ sub child
  exact (sub.pathReady selected child source).1

/-- Open obligations at actual visits. In particular, neither branch
strategy takes a translation of a match or its scrutinee as input. -/
structure ScanBranches (rs : BodyLimits.RequestRoots st) (Φ : FnTyEnv) : Prop where
  markedConstant : ∀ {Γ c d b p s w r m v z f τ depth n dst j key u pos},
    Visit rs (d+1) b (.mk (.path p) s) w r m v z f Γ c τ → n+1 ≤ f →
    Scanned depth (scanCx c) (n+1) (.value (.mk (.path p) s)) → c.wantAtRec c.unit s = some dst →
    d = j+1 → ¬ LocalPath b p →
    (Check.noteRes p.span (.const key)).run b = .ok ((),u) →
    (Check.constTyAt j key pos).run u = .ok (r.ty,m) →
    c.resAtRec c.unit p.span = some (.const key) →
    SmallerValues rs Φ Γ c d →
    ∃ a, tr n Φ Γ {c with met := some (c.unit,s.lo,s.hi)} (.mk (.path p) s) = .ok ⟨τ,a⟩
  meet : ∀ {Γ c d b e w r m v z f τ depth n},
    Visit rs (d+1) b e w r m v z f Γ c τ → n ≤ f →
    Scanned depth (scanCx c) n (.value e) → c.wantAtRec c.unit e.sp ≠ none →
    ¬ Enclosing e.k →
    SmallerValues rs Φ Γ c d → BodyExpr.Ready n Φ Γ c e τ
  other : ∀ {Γ c d b e w r m v z f τ depth n},
    Visit rs (d+1) b e w r m v z f Γ c τ → n ≤ f →
    Scanned depth (scanCx c) n (.value e) → c.wantAtRec c.unit e.sp = none →
    OtherValue b c e.k → SmallerValues rs Φ Γ c d → BodyExpr.Ready n Φ Γ c e τ
  arms : ∀ {Γ caller c d b e xs s w raw mid result after f τ depth n mark fee},
    Visit rs (d+1) b (.mk (.match_ e xs) s) w raw mid result after f Γ caller τ →
    ValueEntry caller s mark fee → c = {caller with met := mark} → n+fee ≤ f →
    Scanned depth (scanCx caller) (n+fee) (.value (.mk (.match_ e xs) s)) →
    PayloadBodies Φ Γ c st b d e xs w raw τ (depth-1) (n-2) ∧
    ∀ {v u σ}, (Check.exprAt d e none).run b = .ok (v,u) →
      Front.lay c.st Front.layDepth v.ty = some σ →
      ∀ {a : BodyLimits.ScanCx}, a.toCx = scanCx c → ∀ {k p body pos rest r orig start m hint},
      QueueAt c.deeper v.ty (fun _ => varAt (Φ := Φ) (c.temp "ms") σ)
        (n-1) xs (k+1) (.mk p body pos :: rest) →
      k < n-1 → (∀ ps z, p ≠ _root_.Surface.Pattern.mk (.or ps) z) →
      BodyLimits.Failure.expected (depth-1) a k body = .ok () →
      _root_.Surface.Arm.mk orig body pos ∈ xs → Route p k (n-1) orig →
      BodyExpr.RowAt d xs v.ty raw.ty u w orig body start m hint → ArmTrace st d m body hint τ →
      BodyLimits.pattern c false k v.ty p = .ok () →
      matchPat .testing k c.deeper p v.ty σ (fun _ => varAt (c.temp "ms") σ) = .ok (r : PRes Φ) →
      BodyStmt.Ready r.lets (Γ.extend (c.temp "ms") σ) →
      BodyStmt.Frame m (BodyStmt.letEnv r.lets (Γ.extend (c.temp "ms") σ)) r.cx →
      ReflectsLocals m r.cx →
      OtherArm m Φ τ (BodyStmt.letEnv r.lets (Γ.extend (c.temp "ms") σ)) r.cx k body

/-- The inline adapter is downstream of the expression getter proof.
Keep the other branches independent of the callee proof. -/
structure ScanCases (rs : BodyLimits.RequestRoots st) (Φ : FnTyEnv) extends ScanBranches rs Φ where
  inlineGetter : ∀ {Γ c d b e field s w r m v z f τ depth n id key σ ps},
    Visit rs (d+1) b (.mk (.field e field) s) w r m v z f Γ c τ → n ≤ f →
    Scanned depth (scanCx c) n (.value (.mk (.field e field) s)) →
    let remaining := n - BodyLimits.Failure.charge c s
    let caller := if (c.wantAtRec c.unit s).isSome then {c with met := some (c.unit,s.lo,s.hi)} else c
    1 < remaining → DerivedSite c d b e field r m (depth-1) (remaining-1) id key σ →
    c.wantAtRec c.unit e.sp = none → c.st.callables.get? key = some (.fn ps r.ty) →
    ∀ base : Tm Φ Γ σ, tr (remaining-1) Φ Γ caller e = .ok ⟨σ,base⟩ →
      ∃ a, inlineFn (remaining-1) Φ Γ caller key (some ⟨σ,base⟩) (some e) [] = .ok ⟨τ,a⟩

/-- The same arm induction applies after paying for a destination.
Replay supplies the ordered body's checker row and reverse visibility. -/
theorem ScanCases.matchTerm {caller : Cx} {mark fee xs} (laws : ScanCases rs Φ)
    (selected : BodyLimits.roots st = .ok rs)
    (here : Visit rs (d+1) b (.mk (.match_ e xs) s) w raw mid result after fuel Γ caller τ)
    (entry : ValueEntry caller s mark fee) (context : c = {caller with met := mark})
    (fits : n+fee ≤ fuel)
    (scan : Scanned depth (scanCx caller) (n+fee) (.value (.mk (.match_ e xs) s)))
    (go : SmallerValues rs Φ Γ c d) :
    ∃ term, tr n Φ Γ c (.mk (.match_ e xs) s) = .ok ⟨τ,term⟩ := by
  obtain ⟨payload,ordered⟩ := laws.arms here entry context fits scan
  obtain ⟨_,_,_,budget,_⟩ := entry.matchStart scan
  refine scannedValueMatch selected here entry context fits scan ?_
    (here.payloadChildren selected context (by omega) payload) ?_
  · intro _ i r m v last τ eq sub child
    exact (go (by omega) sub (by omega) child).1
  intro v u σ expr layout a same k p body pos rest r path le single passed branch test hit ready
  obtain ⟨orig,start,m,hint,mem,route,row,frame,back⟩ :=
    path.orderedRow selected here context (by omega) expr layout test hit
  apply branch.atExpected passed
  apply here.closeArm selected context expr row frame
    ((BodyStmt.patternCaller Φ k).1 c.deeper _ _ _ _ _ hit) same passed
  exact ordered expr layout same path le single passed mem route row
    (here.armTrace row) test hit ready frame back

/-- Supply the receiver side of the shared call interface locally.
Only inlining on the very term returned by tr remains external. -/
theorem ScanCases.pending {f id key σ ps} (laws : ScanCases rs Φ)
    (here : Visit rs (d+1) b (.mk (.field e f) s) w raw mid result after fuel Γ c τ)
    (fits : n ≤ fuel)
    (scan : Scanned depth (scanCx c) n (.value (.mk (.field e f) s)))
    (plain : c.wantAtRec c.unit s = none) (enough : 1 < n)
    (site : DerivedSite c d b e f raw mid (depth-1) (n-1) id key σ)
    (free : c.wantAtRec c.unit e.sp = none)
    (sig : c.st.callables.get? key = some (.fn ps raw.ty))
    (go : SmallerValues rs Φ Γ c d) : PendingCall Φ Γ c b (n-1) e key σ τ :=
  ⟨fun _ => (site.receiverReady here plain (by omega) go).1,by
    have invoke := laws.inlineGetter (id := id) (key := key) (σ := σ) (ps := ps) here fits scan
    simp [BodyLimits.Failure.charge,plain] at invoke
    exact invoke enough site free sig⟩

/-- Take the expected-layout translation from the smaller visit.
Its own conversion, if any, belongs to that child. -/
theorem Visit.componentProjection {x j pos dst}
    (selected : BodyLimits.roots st = .ok rs)
    (here : Visit rs (d+1) b (.mk (.component x j pos) s) w raw mid result after fuel Γ c τ)
    (fits : n+1 ≤ fuel)
    (scan : Scanned depth (scanCx c) (n+1) (.value (.mk (.component x j pos) s)))
    (hit : c.wantAtRec c.unit s = some dst)
    (go : SmallerValues rs Φ Γ {c with met := some (c.unit,s.lo,s.hi)} d) :
    ∃ a, tr n Φ Γ {c with met := some (c.unit,s.lo,s.hi)} (.mk (.component x j pos) s) =
      .ok ⟨τ,a⟩ := by
  refine here.markedComponent selected scan hit ?_
  intro room v σ cs base _ _
  have path : ValuePath rs Γ {c with met := some (c.unit,s.lo,s.hi)} d b x none (fuel-3) := by
    refine .markedComponent (j := j) (pos := pos) (s := s) (w := w) ?_ hit
    rw [Nat.sub_add_cancel (by omega : 3 ≤ fuel)]
    exact here.path
  exact (base.fromPath (mark := some (c.unit,s.lo,s.hi)) here path (by omega) go).2

/-- The stored branch needs only a smaller value call. A method
still carries the actual derived checker run into dispatch. -/
theorem Visit.storedProjection {x f dst}
    (selected : BodyLimits.roots st = .ok rs)
    (here : Visit rs (d+1) b (.mk (.field x f) s) w raw mid result after fuel Γ c τ)
    (fits : n+1 ≤ fuel)
    (scan : Scanned depth (scanCx c) (n+1) (.value (.mk (.field x f) s)))
    (hit : c.wantAtRec c.unit s = some dst)
    (go : SmallerValues rs Φ Γ {c with met := some (c.unit,s.lo,s.hi)} d) :
    DerivedRun d b x f raw mid ∨
      ∃ a, tr n Φ Γ {c with met := some (c.unit,s.lo,s.hi)} (.mk (.field x f) s) =
        .ok ⟨τ,a⟩ := by
  refine here.markedField selected scan hit ?_
  intro room stored v σ id base _
  have path : ValuePath rs Γ {c with met := some (c.unit,s.lo,s.hi)} d b x none (fuel-3) := by
    refine .markedField (f := f) (s := s) (w := w) ?_ hit stored
    rw [Nat.sub_add_cancel (by omega : 3 ≤ fuel)]
    exact here.path
  exact (base.fromPath (mark := some (c.unit,s.lo,s.hi)) here path (by omega) go).2

/-- Only inlining remains after translating the marked receiver. -/
theorem ScanCases.markedGetter {x f dst} (laws : ScanCases rs Φ)
    (selected : BodyLimits.roots st = .ok rs)
    (here : Visit rs (d+1) b (.mk (.field x f) s) w raw mid result after fuel Γ c τ)
    (fits : n+1 ≤ fuel)
    (scan : Scanned depth (scanCx c) (n+1) (.value (.mk (.field x f) s)))
    (hit : c.wantAtRec c.unit s = some dst)
    (go : SmallerValues rs Φ Γ {c with met := some (c.unit,s.lo,s.hi)} d)
    (run : DerivedRun d b x f raw mid) :
    ∃ a, tr n Φ Γ {c with met := some (c.unit,s.lo,s.hi)} (.mk (.field x f) s) =
      .ok ⟨τ,a⟩ := by
  have paid := run.site here selected scan
  simp [BodyLimits.Failure.charge,hit] at paid
  obtain ⟨room,id,key,σ,site⟩ := paid
  have call := site.finish (Φ := Φ) (mark := some (c.unit,s.lo,s.hi)) selected here
    (fun free ps sig => ⟨fun _ => (site.markedReceiverReady here hit (by omega) go).1,
      by
        have invoke := laws.inlineGetter (id := id) (key := key) (σ := σ) (ps := ps) here fits scan
        simp [BodyLimits.Failure.charge,hit] at invoke
        exact invoke room site free sig⟩)
  have projected := site.project here (.inr rfl) call
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at projected
  exact projected

/-- Quantify the target environment inside the checker-depth induction.
A computed spread can now use the same induction hypothesis at a
smaller visit under its base binding. -/
theorem ScanCases.translate (laws : ScanCases rs Φ)
    (selected : BodyLimits.roots st = .ok rs)
    (here : Visit rs d b e w raw mid result after fuel Γ c τ)
    (fits : n ≤ fuel) (scan : Scanned depth (scanCx c) n (.value e)) :
    BodyExpr.Ready n Φ Γ c e τ := by
  refine bodyInduction selected here.body (fun i a x t p u => ∀ Γ c y z f σ depth n,
    Visit rs i a x t p u y z f Γ c σ → n ≤ f →
    Scanned depth (scanCx c) n (.value x) → BodyExpr.Ready n Φ Γ c x σ)
    ?_ Γ c result after fuel τ depth n here fits scan
  intro j a kind sp t p u checked _ ih Γ c y z f σ h k visit room test
  have go : ∀ {Δ cx}, SmallerValues rs Φ Δ cx j := by
    intro Δ cx i b x w r m v last pathFuel target depth n le sub limit passed
    exact ih i le b x w r m sub.body Δ cx v last pathFuel target depth n sub limit passed
  by_cases guard : ∃ a xs, kind = .guardedMatch a xs
  · obtain ⟨a,xs,rfl⟩ := guard
    exact False.elim test.notGuarded
  by_cases record : ∃ path args gs base, kind = .struct path args gs base
  · obtain ⟨path,args,gs,base,rfl⟩ := record
    exact visit.scannedStruct selected room test go
  by_cases pair : ∃ xs, kind = .tuple xs
  · obtain ⟨xs,rfl⟩ := pair
    refine visit.tupleReady selected room test ?_
    intro mark i a x t p m v z σ k f _ eq _ sub fits passed
    exact go (by omega) sub fits passed
  by_cases plain : c.wantAtRec c.unit sp = none
  case neg =>
    by_cases form : Enclosing kind
    · obtain ⟨dst,hit⟩ := Option.ne_none_iff_exists'.mp plain
      obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (valueRoom test).2)
      apply visit.converted selected form hit
      cases kind <;> try contradiction
      case path =>
        exact visit.markedPath selected test hit fun dep unseen note checked res =>
          laws.markedConstant visit room test hit dep unseen note checked res go
      case genericPath => exact (scannedGeneric selected visit test (.marked hit)).1
      case struct => exact False.elim (record ⟨_,_,_,_,rfl⟩)
      case tuple => exact False.elim (pair ⟨_,rfl⟩)
      case component => exact Visit.componentProjection selected visit room test hit go
      case field =>
        exact (Visit.storedProjection selected visit room test hit go).elim
          (laws.markedGetter selected visit room test hit go) id
      case match_ => exact laws.matchTerm selected visit (.marked hit) rfl room test go
    exact laws.meet visit room test plain form go
  cases kind <;> try exact laws.other visit room test plain trivial go
  case guardedMatch => exact False.elim (guard ⟨_,_,rfl⟩)
  case bool => exact scannedBool visit test plain
  case selfValue => exact scannedSelf visit test plain
  case genericPath => exact visit.genericReady selected test
  case path =>
    exact scannedPath selected visit test (.plain plain) fun unseen reads _ _ _ =>
      laws.other visit room test plain ⟨unseen,reads⟩ go
  case struct => exact False.elim (record ⟨_,_,_,_,rfl⟩)
  case field =>
    refine scannedField selected visit room test plain ?_ ?_
    · intro run
      refine scannedDerived selected visit test plain run ?_
      intro id key σ enough site
      exact site.finish (mark := c.met) selected visit fun free _ sig =>
        laws.pending visit room test plain enough site free sig go
    intro _ i r m v τ eq sub child
    exact go (by omega) sub (by omega) child
  case component =>
    refine scannedComponent selected visit room test plain ?_
    intro _ i r m v τ eq sub child
    exact go (by omega) sub (by omega) child
  case tuple => exact False.elim (pair ⟨_,rfl⟩)
  case match_ =>
    apply BodyExpr.readyOfValue (by rintro ⟨_,bad⟩; contradiction)
    exact laws.matchTerm selected visit (.plain plain) rfl room test go

/-- Start at a selected site, without a local scan or fuel equality
from the caller. An annotated let can spend two units before tr. -/
theorem ScanCases.atValue (laws : ScanCases rs Φ)
    (selected : BodyLimits.roots st = .ok rs)
    (here : Visit rs d b e w raw mid result after fuel Γ c τ)
    (regular : BodyLimits.Failure.immediate c e = false)
    (unbound : BodyLimits.Failure.boundKey c e = none) :
    ∃ depth n, (fuel = n ∨ fuel = n+2) ∧ Scanned depth (scanCx c) n (.value e) ∧
      BodyExpr.Ready n Φ Γ c e τ := by
  obtain ⟨depth,n,cost,scan⟩ := here.path.scanned selected regular unbound
  exact ⟨depth,n,cost,scan,laws.translate selected here (by omega) scan⟩

theorem ScanCases.atMatch {xs : Arms} (laws : ScanCases rs Φ)
    (selected : BodyLimits.roots st = .ok rs)
    (here : Visit rs d b (.mk (.match_ e xs) s) w raw mid result after fuel Γ c τ) :
    ∃ depth n, (fuel = n ∨ fuel = n+2) ∧
      Scanned depth (scanCx c) n (.value (.mk (.match_ e xs) s)) ∧
      BodyExpr.Ready n Φ Γ c (.mk (.match_ e xs) s) τ := by
  apply laws.atValue selected here _ rfl
  simp only [BodyLimits.Failure.immediate,_root_.Surface.Expr.k]
  split <;> first | contradiction | rfl

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
