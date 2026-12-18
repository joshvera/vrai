import Pipeline.Surface.Tr.Whole.Records.BodyStmtAround
import Pipeline.Surface.Tr.Whole.Records.BodyStmtProducts

/-! F0019, #440. A recorded conversion spends one expression step,
independently of the statement's own destination wrapper. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
open _root_.Surface TypedTLA
open _root_.Surface.Check (St)
open BodyLimits (RequestRoots)
open Front (lay layDepth)

variable {st b : St} {rs : RequestRoots st} {Γ : TyEnv} {c : Cx} {d n : Nat}
  {σ : Ty}

/-- A statement prefix cannot install a recursive call frame, even
when a binder destructures a result or invokes a bound action. -/
theorem StmtPath.noRecs {step xs tail} (path : StmtPath rs tail step d b xs n Γ c) :
    c.recs = [] := by
  induction path with
  | @root r b c _ _ _ entry _ =>
    have bound : (Cx.forCall st r.unit r.key r.fn.name.text |>.bindState r.fn).recs = [] := by
      unfold Cx.bindState
      split <;> rfl
    have req := entry.requested
    cases step with
    | false => rw [req.2]; exact bound
    | true =>
      rcases req with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩
      · rfl
      · exact bound
  | suffix _ _ move ih => exact (congrArg Cx.recs (moveCaller move)).trans ih

/-- For a matching conversion, the only recursive translation is the
marked child. If the recorded target has a different layout, the
shared checker rules must exclude an incompatible writer. -/
def RhsWork (n : Nat) (Γ : TyEnv) (c : Cx) (d : Nat) (z : St) (e : SExpr)
    (w : Option Check.Ty) (σ : Ty) : Prop :=
  match c.wantAtRec c.unit e.sp with
  | none => ¬ RhsLeaf e → ¬ EmptyRhs e.k → RhsRaw n Γ c c.met d z e w σ
  | some dst =>
    lay c.st layDepth dst = some σ → ¬ RhsLeaf e → ¬ EmptyRhs e.k →
      RhsRaw (n-1) Γ c (some (c.unit,e.sp.lo,e.sp.hi)) d z e w σ

theorem rhsValue {e : SExpr} {z u : St} {v w}
    {rs : RequestRoots st} {act p ann sp xs tail j}
    (selected : BodyLimits.roots st = .ok rs)
    (here : StmtReached rs act (if act then d+1 else d) b (.let_ p ann e sp :: xs) tail j Γ c)
    (start : BeforeRhs (p := p) act d b ann e w z)
    (run : (Check.exprAt d e w).run z = .ok (v,u))
    (frame : BodyExpr.Frame st z Γ c) (slot : TypeWrite.Survives c u e.sp)
    (seen : BodyLimits.Scanned 1000 (scanCx c) n (.value e))
    (layout : lay st layDepth v.ty = some σ)
    (budget : n ≤ j) (work : RhsWork n Γ c d z e w σ) :
    ∃ a, tr n .empty Γ c e = .ok ⟨σ,a⟩ := by
  obtain ⟨_,_,hc⟩ := here.checked
  obtain ⟨history⟩ := BodyHistory.checkedHistory hc
  obtain ⟨unit,depth⟩ := here.path.matchBounds history selected
  have bounds : n+5 ≤ d := by split at depth <;> omega
  have space : EntrySpace c := ⟨here.frame.active,here.path.entryFresh⟩
  have fresh := BodyRecords.ValueScan.unmarkedStatements here.path
  have support : Quantified.Support c :=
    ⟨by rw [here.finalState]; exact ⟨rs,selected⟩,
     by rw [here.finalState]; exact here.scan,here.frame.active,here.path.noRecs,
     here.path.binderSpace⟩
  have tags : MatchRhs.Tags.Valid c.st := by
    rw [here.finalState]
    exact MatchRhs.Tags.checked hc
  have tables := here.rhsTables selected start run
  have indices := here.rhsIndices selected start
  have slots := here.rhsSlots selected start run
  have sites : Braces.Sites c d z e w u := by
    cases j with
    | zero =>
      have pos := (BodyLimits.Failure.valueSite (d := 999) seen).2
      omega
    | succ => exact Braces.sites here selected start run slot
  have published : BodyRecords.PublishedRows c.st.types := by
    rw [frame.finalState]
    exact BodyRecords.checkedPublications history
  have reads : Braces.RowSources c d z e w :=
    Braces.rowSources selected here start run frame seen layout
  have sides := Want.outside selected here start run
  have sep := Want.separated selected here start run
  have read := rhsNumericRead run frame slot layout
  unfold RhsWork at work
  cases want : c.wantAtRec c.unit e.sp with
  | none =>
    rw [want] at work
    by_cases leaf : RhsLeaf e
    · exact (rhsLeafReady leaf want run frame slot seen layout).1
    by_cases empty : EmptyRhs e.k
    · simpa only [BodyLimits.Failure.charge,want,Option.isSome_none,Bool.false_eq_true,
        ↓reduceIte,Nat.sub_zero] using rhsEmpty (m := c.met) empty (.inl want) run frame slot seen layout
    have paid : n - BodyLimits.Failure.charge c e.sp = n := by simp [BodyLimits.Failure.charge,want]
    have raw := rhsRaw (mark := c.met) space (here.matchScope tags unit) support fresh bounds (.inl want)
      run frame seen layout read tables indices slots sites published
      (Braces.unmarked sides sep leaf (fun _ => rfl)) reads (by rw [paid]; exact work leaf empty)
    rw [paid] at raw
    exact raw
  | some dst =>
    rw [want] at work
    by_cases target : lay c.st layDepth dst = some σ
    case neg =>
      have different : w ≠ some dst := by
        rintro rfl
        obtain ⟨_,_,_,_,trace⟩ := BodyExpr.traceExpr run
        exact target (by rw [frame.finalState,← trace.expectedLayout]; exact layout)
      exact (sides.exclude sep want run
        (Want.origin run seen different)).elim
    have inner : ∃ a, tr (n-1) .empty Γ { c with met := some (c.unit,e.sp.lo,e.sp.hi) }
        e = .ok ⟨σ,a⟩ := by
      by_cases leaf : RhsLeaf e
      · exact markedLeaf leaf want run frame slot seen layout
      by_cases empty : EmptyRhs e.k
      · simpa only [BodyLimits.Failure.charge,want,Option.isSome_some,↓reduceIte] using
          rhsEmpty (m := some (c.unit,e.sp.lo,e.sp.hi)) empty (.inr rfl) run frame slot seen layout
      have paid : n - BodyLimits.Failure.charge c e.sp = n-1 := by simp [BodyLimits.Failure.charge,want]
      have raw := rhsRaw space (here.matchScope tags unit) support fresh bounds (.inr rfl)
        run frame seen layout read tables indices slots sites published
        (Braces.unmarked sides sep leaf (by intro eq; rw [want] at eq; contradiction)) reads
        (by rw [paid]; exact work target leaf empty)
      rw [paid] at raw
      exact raw
    obtain ⟨k,sp⟩ := e
    cases n with
    | zero =>
      obtain ⟨_,bad⟩ := inner
      rw [Nat.zero_sub,tr] at bad
      contradiction
    | succ n =>
      obtain ⟨src,read,_⟩ := TypeWrite.agreement run frame.recording slot
      exact rhsMeet fresh (scannedSite seen) read want target inner

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
