import Pipeline.Surface.Tr.Whole.Records.BodyStmtAround
import Pipeline.Surface.Tr.Whole.Records.BodyStmtProducts

/-! F0019, #440. A recorded conversion spends one expression step,
independently of the statement's own destination wrapper. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
open _root_.Surface TypedTLA
open _root_.Surface.Check (St)
open BodyLimits (RequestRoots conversion splitRun)
open Front (lay layDepth)

variable {st b : St} {rs : RequestRoots st} {Γ : TyEnv} {c : Cx} {d n : Nat}
  {σ : Ty} {s : Span} {src dst : Check.Ty}

/-- Binder moves preserve the caller's marker even for destructuring
and bound actions. No earlier statement can pay this conversion. -/
theorem StmtPath.unmet {step xs tail} (path : StmtPath rs tail step d b xs n Γ c) :
    c.met = none := by
  induction path with
  | @root r b c _ _ _ entry _ =>
    have bound : (Cx.forCall st r.unit r.key r.fn.name.text |>.bindState r.fn).met = none := by
      unfold Cx.bindState
      split <;> rfl
    have req := entry.requested
    cases step with
    | false => rw [req.2]; exact bound
    | true =>
      rcases req with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩
      · rfl
      · exact bound
  | suffix _ _ move ih => exact (congrArg Cx.met (moveCaller move)).trans ih

private theorem conversionAt (site : BodyLimits.site (scanCx c) s = .ok ())
    (read : c.tyAtRec c.unit s = some src) (want : c.wantAtRec c.unit s = some dst)
    (nested : ¬ dst == .nat) : conversion (scanCx c) s 64 src dst = .ok () := by
  have source : BodyLimits.typed (scanCx c) s = some src := read
  have target : (scanCx c).wantAtRec (scanCx c).unit s = some dst := want
  have other : (dst != .nat) = true := by simp [bne, nested]
  unfold BodyLimits.site at site
  obtain ⟨_,_,rest⟩ := splitRun site
  obtain ⟨_,_,rest⟩ := splitRun rest
  simp only [source,target,other,↓reduceIte] at rest
  split at rest
  · obtain ⟨_,bad,_⟩ := splitRun rest
    contradiction
  exact (splitRun rest).choose_spec.2

/-- Only the inner value translation is recursive. Its marker prevents
the same recorded conversion from being performed twice. -/
theorem rhsMeet {k : ExprKind} (fresh : c.met = none)
    (site : BodyLimits.site (scanCx c) s = .ok ())
    (read : c.tyAtRec c.unit s = some src) (want : c.wantAtRec c.unit s = some dst)
    (layout : lay c.st layDepth dst = some σ)
    (inner : ∃ a, tr n .empty Γ { c with met := some (c.unit,s.lo,s.hi) }
      (.mk k s) = .ok ⟨σ,a⟩) :
    ∃ a, tr (n+1) .empty Γ c (.mk k s) = .ok ⟨σ,a⟩ := by
  obtain ⟨a,raw⟩ := inner
  have mark : (c.met != some (c.unit,s.lo,s.hi)) = true := by rw [fresh]; rfl
  rw [tr.eq_def]
  simp only [want,mark,read,↓reduceIte]
  by_cases scalar : dst == .nat
  · have eq := eq_of_beq scalar
    subst dst
    change some Ty.int = some σ at layout
    cases layout
    obtain ⟨b,converted⟩ := Destination.toNatTerm (c.temp "n") a
    exact ⟨b,by simp [raw,converted,Tm.at?,Tm.cast,Bind.bind,Except.bind,pure,Except.pure]⟩
  · obtain ⟨b,converted⟩ := Destination.natMeetTerm (cx := c)
      (conversionAt site read want scalar) layout a
    exact ⟨b,by simp only [Bool.false_eq_true,↓reduceIte,raw,scalar,
      converted,Bind.bind,Except.bind]⟩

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
  have bounds : c.unit < c.st.units.size ∧ n+3 ≤ d := ⟨unit,by split at depth <;> omega⟩
  have space : EntrySpace c := ⟨here.frame.active,here.path.entryFresh⟩
  have fresh := here.path.unmet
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
    have raw := rhsRaw (mark := c.met) tags space here.matchScope fresh bounds (.inl want)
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
      have raw := rhsRaw tags space here.matchScope fresh bounds (.inr rfl)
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
