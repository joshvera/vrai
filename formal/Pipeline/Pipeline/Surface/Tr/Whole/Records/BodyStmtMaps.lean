import Pipeline.Surface.Tr.Whole.Records.BodyStmtLists

/-! F0019, #440. Map initializers check keys before values. Translation
may suspend a value under a duplicate-key guard. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyLimits (Scanned ScanCx)
open BodyLimits.Failure (expected charge)
open BodyExpr (Rows RowPosition mapWants exprPreserves)
open Front (lay layDepth)

variable {b z st : St} {Γ : TyEnv} {c : Cx} {depth n d : Nat}
  {xs : List (SExpr × SExpr)} {kw vw w : Option Check.Ty} {v : V}
  {κ υ σ : Ty} {s : Span} {mark : Option (Nat × Nat × Nat)}

structure EntrySpace (c : Cx) : Prop where
  active : c.active = [c.key]
  fresh : ∀ a : Cx, a.temp "entry" ∉ c.live

theorem EntrySpace.deeper (space : EntrySpace c) : EntrySpace c.deeper :=
  ⟨space.active,space.fresh⟩

theorem EntrySpace.extend {τ} (space : EntrySpace c) (frame : BodyExpr.Frame c.st b Γ c) :
    BodyExpr.Frame c.st b (Γ.extend (c.temp "entry") τ) c.deeper := by
  have plain : Frame b Γ c :=
    ⟨frame.unit,frame.owner,space.active,frame.recording,frame.scope⟩
  have ext : Preserves c Γ (Γ.extend (c.temp "entry") τ) := by
    intro x mem
    have ne : x ≠ c.temp "entry" := by rintro rfl; exact space.fresh c mem
    simp [TyEnv.extend,ne]
  have kept := (plain.preserve ext).scope
  exact ⟨⟨kept.receiver,kept.visible⟩,rfl,frame.unit,frame.owner,frame.recording,frame.ordinary⟩

def EntryChild (c : Cx) (Γ : TyEnv) (n d : Nat) (u : St) (e : SExpr) (w : Option Check.Ty)
    (depth : Nat := 999) : Prop :=
  ∀ {v z σ q}, BodyExpr.Frame c.st u Γ c → (Check.exprAt d e w).run u = .ok (v,z) →
    ScanCx.toCx q = scanCx { c with met := none } → expected depth q n e = .ok () →
    lay c.st layDepth v.ty = some σ → ∃ a, trAt n .empty Γ c σ e = .ok a

def RowChildren (depth : Nat) (c : Cx) (Γ : TyEnv) (n d : Nat) (b : St) (xs : List (SExpr × SExpr))
    (kw vw : Option Check.Ty) (κ υ : Ty) : Prop :=
  ∀ {i u e w}, RowPosition d b xs kw vw i u e w →
    EntryChild c Γ (n-1-i) d u e w depth ∧
    (xs[i]?.map Prod.snd = some e →
      EntryChild c.deeper (Γ.extend (c.temp "entry") (.pair (.map κ υ) κ)) (n-1-i) d u e w depth)

/-- Assemble the checked rows from terms at their source budgets.
Only a value behind the duplicate-key test needs the extended environment. -/
theorem assembleRows {kt vt q} (rows : Rows d kt vt b xs kw vw z)
    (enough : xs.length < n)
    (seen : ∀ {i k x}, xs[i]? = some (k,x) →
      expected depth q (n-1-i) k = .ok () ∧ expected depth q (n-1-i) x = .ok ())
    (keys : lay c.st layDepth kt = some κ) (values : lay c.st layDepth vt = some υ)
    (children : ∀ {i u e w v a τ}, RowPosition d b xs kw vw i u e w →
      (Check.exprAt d e w).run u = .ok (v,a) → expected depth q (n-1-i) e = .ok () →
      lay c.st layDepth v.ty = some τ →
      (∃ r, trAt (n-1-i) .empty Γ c τ e = .ok r) ∧
      (xs[i]?.map Prod.snd = some e →
        ∃ r, trAt (n-1-i) .empty (Γ.extend (c.temp "entry") (.pair (.map κ υ) κ))
          c.deeper τ e = .ok r))
    (acc : Tm .empty Γ (.map κ υ)) :
    ∃ a, trEntries n .empty Γ c κ υ xs acc = .ok a := by
  induction rows generalizing n acc with
  | nil =>
    cases n with
    | zero => contradiction
    | succ => exact ⟨_,by rw [trEntries]; rfl⟩
  | @cons b a u z k x xs kw vw kv xv key value keyTy valueTy _ ih =>
    cases n with
    | zero => contradiction
    | succ n =>
      rw [List.length_cons] at enough
      obtain ⟨sk,sx⟩ := seen (i := 0) (k := k) (x := x) rfl
      obtain ⟨_,lhs⟩ := (children .key key sk ((keyTy _ _).trans keys)).1
      have child := children (.value key) value sx ((valueTy _ _).trans values)
      have rest := ih (n := n) (by omega) (fun {i k x} hit => by
        have tail := seen (i := i+1) (k := k) (x := x) hit
        rwa [show n+1-1-(i+1) = n-1-i by omega] at tail)
        (fun {i u e w v a τ} pos checked => by
          have later := children (τ := τ) (.later key value pos) checked
          rw [show n+1-1-(i+1) = n-1-i by omega] at later
          exact later)
      simp only [Nat.add_sub_cancel,Nat.sub_zero] at lhs child
      rw [trEntries]
      simp only [lhs,Bind.bind,Except.bind]
      split
      · obtain ⟨_,rhs⟩ := child.1
        simp only [rhs,Pure.pure,Except.pure]
        exact rest _
      · obtain ⟨_,rhs⟩ := child.2 rfl
        have read : (Γ.extend (c.temp "entry") (.pair (.map κ υ) κ)) (c.temp "entry") =
            some (.pair (.map κ υ) κ) := by simp [TyEnv.extend]
        obtain ⟨_,pair⟩ := Guard.variableRead (Φ := .empty) read
        simp only [pair,rhs,Pure.pure,Except.pure]
        exact rest _

private theorem rowFrame {i u e} (frame : BodyExpr.Frame c.st b Γ c)
    (pos : RowPosition d b xs kw vw i u e w) : BodyExpr.Frame c.st u Γ c := by
  induction pos with
  | key => exact frame
  | value key => exact frame.transport (exprPreserves key)
  | later key value _ ih =>
    exact ih ((frame.transport (exprPreserves key)).transport (exprPreserves value))

theorem rowTerms {kt vt q} (space : EntrySpace c) (rows : Rows d kt vt b xs kw vw z)
    (frame : BodyExpr.Frame c.st b Γ c) (enough : xs.length < n)
    (caller : ScanCx.toCx q = scanCx { c with met := none })
    (seen : ∀ {i k x}, xs[i]? = some (k,x) →
      expected depth q (n-1-i) k = .ok () ∧ expected depth q (n-1-i) x = .ok ())
    (keys : lay c.st layDepth kt = some κ) (values : lay c.st layDepth vt = some υ)
    (children : RowChildren depth c Γ n d b xs kw vw κ υ) (acc : Tm .empty Γ (.map κ υ)) :
    ∃ a, trEntries n .empty Γ c κ υ xs acc = .ok a := by
  refine assembleRows rows enough seen keys values ?_ acc
  intro i u e w v a τ pos hit pass layout
  have localFrame := rowFrame frame pos
  exact ⟨(children pos).1 localFrame hit caller pass layout,
    fun eq => (children pos).2 eq (space.extend localFrame) hit caller pass layout⟩

theorem rhsMap (space : EntrySpace c) (fresh : c.met = none)
    (skip : c.wantAtRec c.unit s = none ∨ mark = some (c.unit,s.lo,s.hi))
    (run : (Check.exprAt d (.mk (.map xs) s) w).run b = .ok (v,z))
    (frame : BodyExpr.Frame st b Γ c) (read : BodyExpr.NumericRead c s σ)
    (seen : Scanned (depth+1) (scanCx c) n (.value (.mk (.map xs) s)))
    (layout : lay st layDepth v.ty = some σ)
    (children : ∀ {κ υ}, σ = .map κ υ →
      RowChildren depth { c with met := mark } Γ (n - charge c s - 1) (d-3) b xs
        (mapWants w).1 (mapWants w).2 κ υ) :
    ∃ t, tr (n - charge c s) .empty Γ { c with met := mark }
      (.mk (.map xs) s) = .ok ⟨σ,t⟩ := by
  obtain ⟨i,raw,mid,rfl,trace⟩ := BodyExpr.traceExpr run
  have body := trace.body
  have intrinsic := trace.intrinsicLayout.trans layout
  rw [← frame.finalState] at intrinsic
  let a := { c with met := mark }
  have caller : BodyExpr.Frame a.st b Γ a :=
    ⟨⟨frame.scope.receiver,frame.scope.visible⟩,rfl,frame.unit,frame.owner,frame.recording,frame.ordinary⟩
  have typed : a.tyAt s = .ok σ := markedRead read
  have bypass : a.wantAtRec a.unit s = none ∨
      ∃ dst, a.wantAtRec a.unit s = some dst ∧ (a.met != some (a.unit,s.lo,s.hi)) = false :=
    skipMeeting skip
  change ∃ t, tr _ .empty Γ a _ = .ok ⟨σ,t⟩
  cases i with
  | zero => rw [Check.exprBodyAt] at body; contradiction
  | succ i =>
    obtain ⟨_,_,ty,rows⟩ := BodyExpr.mapRun body
    rw [ty] at intrinsic
    obtain ⟨κ,υ,rfl,keys,values⟩ := BodyExpr.mapLayout intrinsic
    obtain ⟨enough,q,eq,visits⟩ := literalVisits (a := .pairs xs) (c := c) (n := n) (s := s) seen
    have inputs {j k x} (hit : xs[j]? = some (k,x)) :
        expected depth q (n - charge c s - 1 - 1 - j) k = .ok () ∧
        expected depth q (n - charge c s - 1 - 1 - j) x = .ok () := by
      have mem : ((k,x),j) ∈ xs.zipIdx := List.mem_zipIdx_iff_getElem?.mpr hit
      exact ⟨visits (.key mem),visits (.value mem)⟩
    have scanner : q.toCx = scanCx { a with met := none } := by
      rw [eq]
      change scanCx c = scanCx { c with met := none }
      rw [← fresh]
    obtain ⟨_,entries⟩ := rowTerms (c := a) ⟨space.active,space.fresh⟩ rows caller enough
      scanner inputs keys values (children rfl) (Tm.mapEmpty κ υ)
    rw [show n - charge c s = (n - charge c s - 1)+1 by omega]
    rcases bypass with eq | ⟨_,eq,off⟩ <;>
      simp only [tr, *, Bool.false_eq_true,↓reduceIte,Bind.bind,Except.bind] <;> exact ⟨_,rfl⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
