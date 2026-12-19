import Pipeline.Surface.Tr.Whole.Records.BodyStmtNested
import Pipeline.Surface.Tr.Whole.Records.BodyIfChain

/-! F0019, #440. Value conditionals. A test and its block can be
checked in either order. Their translation follows source order. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Conditional
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyLimits (Scanned ScanCx splitRun)
open BodyLimits.Failure (visit expected charge valueSite)
open BodyLayout
open Front (lay layDepth)

variable {st b z : St} {Γ : TyEnv} {c : Cx} {q : ScanCx} {d n i : Nat}
  {v : V} {σ : Ty} {w : Option Check.Ty} {s pos : Span} {xs : List SStmt}
  {tail test no : SExpr} {mark : Option (Nat × Nat × Nat)}

theorem yesTerm (frame : BodyExpr.Frame c.st b Γ c)
    (run : (Check.blockAt d (.mk xs tail pos) w).run b = .ok (v,z))
    (layout : lay c.st layDepth v.ty = some σ)
    (scanner : q.toCx = scanCx { c with met := none })
    (scan : visit (i+2) q (n-1) (.block false (.mk xs tail pos)) = .ok ())
    (children : Nested.Inputs c Γ (n-1) (i+1) (d-1) b w (.mk xs tail pos) σ) :
    ∃ t, trBlockAt n .empty Γ c σ xs tail = .ok t := by
  cases n with
  | zero => contradiction
  | succ n =>
    obtain ⟨_,term⟩ := Nested.block frame run layout scanner scan children
    rw [Nat.add_sub_cancel] at term
    simp [trBlockAt.eq_def,term,Bind.bind,Except.bind,STm.at,Tm.at?,Tm.cast,pure,Except.pure]

def TestChild (c : Cx) (Γ : TyEnv) (i n d : Nat) (b : St) (x : SExpr) : Prop :=
  ∀ {v z q}, BodyExpr.Frame c.st b Γ c →
    (Check.exprAt d x (some .bool)).run b = .ok (v,z) →
    ScanCx.toCx q = scanCx { c with met := none } → expected i q n x = .ok () →
    lay c.st layDepth v.ty = some .bool → ∃ t, trAt n .empty Γ c .bool x = .ok t

theorem testTerm (frame : BodyExpr.Frame c.st b Γ c)
    (run : (Check.exprAt d test (some .bool)).run b = .ok (v,z))
    (scanner : q.toCx = scanCx { c with met := none })
    (scan : expected i q n test = .ok ()) (child : TestChild c Γ i n d b test) :
    ∃ t, trAt n .empty Γ c .bool test = .ok t := by
  obtain ⟨_,_,_,_,trace⟩ := BodyExpr.traceExpr run
  exact child frame run scanner scan trace.boolLayout

theorem uncharged (plain : c.wantAtRec c.unit s = none)
    (scanner : q.toCx = scanCx { c with met := none }) : charge q s = 0 := by
  rw [scanner]
  change charge c s = 0
  simp [charge,plain]

theorem indirect {k : ExprKind} (branch : ValueBranch k) :
    BodyLimits.Failure.immediate q (.mk k s) = false := by
  unfold BodyLimits.Failure.immediate
  simp only [_root_.Surface.Expr.k,_root_.Surface.Expr.sp]
  cases BodyLimits.typed q s with
  | none => rfl
  | some t => cases t <;> cases branch <;> rfl

/-- The checker strips exactly one empty block from the final else.
The translator and scanner still enter that block. No checker scope is
pushed here, so the child retains the checker's original frame. -/
theorem peeled (frame : BodyExpr.Frame c.st b Γ c)
    (run : (Check.exprAt d tail w).run b = .ok (v,z))
    (layout : lay c.st layDepth v.ty = some σ)
    (plain : c.wantAtRec c.unit s = none)
    (scanner : q.toCx = scanCx { c with met := none })
    (ok : expected (i+3) q n (.mk (.block (.mk [] tail pos)) s) = .ok ())
    (child : Nested.Children (scanCx { c with met := none }) d (i+1) w tail σ [] b Γ c (n-2)) :
    ∃ t, trAt n .empty Γ c σ (.mk (.block (.mk [] tail pos)) s) = .ok t := by
  have room := Binary.expectedRoom ok
  cases n with
  | zero => contradiction
  | succ n =>
    rw [BodyLimits.Failure.expectedSucc] at ok
    rw [indirect .block] at ok
    have free := uncharged plain scanner
    have pass : visit (i+2) q (valueBudget q n s) (.block false (.mk [] tail pos)) = .ok () :=
      BranchChild.passes (d := i+2) .block ok
    have bound : charge q s < n := (valueSite (d := i+2) ok).2
    cases n with
    | zero => contradiction
    | succ n =>
      rw [valueBudget,free,Nat.sub_zero,Nat.add_sub_cancel] at pass
      have body : (values d w [] tail).run b = .ok (v,z) := by
        simpa only [values,List.forIn_nil,pure_bind] using run
      cases n with
      | zero => contradiction
      | succ n =>
        rw [blockSucc] at pass
        obtain ⟨_,term⟩ := Nested.sequence frame body layout scanner pass child
        have blockTerm := valueBlock pos s plain term
        simp [trAt.eq_def,blockTerm,Bind.bind,Except.bind,STm.at,Tm.at?,Tm.cast,pure,Except.pure]

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Conditional