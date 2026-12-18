import Pipeline.Surface.Tr.Whole.Records.BodyStmtProjection

/-! F0019, #440. Binary operators with two expected-type operands.
The scanner spends one unit for tr and one for trBinary. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Binary
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyLimits (Scanned ScanCx)
open BodyLimits.Failure (visit expected charge valueSite)
open BodyLayout ValueOperands
open BodyExpr (Logical Arithmetic ScalarOp Paired NumericRead scalar)
open Front (lay layDepth)

variable {st b z : St} {Γ : TyEnv} {c : Cx} {q : ScanCx} {d n i : Nat}
  {v : V} {σ τ : Ty} {w : Option Check.Ty} {t : Check.Ty} {s : Span}
  {x l r : SExpr} {op : BinaryOp} {mark : Option (Nat × Nat × Nat)}

/-- Depth of the scan and fuel of the translation are independent. -/
theorem expectedRoom (ok : expected i q n x = .ok ()) : 0 < n := by
  cases n with
  | zero =>
    obtain ⟨_,bad⟩ := BodyLimits.Failure.expectedZero (d := i) (c := q) (e := x)
    rw [bad] at ok
    contradiction
  | succ => exact Nat.succ_pos _

def Both (op : BinaryOp) := Logical op ∨ (∃ cmp, ScalarOp op cmp) ∨ Arithmetic op

theorem operands (kind : Both op)
    (ok : visit (i+1) q n (.value (.mk (.binary op l r) s)) = .ok ()) :
    let m := n - charge q s - 2
    0 < m ∧ expected i q m l = .ok () ∧ expected i q m r = .ok () := by
  have form : Form (.binary op l r) := by
    apply Form.binary
    rcases kind with (rfl | rfl | rfl) | ⟨_,cmp⟩ | arith
    all_goals first | decide | cases cmp <;> decide | cases arith <;> decide
  have eq : plan q (valueBudget q n s) (.binary op l r) =
      .two true (n - charge q s - 2) l r := by
    rcases kind with (rfl | rfl | rfl) | ⟨_,cmp⟩ | arith
    all_goals first | rfl | cases cmp <;> rfl | cases arith <;> rfl
  have left : expected i q (n - charge q s - 2) l = .ok () := by
    apply Edge.passes (child := .expected q (n - charge q s - 2) l) form _ ok
    rw [eq]
    exact .left (atType := true)
  refine ⟨expectedRoom left,left,?_⟩
  apply Edge.passes (child := .expected q (n - charge q s - 2) r) form _ ok
  rw [eq]
  exact .right

theorem wrap (skip : c.wantAtRec c.unit s = none ∨ c.met = some (c.unit,s.lo,s.hi))
    (room : 0 < n-2)
    (terms : ∃ t, trBinary (n-2+1) .empty Γ c op l r = .ok ⟨σ,t⟩) :
    ∃ t, tr n .empty Γ c (.mk (.binary op l r) s) = .ok ⟨σ,t⟩ := by
  rw [show n = n-2+1+1 by omega,tr]
  cases hit : c.wantAtRec c.unit s with
  | none => exact terms
  | some dst =>
    have same := skip.resolve_left (by simp [hit])
    simp only [same,bne_self_eq_false,Bool.false_eq_true,↓reduceIte]
    exact terms

/-- A numeric read is needed for dispatch. Its layout comes from the
scanned site and the surviving operand check. -/
def NumberChild (a : Cx) (Γ : TyEnv) (i n d : Nat) (b : St) (x : SExpr)
    (w : Option Check.Ty) : Prop :=
  ∀ {v z q}, BodyExpr.Frame a.st b Γ a → (Check.exprAt d x w).run b = .ok (v,z) →
    ScanCx.toCx q = scanCx { a with met := none } → expected i q n x = .ok () →
    TypeWrite.Survives a z x.sp ∧
    ∀ {σ}, lay a.st layDepth v.ty = some σ → ∃ u, trAt n .empty Γ a σ x = .ok u

theorem number (frame : BodyExpr.Frame c.st b Γ c)
    (run : (Check.exprAt d x w).run b = .ok (v,z))
    (scanner : q.toCx = scanCx { c with met := none })
    (ok : expected i q n x = .ok ()) (ty : scalar v.ty = some t)
    (child : NumberChild c Γ i n d b x w) :
    ∃ σ, lay c.st layDepth t = some σ ∧ NumericRead c x.sp σ ∧
      ∃ u, trAt n .empty Γ c σ x = .ok u := by
  obtain ⟨slot,term⟩ := child frame run scanner ok
  have site := expectedSite ok
  rw [scanner] at site
  obtain ⟨raw,read,comp,_⟩ := TypeWrite.agreement run frame.recording slot
  obtain ⟨σ,seen⟩ := BodyExpr.siteLayout (c := scanCx { c with met := none }) site read
  change lay c.st layDepth raw = some σ at seen
  rw [BodyExpr.compatibleLayout comp] at seen
  exact ⟨σ,(BodyExpr.scalarLayout ty _).symm.trans seen,rhsNumericRead run frame slot seen,term seen⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Binary
