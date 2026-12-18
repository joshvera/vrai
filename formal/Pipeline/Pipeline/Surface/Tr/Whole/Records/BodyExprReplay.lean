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

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
