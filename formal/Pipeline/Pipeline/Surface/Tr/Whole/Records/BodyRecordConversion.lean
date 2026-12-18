import Pipeline.Surface.Tr.Whole.Records.BodyRecordStructScan
import Pipeline.Surface.Tr.Whole.Records.BodyStmtGuardFields

/-! F0019, #440. Nested Nat conversions at written destinations.
The scan bounds recursion on source and destination types. The
translated child already has the destination layout. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
open _root_.Surface TypedTLA
open Front (CTy lay layDepth)
open BodyLimits (conversion)

variable {Φ : FnTyEnv} {Γ : TyEnv} {c : Cx} {src dst : CTy} {τ : Ty}
  {k n : Nat} {e : SExpr}

def PartsAt (c : Cx) (n : Nat) (src dst : CTy) (τ : Ty) : Prop :=
  ∀ {Φ Γ} (a : Tm Φ Γ τ), ∃ p, natParts c n Γ src dst ⟨τ,a⟩ = .ok p

theorem PartsAt.same : PartsAt c (n+1) dst dst τ := by
  intro Φ Γ a
  refine ⟨none,?_⟩
  rw [natParts.eq_def]
  simp [pure,Except.pure]

private theorem boundRead (x : Var) (τ : Ty) :
    ∃ a, varAt (Φ := Φ) (Γ := Γ.extend x τ) x τ = .ok a :=
  BodyStmt.Guard.variableRead (by simp [TyEnv.extend])

theorem PartsAt.meet (parts : PartsAt c 64 src dst τ) (a : Tm Φ Γ τ) :
    ∃ b, natMeet c src dst ⟨τ,a⟩ = .ok ⟨τ,b⟩ := by
  obtain ⟨v,read⟩ := boundRead (Φ := Φ) (Γ := Γ) (c.temp "natMap") τ
  obtain ⟨p,ok⟩ := parts v
  unfold natMeet
  cases p <;> simp only [read,ok,Bind.bind,Except.bind,pure,Except.pure] <;> exact ⟨_,rfl⟩

theorem nestedDestination (nested : natNested dst = true)
    (plain : c.wantAtRec c.unit e.sp = none) (read : c.tyAtRec c.unit e.sp = some src)
    (ready : BodyExpr.Ready k Φ Γ c e τ) (parts : PartsAt c 64 src dst τ) :
    ∃ a, trDest (k+2) Φ Γ c dst τ e = .ok a := by
  obtain ⟨v,atTy⟩ := ready.2
  obtain ⟨a,ok⟩ := parts.meet v
  refine ⟨a,?_⟩
  rw [trDest]
  simp [plain,nested,read,atTy,ok,Bind.bind,Except.bind,pure,Except.pure,Tm.at?,Tm.cast]

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
