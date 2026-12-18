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

theorem PartsAt.narrow (fromInt : src = .int ∨ ∃ lo hi, src = .range lo hi) :
    PartsAt c (n+1) src .nat .int := by
  intro Φ Γ a
  rcases fromInt with rfl | ⟨_,_,rfl⟩
  all_goals
    rw [natParts]
    refine ⟨some (Tm.le (Tm.intLit 0) a),?_⟩
    simp [Bind.bind,Except.bind,pure,Except.pure,Tm.at?,Tm.cast]

theorem PartsAt.option (child : PartsAt c n src dst τ) :
    PartsAt c (n+1) (.option src) (.option dst) (.sum .bool τ) := by
  intro Φ Γ a
  obtain ⟨v,read⟩ := boundRead (Φ := Φ) (Γ := Γ) (c.temp s!"natElement{n}") τ
  obtain ⟨p,ok⟩ := child v
  rw [natParts]
  dsimp only
  split
  · exact ⟨_,rfl⟩
  cases p <;> simp only [read,ok,Bind.bind,Except.bind,pure,Except.pure,Tm.at?,
    ↓reduceDIte] <;> exact ⟨_,rfl⟩

theorem PartsAt.set (child : PartsAt c n src dst τ) :
    PartsAt c (n+1) (.set src) (.set dst) (.set τ) := by
  intro Φ Γ a
  obtain ⟨v,read⟩ := boundRead (Φ := Φ) (Γ := Γ) (c.temp s!"natElement{n}") τ
  obtain ⟨p,ok⟩ := child v
  rw [natParts]
  dsimp only
  split
  · exact ⟨_,rfl⟩
  cases p <;> simp only [read,ok,Bind.bind,Except.bind,pure,Except.pure,Tm.at?,
    ↓reduceDIte] <;> exact ⟨_,rfl⟩

/-- A map value is read with the key in scope. The generated map
binder remains visible there, regardless of the source locals. -/
theorem PartsAt.map {left right : CTy} {κ : Ty} (child : PartsAt c n src dst τ) :
    PartsAt c (n+1) (.map left src) (.map right dst) (.map κ τ) := by
  intro Φ Γ a
  let x := c.temp s!"natElement{n}"
  let m := c.temp s!"natValue{n}"
  let Δ := Γ.extend m (.map κ τ)
  have ne : m ≠ x := by
    simp [m,x,Cx.temp,generated,String.append_left_inj]
    intro eq
    change String.ofList (("natValue" ++ toString n).toList.flatMap _) =
      String.ofList (("natElement" ++ toString n).toList.flatMap _) at eq
    simp only [String.toList_append,List.flatMap_append,String.ofList_inj] at eq
    exact (by decide : "natValue".toList ≠ "natElement".toList) (List.append_cancel_right eq)
  obtain ⟨key,get⟩ := boundRead (Φ := Φ) (Γ := Δ) x κ
  obtain ⟨mv,read⟩ := BodyStmt.Guard.variableRead (Φ := Φ) (Γ := Δ.extend x κ)
    (x := m) (ξ := .map κ τ) (by simp [Δ,TyEnv.extend,ne])
  obtain ⟨_,whole⟩ := boundRead (Φ := Φ) (Γ := Γ) m (.map κ τ)
  obtain ⟨p,ok⟩ := child (Tm.mapIdx mv key)
  dsimp only [Δ,x,m] at read whole get ok
  rw [natParts]
  dsimp only
  split
  · exact ⟨_,rfl⟩
  cases p <;> simp only [read,whole,get,ok,Bind.bind,Except.bind,pure,Except.pure,Tm.at?,
    ↓reduceDIte] <;> exact ⟨_,rfl⟩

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
