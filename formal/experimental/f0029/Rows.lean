import Assignment
import Base

namespace F0029
open TypedTLA

/-- The checker records a decision on each result edge. There is no
constructor for silently omitting the narrowing on a Nat edge. -/
inductive Mark : Destination → Type where
  | keep : Mark .int
  | narrow : Mark .nat

def record : (d : Destination) → Mark d
  | .int => .keep
  | .nat => .narrow

/-- A flat, source-indexed list of guard/arm pairs and one fallback.
Each arm can have its own lexical bindings. No suffix is checked twice. -/
inductive Rows (Γ : Scope Kind) (d : Destination) : Term → Type where
  | last : Evidence Γ e .int → Mark d → Rows Γ d e
  | cons : Evidence Γ c .bool → Evidence Γ a .int → Mark d →
      Rows Γ d b → Rows Γ d (.branch c a b)

def checkRows (Γ : Scope Kind) (d : Destination) : (e : Term) → Option (Rows Γ d e)
  | .branch c a b => do
    let test ← expect .bool (elaborate Γ c)
    let arm ← expect .int (elaborate Γ a)
    let rest ← checkRows Γ d b
    return .cons test arm (record d) rest
  | e => do
    let v ← expect .int (elaborate Γ e)
    return .last v (record d)

variable {Γ : Scope Kind} {d : Destination} {e : Term}

theorem rowsComplete (d : Destination) (h : Valid Γ e .int) :
    ∃ rs, checkRows Γ d e = some rs := by
  induction e with
  | branch c a b _ _ ib =>
    cases h with
    | branch hc ha hb =>
      obtain ⟨test, ht⟩ := hc.complete
      obtain ⟨arm, hv⟩ := ha.complete
      obtain ⟨rest, hr⟩ := ib hb
      exact ⟨.cons test arm (record d) rest, by simp [checkRows, ht, hv, hr]⟩
  | _ =>
    obtain ⟨v, hv⟩ := h.complete
    exact ⟨.last v (record d), by simp [checkRows, hv]⟩

/-- The same let/test/empty choice as Tr.toNat, without literal folding.
The temporary shadows only inside the comparison, never in its input. -/
def Mark.emit {d} : Mark d → Expr → Expr
  | .keep, x => x
  | .narrow, x =>
    .letIn "n" x (.ite (.le (.intLit 0) (.var "n")) (.var "n")
      (.choose "_" .setEmpty (.boolLit true)))

def Rows.emit {e} : Rows Γ d e → Expr
  | .last v m => m.emit v.emit
  | .cons c a m rest => .ite c.emit (m.emit a.emit) rest.emit

def Meets (Γ : Scope Kind) (d : Destination) (e : Term) (code : Expr) : Prop :=
  HasType (liftScope layout Γ) code .int ∧
  ∀ ρ, evalM cfg FnEnv.empty (liftScope encode ρ) code = result (d.meet (observe ρ e))

theorem Mark.correct (m : Mark d) (v : Evidence Γ e .int) :
    Meets Γ d e (m.emit v.emit) := by
  cases m with
  | keep => exact ⟨v.typed, v.preserves⟩
  | narrow =>
    constructor
    · have read : HasType (TyEnv.extend (liftScope layout Γ) "n" .int) (.var "n") .int :=
        .var (by simp [TyEnv.extend])
      exact .letIn v.typed (.ite (.le .intLit read) read (.choose .setEmpty .boolLit))
    intro ρ
    rw [emit, evalM, v.preserves ρ]
    cases observe ρ e with
    | none => rfl
    | some x =>
      cases x with
      | int z =>
        by_cases h : 0 ≤ z
        · simp [result, encode, evalM, ValEnv.extend, Destination.meet, h, Int.not_lt.mpr h,
            IntMode.chk, inI64b]
        · have neg : z < 0 := by omega
          simp [result, encode, evalM, ValEnv.extend, Destination.meet, h, neg,
            IntMode.chk, inI64b, sortVals, evalChooseSorted]
      | _ => rfl

/-- Distributing conversion to the arms agrees with one source conversion
after the join. A faulting guard never falls through to the next row. -/
theorem Rows.correct (rs : Rows Γ d e) :
    Valid Γ e .int ∧ Meets Γ d e rs.emit := by
  induction rs with
  | last v m => exact ⟨v.valid, m.correct v⟩
  | @cons c a b test arm m rest ih =>
    obtain ⟨valid, typed, tail⟩ := ih
    obtain ⟨yes, selected⟩ := m.correct arm
    refine ⟨.branch test.valid arm.valid valid, .ite test.typed yes typed, ?_⟩
    intro ρ
    rw [emit, evalM, test.preserves ρ, selected ρ, tail ρ, observe]
    cases observe ρ c with
    | none => cases d <;> rfl
    | some v =>
      cases v with
      | bool p => cases p <;> rfl
      | _ => cases d <;> rfl

end F0029
