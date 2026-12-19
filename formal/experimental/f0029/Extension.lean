import Rows

namespace F0029.Assignment
open TypedTLA

def translate (Γ : Scope Kind) (s : Assignment) : Option (Kind × Expr) := do
  let rows ← checkRows Γ s.dst s.rhs
  let ⟨t, body⟩ ← elaborate (put Γ s.name .int) s.body
  return (t, .letIn s.name rows.emit body.emit)

def Agrees (s : Assignment) (code : Expr) : Prop :=
  ∀ ρ, evalM cfg FnEnv.empty (liftScope encode ρ) code = result (s.observe ρ)

variable {Γ : Scope Kind} {s : Assignment} {t : Kind}

/-- Every output is well typed and preserves the independent assignment
semantics, including an unused binding whose conversion faults. -/
theorem accepted {code} (h : translate Γ s = some (t, code)) :
    Valid Γ s t ∧ HasType (liftScope layout Γ) code (layout t) ∧ Agrees s code := by
  cases hr : checkRows Γ s.dst s.rhs with
  | none => simp [translate, hr] at h
  | some rows =>
    cases hb : elaborate (put Γ s.name .int) s.body with
    | none => simp [translate, hr, hb] at h
    | some p =>
      obtain ⟨u, body⟩ := p
      simp [translate, hr, hb] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨rhs, typed, agree⟩ := rows.correct
      have ht := body.typed
      rw [lift_put] at ht
      refine ⟨⟨rhs, body.valid⟩, .letIn typed ht, ?_⟩
      intro ρ
      rw [evalM, agree ρ, observe]
      cases s.dst.meet (F0029.observe ρ s.rhs) with
      | none => rfl
      | some v =>
        have same := body.preserves (put ρ s.name v)
        rw [lift_put] at same
        exact same

theorem endToEnd (h : Valid Γ s t) :
    ∃ code, translate Γ s = some (t, code) ∧
      HasType (liftScope layout Γ) code (layout t) ∧ Agrees s code := by
  obtain ⟨rows, hr⟩ := rowsComplete s.dst h.1
  obtain ⟨body, hb⟩ := h.2.complete
  have ok : translate Γ s = some (t, .letIn s.name rows.emit body.emit) := by
    simp [translate, hr, hb]
  exact ⟨_, ok, (accepted ok).2⟩

end F0029.Assignment
