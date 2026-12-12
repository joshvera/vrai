import Discipline.Term

/-!
# Deciding the discipline on translated terms

`wtB` decides `Source.WT` and `committedB` decides `Source.SCommitted` of a translated term:
`wtB_sound` and `committedB_sound` show that a term they accept has the property, for every
model (`Den`), so the theorems of `EffectSource.lean` and `EffectSourceCommit.lean` (adequacy,
the frame, representation independence, `source_commit`, `discipline`) apply to it.

The checks are exact on `ITm`, except that a choice over a domain (`ADesc.oneOf`) is taken to
be a guard: whether a domain can be empty is not decided.
-/

namespace Discipline

open SpockIR
open Composed
open Composed.Source (Var WT SCommitted SNoGuard SOpFree SCommittedR SOpFreeR)

/-! ## Opacity and linearity -/

/-- Decides `WT Γ ℓ`: the rules of `Source.WT` for the forms `ITm` has. -/
def wtB : List Var → Var → ITm → Bool
  | Γ, ℓ, .ret x h => h == ℓ && Γ.contains x
  | Γ, ℓ, .act x _ ys k => ys.all Γ.contains && x != ℓ && wtB (x :: Γ) ℓ k
  | Γ, ℓ, .op h' x _ _ h ys k =>
      h == ℓ && ys.all Γ.contains && !Γ.contains h' && x != h' && wtB (x :: Γ) h' k
  | Γ, ℓ, .ite _ x e₁ e₂ => Γ.contains x && wtB Γ ℓ e₁ && wtB Γ ℓ e₂
  | Γ, ℓ, .bnd h' x e₁ e₂ => wtB Γ ℓ e₁ && !Γ.contains h' && x != h' && wtB (x :: Γ) h' e₂
  | Γ, ℓ, .fill h' x _ h ys k =>
      h == ℓ && ys.all Γ.contains && !Γ.contains h' && x != h' && wtB (x :: Γ) h' k
  | Γ, ℓ, .rd x _ _ h ys k =>
      h == ℓ && ys.all Γ.contains && !Γ.contains h && x != h && wtB (x :: Γ) h k

/-- **The checker's typing is the calculus's**: an accepted term is well typed. -/
theorem wtB_sound (K : Den) : ∀ (e : ITm) {Γ : List Var} {ℓ : Var}, wtB Γ ℓ e = true →
    WT Γ ℓ (e.toTm K) := by
  intro e
  induction e with
  | ret x h =>
    intro Γ ℓ hc
    simp only [wtB, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hc
    obtain ⟨rfl, hx⟩ := hc
    exact WT.ret hx
  | act x d ys k ih =>
    intro Γ ℓ hc
    simp only [wtB, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, bne_iff_ne,
      ne_eq] at hc
    obtain ⟨⟨hys, hx⟩, hk⟩ := hc
    exact WT.act hys hx (ih hk)
  | op h' x n b h ys k ih =>
    intro Γ ℓ hc
    simp only [wtB, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem,
      Bool.not_eq_true', bne_iff_ne, ne_eq] at hc
    obtain ⟨⟨⟨⟨rfl, hys⟩, hh'⟩, hx⟩, hk⟩ := hc
    exact WT.op hys (by simpa using hh') hx (ih hk)
  | ite p x e₁ e₂ ih₁ ih₂ =>
    intro Γ ℓ hc
    simp only [wtB, Bool.and_eq_true, List.contains_iff_mem] at hc
    obtain ⟨⟨hx, h₁⟩, h₂⟩ := hc
    exact WT.ite hx (ih₁ h₁) (ih₂ h₂)
  | bnd h' x e₁ e₂ ih₁ ih₂ =>
    intro Γ ℓ hc
    simp only [wtB, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at hc
    obtain ⟨⟨⟨h₁, hh'⟩, hx⟩, h₂⟩ := hc
    exact WT.bnd (ih₁ h₁) (by simpa using hh') hx (ih₂ h₂)
  | fill h' x pre h ys k ih =>
    intro Γ ℓ hc
    simp only [wtB, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem,
      Bool.not_eq_true', bne_iff_ne, ne_eq] at hc
    obtain ⟨⟨⟨⟨rfl, hys⟩, hh'⟩, hx⟩, hk⟩ := hc
    exact WT.op hys (by simpa using hh') hx (ih hk)
  | rd x n pre h ys k ih =>
    intro Γ ℓ hc
    simp only [wtB, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem,
      Bool.not_eq_true', bne_iff_ne, ne_eq] at hc
    obtain ⟨⟨⟨⟨rfl, hys⟩, hh'⟩, hx⟩, hk⟩ := hc
    exact WT.op hys (by simpa using hh') hx (ih hk)

/-! ## Commit -/

theorem noGuard_liftM (m : M Val) : (liftM m).NoGuard := by
  cases m <;> exact Act.noGuard_det

/-- Steps the checker counts as no guard are none, for every datum they read. -/
theorem ADesc.noGuardB_sound (K : Den) : ∀ (d : ADesc), d.noGuardB = true →
    ∀ ds, (d.run K ds).NoGuard := by
  intro d hd ds
  cases d with
  | letE l e => exact noGuard_liftM _
  | val e => exact noGuard_liftM _
  | args es => exact noGuard_liftM _
  | argsK es => exact noGuard_liftM _
  | frame a => exact noGuard_liftM _
  | put l w => exact Act.noGuard_det
  | cond e => exact noGuard_liftM _
  | oneOf l d => simp [ADesc.noGuardB] at hd
  | choice n =>
    simp only [ADesc.noGuardB, bne_iff_ne, ne_eq] at hd
    refine Act.noGuard_pick ?_
    simp only [ne_eq, List.map_eq_nil_iff, List.range_eq_nil]
    exact hd
  | arms e pats => exact noGuard_liftM _
  | second =>
    simp only [ADesc.run]
    split <;> exact Act.noGuard_det
  | rargs es => exact noGuard_liftM _
  | asBool => exact noGuard_liftM _


/-- No operation. -/
def opFreeB : ITm → Bool
  | .ret _ _ => true
  | .act _ _ _ k => opFreeB k
  | .op .. | .fill .. | .rd .. => false
  | .ite _ _ e₁ e₂ => opFreeB e₁ && opFreeB e₂
  | .bnd _ _ e₁ e₂ => opFreeB e₁ && opFreeB e₂

/-- No step is a guard. -/
def noGuardB : ITm → Bool
  | .ret _ _ => true
  | .act _ d _ k => d.noGuardB && noGuardB k
  | .op _ _ _ _ _ _ k => noGuardB k
  | .ite _ _ e₁ e₂ => noGuardB e₁ && noGuardB e₂
  | .bnd _ _ e₁ e₂ => noGuardB e₁ && noGuardB e₂
  | .fill _ _ _ _ _ k => noGuardB k
  | .rd _ _ _ _ _ k => noGuardB k

/-- Decides `SCommitted`: the recursion of `Source.SCommitted`. -/
def committedB : ITm → Bool
  | .ret _ _ => true
  | .act _ _ _ k => committedB k
  | .op _ _ _ _ _ _ k => noGuardB k
  | .ite _ _ e₁ e₂ => committedB e₁ && committedB e₂
  | .bnd _ _ e₁ e₂ => (opFreeB e₁ && committedB e₂) || (committedB e₁ && noGuardB e₂)
  | .fill _ _ _ _ _ k => noGuardB k
  | .rd _ _ _ _ _ k => noGuardB k

theorem opFreeB_sound (K : Den) : ∀ (e : ITm), opFreeB e = true → SOpFree (e.toTm K) := by
  intro e
  induction e with
  | ret => intro _; exact True.intro
  | act x d ys k ih => intro h; exact ih h
  | op => intro h; simp [opFreeB] at h
  | fill => intro h; simp [opFreeB] at h
  | rd => intro h; simp [opFreeB] at h
  | ite p x e₁ e₂ ih₁ ih₂ =>
    intro h; simp only [opFreeB, Bool.and_eq_true] at h; exact ⟨ih₁ h.1, ih₂ h.2⟩
  | bnd h' x e₁ e₂ ih₁ ih₂ =>
    intro h; simp only [opFreeB, Bool.and_eq_true] at h; exact ⟨ih₁ h.1, ih₂ h.2⟩

theorem noGuardB_sound (K : Den) : ∀ (e : ITm), noGuardB e = true → SNoGuard (e.toTm K) := by
  intro e
  induction e with
  | ret => intro _; exact True.intro
  | act x d ys k ih =>
    intro h; simp only [noGuardB, Bool.and_eq_true] at h
    exact ⟨d.noGuardB_sound K h.1, ih h.2⟩
  | op h' x n b h ys k ih => intro hc; exact ih hc
  | ite p x e₁ e₂ ih₁ ih₂ =>
    intro h; simp only [noGuardB, Bool.and_eq_true] at h; exact ⟨ih₁ h.1, ih₂ h.2⟩
  | bnd h' x e₁ e₂ ih₁ ih₂ =>
    intro h; simp only [noGuardB, Bool.and_eq_true] at h; exact ⟨ih₁ h.1, ih₂ h.2⟩
  | fill h' x pre h ys k ih => intro hc; exact ih hc
  | rd x n pre h ys k ih => intro hc; exact ih hc

/-- **The checker's commit rule is the calculus's.** -/
theorem committedB_sound (K : Den) : ∀ (e : ITm), committedB e = true →
    SCommitted (e.toTm K) := by
  intro e
  induction e with
  | ret => intro _; exact True.intro
  | act x d ys k ih => intro h; exact ih h
  | op h' x n b h ys k ih => intro hc; exact noGuardB_sound K k hc
  | ite p x e₁ e₂ ih₁ ih₂ =>
    intro h; simp only [committedB, Bool.and_eq_true] at h; exact ⟨ih₁ h.1, ih₂ h.2⟩
  | bnd h' x e₁ e₂ ih₁ ih₂ =>
    intro h
    simp only [committedB, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Or.inl ⟨opFreeB_sound K e₁ h₁, ih₂ h₂⟩
    · exact Or.inr ⟨ih₁ h₁, noGuardB_sound K e₂ h₂⟩
  | fill h' x pre h ys k ih => intro hc; exact noGuardB_sound K k hc
  | rd x n pre h ys k ih => intro hc; exact noGuardB_sound K k hc

/-! ## Commit with reads

A read (`ITm.rd`) is not a commit point (`Source.SCommittedR RdE`): a guard may follow reads
that no operation precedes. `committedB` counts a read as an operation, so a term it accepts is
`SCommitted`; `committedRB` decides `SCommittedR RdE`. -/

/-- No operation but reads. -/
def opFreeRB : ITm → Bool
  | .ret _ _ => true
  | .act _ _ _ k => opFreeRB k
  | .op .. | .fill .. => false
  | .rd _ _ _ _ _ k => opFreeRB k
  | .ite _ _ e₁ e₂ => opFreeRB e₁ && opFreeRB e₂
  | .bnd _ _ e₁ e₂ => opFreeRB e₁ && opFreeRB e₂

/-- Decides `SCommittedR RdE`: the recursion of `Source.SCommittedR`. -/
def committedRB : ITm → Bool
  | .ret _ _ => true
  | .act _ _ _ k => committedRB k
  | .op _ _ _ _ _ _ k => noGuardB k
  | .ite _ _ e₁ e₂ => committedRB e₁ && committedRB e₂
  | .bnd _ _ e₁ e₂ => (opFreeRB e₁ && committedRB e₂) || (committedRB e₁ && noGuardB e₂)
  | .fill _ _ _ _ _ k => noGuardB k
  | .rd _ _ _ _ _ k => committedRB k || noGuardB k

theorem opFreeRB_sound (K : Den) : ∀ (e : ITm), opFreeRB e = true →
    SOpFreeR RdE (e.toTm K) := by
  intro e
  induction e with
  | ret => intro _; exact True.intro
  | act x d ys k ih => intro h; exact ih h
  | op => intro h; simp [opFreeRB] at h
  | fill => intro h; simp [opFreeRB] at h
  | rd x n pre h ys k ih => intro hc; exact ⟨fun _ => rfl, ih hc⟩
  | ite p x e₁ e₂ ih₁ ih₂ =>
    intro h; simp only [opFreeRB, Bool.and_eq_true] at h; exact ⟨ih₁ h.1, ih₂ h.2⟩
  | bnd h' x e₁ e₂ ih₁ ih₂ =>
    intro h; simp only [opFreeRB, Bool.and_eq_true] at h; exact ⟨ih₁ h.1, ih₂ h.2⟩

/-- **The checker's commit rule with reads is the calculus's.** -/
theorem committedRB_sound (K : Den) : ∀ (e : ITm), committedRB e = true →
    SCommittedR RdE (e.toTm K) := by
  intro e
  induction e with
  | ret => intro _; exact True.intro
  | act x d ys k ih => intro h; exact ih h
  | op h' x n b h ys k ih => intro hc; exact Or.inr (noGuardB_sound K k hc)
  | ite p x e₁ e₂ ih₁ ih₂ =>
    intro h; simp only [committedRB, Bool.and_eq_true] at h; exact ⟨ih₁ h.1, ih₂ h.2⟩
  | bnd h' x e₁ e₂ ih₁ ih₂ =>
    intro h
    simp only [committedRB, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Or.inl ⟨opFreeRB_sound K e₁ h₁, ih₂ h₂⟩
    · exact Or.inr ⟨ih₁ h₁, noGuardB_sound K e₂ h₂⟩
  | fill h' x pre h ys k ih => intro hc; exact Or.inr (noGuardB_sound K k hc)
  | rd x n pre h ys k ih =>
    intro hc
    simp only [committedRB, Bool.or_eq_true] at hc
    rcases hc with hc | hc
    · exact Or.inl ⟨fun _ => rfl, ih hc⟩
    · exact Or.inr (noGuardB_sound K k hc)

/-- Both checks. -/
def disciplineB (Γ : List Var) (ℓ : Var) (e : ITm) : Bool := wtB Γ ℓ e && committedB e

/-- **An accepted term is well typed and committed.** -/
theorem disciplineB_sound (K : Den) {Γ : List Var} {ℓ : Var} {e : ITm}
    (h : disciplineB Γ ℓ e = true) : WT Γ ℓ (e.toTm K) ∧ SCommitted (e.toTm K) := by
  simp only [disciplineB, Bool.and_eq_true] at h
  exact ⟨wtB_sound K e h.1, committedB_sound K e h.2⟩

theorem opFreeRB_of_opFreeB : ∀ (e : ITm), opFreeB e = true → opFreeRB e = true := by
  intro e
  induction e with
  | ret => intro _; rfl
  | act x d ys k ih => intro h; exact ih h
  | op => intro h; simp [opFreeB] at h
  | fill => intro h; simp [opFreeB] at h
  | rd => intro h; simp [opFreeB] at h
  | ite p x e₁ e₂ ih₁ ih₂ =>
    intro h; simp only [opFreeB, opFreeRB, Bool.and_eq_true] at h ⊢; exact ⟨ih₁ h.1, ih₂ h.2⟩
  | bnd h' x e₁ e₂ ih₁ ih₂ =>
    intro h; simp only [opFreeB, opFreeRB, Bool.and_eq_true] at h ⊢; exact ⟨ih₁ h.1, ih₂ h.2⟩

theorem committedRB_of_committedB : ∀ (e : ITm), committedB e = true → committedRB e = true := by
  intro e
  induction e with
  | ret => intro _; rfl
  | act x d ys k ih => intro h; exact ih h
  | op => intro h; exact h
  | fill => intro h; exact h
  | rd x n pre h ys k ih =>
    intro hc; simp only [committedB] at hc; simp [committedRB, hc]
  | ite p x e₁ e₂ ih₁ ih₂ =>
    intro h; simp only [committedB, committedRB, Bool.and_eq_true] at h ⊢; exact ⟨ih₁ h.1, ih₂ h.2⟩
  | bnd h' x e₁ e₂ ih₁ ih₂ =>
    intro h
    simp only [committedB, committedRB, Bool.or_eq_true, Bool.and_eq_true] at h ⊢
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Or.inl ⟨opFreeRB_of_opFreeB e₁ h₁, ih₂ h₂⟩
    · exact Or.inr ⟨ih₁ h₁, h₂⟩

/-- Both checks, reads not counted as commit points. -/
def disciplineRB (Γ : List Var) (ℓ : Var) (e : ITm) : Bool := wtB Γ ℓ e && committedRB e

/-- **An accepted term is well typed and committed with reads.** -/
theorem disciplineRB_sound (K : Den) {Γ : List Var} {ℓ : Var} {e : ITm}
    (h : disciplineRB Γ ℓ e = true) : WT Γ ℓ (e.toTm K) ∧ SCommittedR RdE (e.toTm K) := by
  simp only [disciplineRB, Bool.and_eq_true] at h
  exact ⟨wtB_sound K e h.1, committedRB_sound K e h.2⟩

/-- A term accepted by the strict check is accepted with reads. -/
theorem disciplineRB_of_disciplineB {Γ : List Var} {ℓ : Var} {e : ITm}
    (h : disciplineB Γ ℓ e = true) : disciplineRB Γ ℓ e = true := by
  simp only [disciplineB, disciplineRB, Bool.and_eq_true] at h ⊢
  exact ⟨h.1, committedRB_of_committedB e h.2⟩

end Discipline
