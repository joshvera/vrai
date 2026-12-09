import Composed.EffectFailed

/-!
# Adequacy: coverage excludes the driver that does nothing

`Handler.null`, whose every call fails, meets `HSim` and `FSim` (`null_hsim`, `null_fsim`), so
the driver theorem over attempts holds of a driver that writes no operation. The obligation
that excludes it is coverage, a simulation of the model by the driver: `covering_attempts`
(every behaviour of the model is the log of an execution with no failed attempt),
`line_logs_agree`, and `null_not_covering`, `null_not_covers`.
-/

set_option linter.unusedSectionVars false

namespace Composed

namespace Prog

variable {E : Type → Type} {σ ε α : Type} {W : Type} [DecidableEq W] {Lab Ob : Type}
  [DecidableEq Ob] {A : Type} [DecidableEq A]

/-! ## Adequacy: coverage excludes the driver that does nothing -/

section Adequacy

variable {σ₁ σ₂ : Type}

/-- The null driver simulates every model handler through every relation: it has no good
outcome. -/
theorem null_hsim (e : ε) (R : σ₁ → σ₂ → Prop) (h₂ : Handler E σ₂ ε) :
    HSim R (Handler.null e) h₂ := by
  intro β c s₁ s₂ b s₁' _ ho
  simp [Handler.null, Act.run_fail] at ho

/-- Its failures are atomic, so it meets the simulation on failed outcomes too. -/
theorem null_fsim (e : ε) (keep : ε → Bool) (R : σ₁ → σ₂ → Prop) :
    FSim keep R Eq (Handler.null (E := E) e) := by
  intro β c s₁ s₂ e' s₁' hR _ ho
  have : e' = e ∧ s₁' = s₁ := by simpa [Handler.null, Act.run_fail] using ho
  exact ⟨s₂, rfl, this.2 ▸ hR⟩

/-- **Coverage.** The driver simulates the model on good outcomes (`HSim` from the model to the
driver, through `R'`; on one state type this is `Covers`, by `covers_iff_hsim`). Then every
behaviour of the model is the log of an execution of the driver with no failed attempt. With
the driver theorem, the logs of lines the validator accepts are those the driver can write
(`line_logs_agree`). -/
theorem covering_attempts {R' : σ₂ → σ₁ → Prop} {h₁ : Handler E σ₁ ε} {h₂ : Handler E σ₂ ε}
    (hc : HSim R' h₂ h₁) (M : Matcher E W) (N : OpName E A) {acts₁ : Lab → Prog E σ₁ ε α}
    {acts₂ : Lab → Prog E σ₂ ε α} (ha : ∀ l, PSim R' (acts₂ l) (acts₁ l))
    {view₁ : σ₁ → Ob} {view₂ : σ₂ → Ob} (hv : ∀ s₂ s₁, R' s₂ s₁ → view₂ s₂ = view₁ s₁)
    (rc : Recover E σ₁ ε) {s₁ : σ₁} {s₂ s₂' : σ₂} {lines : List (Line Lab W Ob)} (hR : R' s₂ s₁)
    (hs : Steps (WStep h₂ M acts₂ view₂) s₂ lines s₂') :
    ∃ s₁', Steps (AttStep rc h₁ M N acts₁ view₁) (.live s₁) (lines.map .line) (.live s₁') ∧
      R' s₂' s₁' := by
  obtain ⟨s₁', hst, hR'⟩ := steps_sim hc M ha hv hs s₁ hR
  exact ⟨s₁', steps_attempts rc N hst, hR'⟩

/-- **With coverage, the driver writes exactly the model's logs of lines**, from related
states: simulation gives one direction (the driver theorem), coverage the other. -/
theorem line_logs_agree {R : σ₁ → σ₂ → Prop} {R' : σ₂ → σ₁ → Prop} {h₁ : Handler E σ₁ ε}
    {h₂ : Handler E σ₂ ε} (hh : HSim R h₁ h₂) (hc : HSim R' h₂ h₁) (M : Matcher E W)
    {acts₁ : Lab → Prog E σ₁ ε α} {acts₂ : Lab → Prog E σ₂ ε α}
    (ha : ∀ l, PSim R (acts₁ l) (acts₂ l)) (hb : ∀ l, PSim R' (acts₂ l) (acts₁ l))
    {view₁ : σ₁ → Ob} {view₂ : σ₂ → Ob} (hv : ∀ s₁ s₂, R s₁ s₂ → view₁ s₁ = view₂ s₂)
    (hv' : ∀ s₂ s₁, R' s₂ s₁ → view₂ s₂ = view₁ s₁) {s₁ : σ₁} {s₂ : σ₂} (hR : R s₁ s₂)
    (hR' : R' s₂ s₁) (lines : List (Line Lab W Ob)) :
    (∃ s₁', Steps (WStep h₁ M acts₁ view₁) s₁ lines s₁') ↔
      ∃ s₂', Steps (WStep h₂ M acts₂ view₂) s₂ lines s₂' :=
  ⟨fun ⟨_, hs⟩ => let ⟨s₂', hst, _⟩ := steps_sim hh M ha hv hs s₂ hR; ⟨s₂', hst⟩,
   fun ⟨_, hs⟩ => let ⟨s₁', hst, _⟩ := steps_sim hc M hb hv' hs s₁ hR'; ⟨s₁', hst⟩⟩

/-- **The null driver covers no model that can do anything**: where an operation of the model
has a good outcome from a related state, the null driver does not simulate it. -/
theorem null_not_covering {R' : σ₂ → σ₁ → Prop} {h₂ : Handler E σ₂ ε} (e : ε) {β : Type}
    {c : E β} {s₁ : σ₁} {s₂ s₂' : σ₂} {b : β} (hR : R' s₂ s₁)
    (ho : (h₂ β c).Run s₂ (.ok b s₂')) : ¬ HSim R' h₂ (Handler.null e) := by
  intro hc
  obtain ⟨s₁', ho₁, -⟩ := hc β c s₂ s₁ b s₂' hR ho
  simp [Handler.null, Act.run_fail] at ho₁

theorem null_not_covers {h₂ : Handler E σ ε} (e : ε) {β : Type} {c : E β} {s s' : σ} {b : β}
    (ho : (h₂ β c).Run s (.ok b s')) : ¬ Covers (Handler.null e) h₂ :=
  fun hc => null_not_covering e rfl ho ((covers_iff_hsim _ _).1 hc)

end Adequacy

end Prog

end Composed
