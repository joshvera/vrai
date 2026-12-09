import Composed.EffectAttempt

/-!
# The simulation on failed outcomes

The driver theorem over attempts (`EffectAttemptDriver.lean`) asks that every failed attempt
the harness goes on after is matched by a gap of the model: `GapSim R Skip G₂`. `G₂ := Eq` is an
atomic failure; `G₂ := Reach H₂` is hidden steps of the model; a failure the harness does not
go on after needs no match, because the log ends there. This file states that obligation on
operations and derives the one on attempts, in a world.

* `FSim keep R G₂ h₁`: a failed operation of the driver, with an error the harness goes on
  after, leaves the driver related to a state the model's gap reaches (`fsim_none`,
  `fsim_atomic`, `FSim.mono`, `fsim_hid`).
* **No operation returned** (`Recover.world`): the failed attempt changed nothing, or is one
  failed operation of the action, run from the handler's state before the attempt
  (`skip_world_site`, from `runL_nil_site`). So `FSim` gives the obligation on attempts, for a
  reflexive gap (`skip_world`, `skip_world_eq`).
* **Operations returned** (`Recover.worldOps`): those operations are in no line, so the model
  matches them by its gap too (`OSim`), and the gap is reflexive and transitive
  (`skip_world_ops`).
-/

set_option linter.unusedSectionVars false

namespace Composed

namespace Prog

variable {E : Type → Type} {σ ε α : Type} {W : Type} [DecidableEq W] {Lab Ob : Type}
  [DecidableEq Ob] {A : Type} [DecidableEq A]

/-! ## The simulation on failed outcomes -/

section Generic

variable {S₁ S₂ : Type}

theorem pre_reach (H : S₁ → S₁ → Prop) : Pre (Reach H) := ⟨Reach.refl, Reach.trans⟩

/-- `gapSim_reach`, for a gap given as a `Pre`. -/
theorem Pre.gapSim_reach {R : S₁ → S₂ → Prop} {H₁ : S₁ → S₁ → Prop} {G₂ : S₂ → S₂ → Prop}
    (hP : Pre G₂) (hG : GapSim R H₁ G₂) : GapSim R (Reach H₁) G₂ :=
  Prog.gapSim_reach hP.refl (fun _ _ _ => hP.trans) hG

end Generic

theorem pre_world {ρ τ : Type} {G : τ → τ → Prop} (hP : Pre G) : Pre (World (ρ := ρ) G) :=
  ⟨fun _ => ⟨rfl, hP.refl _⟩, fun h₁ h₂ => ⟨h₁.1.trans h₂.1, hP.trans h₁.2 h₂.2⟩⟩

section Failed

variable {σ₁ σ₂ : Type}

/-- **The simulation on failed outcomes of operations.** A failed operation of the driver with
an error in `keep`, from related states, leaves the driver related to a state the model's gap
`G₂` reaches. The three ways to meet it: `G₂ := Eq`, the failure is atomic up to `R`
(`fsim_atomic`, the hypothesis of `rollback_related`); `G₂ := Reach H₂`, the model matches the
failure by hidden steps; the error is not in `keep`, the harness ends the log there with a
partial line, and nothing is asked (`fsim_none`). `HSim` is the simulation on good outcomes. -/
def FSim (keep : ε → Bool) (R : σ₁ → σ₂ → Prop) (G₂ : σ₂ → σ₂ → Prop) (h₁ : Handler E σ₁ ε) :
    Prop :=
  ∀ β (c : E β) s₁ s₂ e s₁', R s₁ s₂ → keep e = true → (h₁ β c).Run s₁ (.err e s₁') →
    ∃ s₂', G₂ s₂ s₂' ∧ R s₁' s₂'

/-- A harness that ends the log at every failure owes nothing for failures. -/
theorem fsim_none (R : σ₁ → σ₂ → Prop) (G₂ : σ₂ → σ₂ → Prop) (h₁ : Handler E σ₁ ε) :
    FSim (fun _ => false) R G₂ h₁ :=
  fun _ _ _ _ _ _ _ hk => nomatch hk

/-- Atomic failures: a failed operation keeps the driver related to the model's state. -/
theorem fsim_atomic {R : σ₁ → σ₂ → Prop} {h₁ : Handler E σ₁ ε}
    (hf : ∀ β (c : E β) s₁ s₂ e s₁', R s₁ s₂ → (h₁ β c).Run s₁ (.err e s₁') → R s₁' s₂)
    (keep : ε → Bool) : FSim keep R Eq h₁ :=
  fun β c s₁ s₂ e s₁' hR _ ho => ⟨s₂, rfl, hf β c s₁ s₂ e s₁' hR ho⟩

theorem FSim.mono {keep : ε → Bool} {R : σ₁ → σ₂ → Prop} {G₂ G₂' : σ₂ → σ₂ → Prop}
    {h₁ : Handler E σ₁ ε} (hG : ∀ s t, G₂ s t → G₂' s t) (hf : FSim keep R G₂ h₁) :
    FSim keep R G₂' h₁ := fun β c s₁ s₂ e s₁' hR hk ho =>
  let ⟨s₂', hg, hR'⟩ := hf β c s₁ s₂ e s₁' hR hk ho
  ⟨s₂', hG _ _ hg, hR'⟩

/-- With hidden steps of the driver before its operations, the obligation is the same, for a
transitive gap of the model that matches the driver's. -/
theorem fsim_hid {keep : ε → Bool} {R : σ₁ → σ₂ → Prop} {G₁ : σ₁ → σ₁ → Prop}
    {G₂ : σ₂ → σ₂ → Prop} {h₁ : Handler E σ₁ ε} (hP : Pre G₂) (hG : GapSim R G₁ G₂)
    (hf : FSim keep R G₂ h₁) : FSim keep R G₂ (Handler.hid G₁ h₁) := by
  intro β c s₁ s₂ e s₁' hR hk ho
  obtain ⟨u, hg, ho⟩ := run_hid.1 ho
  obtain ⟨u₂, hg₂, hR'⟩ := hG _ _ _ hR hg
  obtain ⟨s₂', hg', hR''⟩ := hf β c _ _ _ _ hR' hk ho
  exact ⟨s₂', hP.trans hg₂ hg', hR''⟩

/-- **A failed attempt with no operation returned, in a world.** With the workload's state put
back the world is as it was, or the attempt is one failed operation of the action, with an
error the harness goes on after, run from the handler's state before the attempt: the first
operation the action reached. `P` holds of the operations of the actions. -/
theorem skip_world_site {ρ τ : Type} {keep : ε → Bool} {h₁ : Handler E τ ε}
    {P : (β : Type) → E β → Prop} {acts : Lab → Prog E ρ ε α} (hP : ∀ l, OpsSat P (acts l))
    {w w' : ρ × τ}
    (hsk : Skip (Recover.world keep) (Handler.at (Lens.snd ρ τ) h₁)
      (fun l => inWorld τ (acts l)) w w') :
    w' = w ∨ ∃ e β, ∃ c : E β, keep e = true ∧ P β c ∧ w'.1 = w.1 ∧
      (h₁ β c).Run w.2 (.err e w'.2) := by
  obtain ⟨lab, tr, e, t, hr, hk, rfl⟩ := hsk
  obtain ⟨htr, hk⟩ := Bool.and_eq_true_iff.1 hk
  cases List.isEmpty_iff.1 htr
  rcases runL_nil_site (I := fun u : ρ × τ => u.2 = w.2) hr rfl (opsSat_lift _ _ (hP lab))
    (partsKeep_inWorld (fun t => t = w.2) (acts lab)) rfl with
    hI | ⟨_, _, s₀, β, c, he, hpc, hI₀, hc⟩
  · exact Or.inl (Prod.ext rfl hI)
  · cases he
    obtain ⟨o', ho', heq⟩ := (Act.run_zoom (Lens.snd ρ τ) (h₁ β c) s₀ _).1 hc
    cases o' with
    | ok _ _ => cases heq
    | err e' t' =>
      cases heq
      exact Or.inr ⟨_, β, c, hk, hpc, rfl, hI₀ ▸ ho'⟩

/-- **From operations to attempts, in a world.** If the driver's failed operations are matched
by the gap `G₂` (`FSim`), then a failed attempt of a harness that puts the workload's state
back is matched by `G₂` on the model's handler state. `G₂` is reflexive; it need not be
transitive, since at most one operation failed (`skip_world_site`), so `ReachK H m` is such a
gap. Nothing is asked of the step-layer parts before the first operation: they write the
workload's state only. -/
theorem skip_world {ρ τ₁ τ₂ : Type} {keep : ε → Bool} {R : τ₁ → τ₂ → Prop}
    {G₂ : τ₂ → τ₂ → Prop} {h₁ : Handler E τ₁ ε} (hrefl : ∀ t, G₂ t t)
    (hf : FSim keep R G₂ h₁) (acts : Lab → Prog E ρ ε α) :
    GapSim (World R)
      (Skip (Recover.world keep) (Handler.at (Lens.snd ρ τ₁) h₁) fun l => inWorld τ₁ (acts l))
      (World (ρ := ρ) G₂) := by
  intro w w' v hR hsk
  rcases skip_world_site (P := fun _ _ => True) (fun l => opsSat_true (acts l)) hsk with
    rfl | ⟨e, β, c, hk, -, h₁', hc⟩
  · exact ⟨v, ⟨rfl, hrefl _⟩, hR⟩
  · obtain ⟨t₂, hg, hR'⟩ := hf β c _ _ _ _ hR.2 hk hc
    exact ⟨(v.1, t₂), ⟨rfl, hg⟩, h₁'.trans hR.1, hR'⟩

/-- `skip_world` for atomic failures: the model's world stays where it is. -/
theorem skip_world_eq {ρ τ₁ τ₂ : Type} {keep : ε → Bool} {R : τ₁ → τ₂ → Prop}
    {h₁ : Handler E τ₁ ε} (hf : FSim keep R Eq h₁) (acts : Lab → Prog E ρ ε α) :
    GapSim (World R)
      (Skip (Recover.world keep) (Handler.at (Lens.snd ρ τ₁) h₁) fun l => inWorld τ₁ (acts l))
      (@Eq (ρ × τ₂)) := fun w w' v hR hsk =>
  let ⟨v', hg, hW⟩ := skip_world (fun _ => rfl) hf acts w w' v hR hsk
  ⟨v, rfl, (Prod.ext hg.1 hg.2 : v = v') ▸ hW⟩

/-! ### Failed attempts after operations returned -/

/-- **The simulation of good outcomes by the gap.** A good outcome of an operation of the
driver, from related states, leaves the driver related to a state the model's gap `G₂`
reaches. It is asked of a driver whose harness goes on, writing nothing, after a run that
failed after operations returned (`Recover.worldOps`): those operations are in no line, so the
model has to match them by hidden steps. With `G₂ := Eq` it says that no operation changes the
state up to `R`. -/
def OSim (R : σ₁ → σ₂ → Prop) (G₂ : σ₂ → σ₂ → Prop) (h₁ : Handler E σ₁ ε) : Prop :=
  ∀ β (c : E β) s₁ s₂ b s₁', R s₁ s₂ → (h₁ β c).Run s₁ (.ok b s₁') → ∃ s₂', G₂ s₂ s₂' ∧ R s₁' s₂'

/-- A run whose step-layer parts keep `I`, whose operations that return keep `I`, and whose
failed operation keeps `I` for the errors in `K`, keeps `I` if it ends well or fails with an
error in `K`. `runL_nil_keeps_on` is the case of no operation returned, where nothing is asked
of the operations that return. -/
theorem runL_keeps_on {h : Handler E σ ε} {I : σ → Prop} {K : ε → Prop}
    (hok : ∀ β (c : E β) s b s', I s → (h β c).Run s (.ok b s') → I s')
    (hop : ∀ β (c : E β) s e s', I s → K e → (h β c).Run s (.err e s') → I s')
    {x : Prog E σ ε α} {s : σ} {tr : List (Event E)} {o : Out σ ε α} (hr : RunL h x s tr o) :
    PartsKeep I x → I s → (∀ e s', o = .err e s' → K e) → I o.state := by
  induction hr with
  | act hx => intro hk hI _; exact hk _ _ hI hx
  | @op _ c s o hc =>
    intro _ hI hK
    cases o with
    | ok b s' => exact hok _ c _ _ _ hI hc
    | err e s' => exact hop _ c _ _ _ hI (hK e s' rfl) hc
  | bindOk _ _ ih₁ ih₂ =>
    intro hk hI hK
    exact ih₂ (hk.2 _) (ih₁ hk.1 hI (fun _ _ he => nomatch he)) hK
  | bindErr _ ih =>
    intro hk hI hK
    exact ih hk.1 hI fun e s' he => hK e s' (by cases he; rfl)
  | loop _ ih =>
    intro hk hI hK
    refine ih ⟨hk _, fun r => ?_⟩ hI hK
    cases r with
    | inl a => exact hk
    | inr b =>
      intro s o hI' ho
      rw [Act.run_pure] at ho
      subst ho
      exact hI'

/-- **From operations to attempts, in a world, for a harness that goes on after operations
returned.** The driver's good outcomes and its failed ones are matched by the gap `G₂` (`OSim`,
`FSim`). Then a failed attempt, wherever the run failed, is matched by `G₂` on the model's
handler state once the workload's state is put back. -/
theorem skip_world_ops {ρ τ₁ τ₂ : Type} {keep : ε → Bool} {R : τ₁ → τ₂ → Prop}
    {G₂ : τ₂ → τ₂ → Prop} {h₁ : Handler E τ₁ ε} (hP : Pre G₂) (ho : OSim R G₂ h₁)
    (hf : FSim keep R G₂ h₁) (acts : Lab → Prog E ρ ε α) :
    GapSim (World R)
      (Skip (Recover.worldOps keep) (Handler.at (Lens.snd ρ τ₁) h₁) fun l => inWorld τ₁ (acts l))
      (World (ρ := ρ) G₂) := by
  rintro w _ v hR ⟨lab, tr, e, t, hr, hk, rfl⟩
  have hI := runL_keeps_on (I := fun w' : ρ × τ₁ => ∃ t₂, G₂ v.2 t₂ ∧ R w'.2 t₂)
    (K := fun e => keep e = true) ?_ ?_ hr
    (partsKeep_inWorld (fun t => ∃ t₂, G₂ v.2 t₂ ∧ R t t₂) (acts lab)) ⟨v.2, hP.refl _, hR.2⟩
    (fun _ _ he => by cases he; exact hk)
  · obtain ⟨t₂, hg, hR'⟩ := hI
    exact ⟨(v.1, t₂), ⟨rfl, hg⟩, hR.1, hR'⟩
  · rintro β c s b s' ⟨t₂, hg, hI⟩ hrun
    obtain ⟨o', ho', he⟩ := (Act.run_zoom (Lens.snd ρ τ₁) (h₁ β c) s _).1 hrun
    cases o' with
    | err _ _ => cases he
    | ok b' t' =>
      cases he
      obtain ⟨t₂', hg', hR'⟩ := ho β c _ _ _ _ hI ho'
      exact ⟨t₂', hP.trans hg hg', hR'⟩
  · rintro β c s e s' ⟨t₂, hg, hI⟩ hKe hrun
    obtain ⟨o', ho', he⟩ := (Act.run_zoom (Lens.snd ρ τ₁) (h₁ β c) s _).1 hrun
    cases o' with
    | ok _ _ => cases he
    | err e' t' =>
      cases he
      obtain ⟨t₂', hg', hR'⟩ := hf β c _ _ _ _ hI hKe ho'
      exact ⟨t₂', hP.trans hg hg', hR'⟩

end Failed

end Prog

end Composed
