import Composed.EffectSubst

/-!
# Handler substitution with a two-sided invariant

`EffectSubst.fair_subst` transfers fairness from `M[h₁]` to `M[h₂]` when enabledness is
reflected (`Reflects`) at every pair of worlds related by `Prog.World R`, on an invariant `Inv`
of `M[h₁]`. `R` relates handler states only, and `Inv` sees the world of `M[h₁]` only, so
neither can state a fact that ties the state of the model's handler (`τ₂`) to the workload
(`ρ`): "every message in the model's network was sent by the workload", "the model's log is a
prefix of the acknowledged list". This file adds that fact as a relation
`J : ρ × τ₁ → ρ × τ₂ → Prop` kept along the matched behaviour.

* `Reflects₂`: `Reflects` with `J` in place of `Inv`. `reflects_iff_reflects₂`: `Reflects` is
  the case of a `J` that ignores the second world.
* `StepSim₂`: a step of `M[h₁]` between worlds of `Inv` is matched from every world related by
  `World R` and `J`, by a step that restores both. It replaces `HSim`: the handlers need to
  agree only on the operations the workload performs, in related worlds.
  `stepSim₂_of_hsim` gives it from `HSim R h₁ h₂` when `J` is closed under matched steps, and
  `stepSim₂_top` from `HSim` alone when `J` is `⊤`.
* `fair_subst₂`: the conclusion of `fair_subst` and `J (b₁ k) (b₂ k)` at every index.
  `behaviour_subst₂` is the case with no fair label, and `obs_subst₂` the transfer of
  properties of the observations. `fair_subst_of₂` proves the statement of `fair_subst` from
  `fair_subst₂` with `J := ⊤`, so the one-sided theorem is a literal special case.
* **Separation** (`sync_reflects_fails`, `sync_fair_subst_inapplicable`, `sync_fair_subst₂`).
  For the model `syncM` with handlers `syncDrv` and `syncMod`, `Reflects` fails for the fair
  label under every `R` that satisfies the hypotheses of `fair_subst` and every `Inv` that holds
  along a behaviour of the driver, so `fair_subst` applies with no choice of `R` and `Inv`;
  `fair_subst₂` applies with `J := "the model's bit equals the workload's flag"`. The gain is
  in expressive power, not in convenience: with `ρ`, the handlers and the model fixed, no `R`
  encodes `J`, because `R` holds or fails of a pair of handler states under every workload
  state.

Scope. The separation is about the proof rule, at fixed handlers. It does not say the
conclusion of `fair_subst` is out of reach by other means (a different model handler whose
state records what the workload told it, or a direct argument). `StepSim₂` is a simulation of
bound steps, so it is proved per model; only `stepSim₂_of_hsim` keeps the handler-level,
model-independent `HSim`.
-/

namespace Composed

open TypedTLA

namespace EModel

variable {E : Type → Type} {ρ ε Lab τ₁ τ₂ : Type}

/-- `M[h₂]` can take `l` (changing `v₂`) only where `M[h₁]` can (changing `v₁`), at worlds
related by `World R` and by `J`. `J` sees both worlds, so it can relate the model handler's
state to the workload. -/
def Reflects₂ {V : Type} (M : EModel E ρ ε Lab) (R : τ₁ → τ₂ → Prop) (h₁ : Handler E τ₁ ε)
    (h₂ : Handler E τ₂ ε) (v₁ : ρ × τ₁ → V) (v₂ : ρ × τ₂ → V) (J : ρ × τ₁ → ρ × τ₂ → Prop)
    (l : Lab) : Prop :=
  ∀ w₁ w₂, J w₁ w₂ → Prog.World R w₁ w₂ → Enabled (Lentil.angle v₂ (M.step h₂ l)) w₂ →
    Enabled (Lentil.angle v₁ (M.step h₁ l)) w₁

/-- `Reflects` is `Reflects₂` for a `J` that ignores the world of `M[h₂]`. -/
theorem reflects_iff_reflects₂ {V : Type} (M : EModel E ρ ε Lab) (R : τ₁ → τ₂ → Prop)
    (h₁ : Handler E τ₁ ε) (h₂ : Handler E τ₂ ε) (v₁ : ρ × τ₁ → V) (v₂ : ρ × τ₂ → V)
    (Inv : ρ × τ₁ → Prop) (l : Lab) :
    M.Reflects R h₁ h₂ v₁ v₂ Inv l ↔ M.Reflects₂ R h₁ h₂ v₁ v₂ (fun w₁ _ => Inv w₁) l :=
  Iff.rfl

/-- A weaker `J` reflects less: `Reflects₂` is antitone in `J`. -/
theorem Reflects₂.mono {V : Type} {M : EModel E ρ ε Lab} {R : τ₁ → τ₂ → Prop}
    {h₁ : Handler E τ₁ ε} {h₂ : Handler E τ₂ ε} {v₁ : ρ × τ₁ → V} {v₂ : ρ × τ₂ → V}
    {J J' : ρ × τ₁ → ρ × τ₂ → Prop} {l : Lab} (h : M.Reflects₂ R h₁ h₂ v₁ v₂ J l)
    (hJ : ∀ w₁ w₂, J' w₁ w₂ → J w₁ w₂) : M.Reflects₂ R h₁ h₂ v₁ v₂ J' l :=
  fun w₁ w₂ hj => h w₁ w₂ (hJ _ _ hj)

/-- **A step simulation that keeps `J`.** A step of `M[h₁]` by a label of the model, between
worlds of `Inv`, is matched from every world related by `World R` and `J`, by a step of the
same label under `h₂` to a world related again. `Inv` is one-sided: it is assumed of the
behaviour of `M[h₁]`, not proved here. -/
def StepSim₂ (M : EModel E ρ ε Lab) (R : τ₁ → τ₂ → Prop) (h₁ : Handler E τ₁ ε)
    (h₂ : Handler E τ₂ ε) (Inv : ρ × τ₁ → Prop) (J : ρ × τ₁ → ρ × τ₂ → Prop) : Prop :=
  ∀ l ∈ M.labels, ∀ w₁ w₁' w₂, Inv w₁ → Inv w₁' → J w₁ w₂ → Prog.World R w₁ w₂ →
    M.step h₁ l w₁ w₁' → ∃ w₂', M.step h₂ l w₂ w₂' ∧ Prog.World R w₁' w₂' ∧ J w₁' w₂'

/-- **`StepSim₂` from `HSim` and closure under matched steps.** If `h₁` simulates `h₂` through
`R`, it is enough that `J` is kept by every pair of steps of one label that start and end in
related worlds. The closure is stronger than `StepSim₂` asks: it speaks of every matching step
of `M[h₂]`, where `StepSim₂` needs one. -/
theorem stepSim₂_of_hsim {R : τ₁ → τ₂ → Prop} {h₁ : Handler E τ₁ ε} {h₂ : Handler E τ₂ ε}
    {Inv : ρ × τ₁ → Prop} {J : ρ × τ₁ → ρ × τ₂ → Prop} (M : EModel E ρ ε Lab)
    (hh : Prog.HSim R h₁ h₂)
    (hJ : ∀ l ∈ M.labels, ∀ w₁ w₁' w₂ w₂', Inv w₁ → Inv w₁' → J w₁ w₂ → Prog.World R w₁ w₂ →
      M.step h₁ l w₁ w₁' → M.step h₂ l w₂ w₂' → Prog.World R w₁' w₂' → J w₁' w₂') :
    M.StepSim₂ R h₁ h₂ Inv J := by
  intro l hl w₁ w₁' w₂ hi hi' hj hR hs
  obtain ⟨w₂', hs₂, hR'⟩ := step_sim M hh l hR hs
  exact ⟨w₂', hs₂, hR', hJ l hl _ _ _ _ hi hi' hj hR hs hs₂ hR'⟩

/-- With `J := ⊤`, `StepSim₂` is `step_sim`: `HSim` alone gives it, for every `Inv`. -/
theorem stepSim₂_top {R : τ₁ → τ₂ → Prop} {h₁ : Handler E τ₁ ε} {h₂ : Handler E τ₂ ε}
    (M : EModel E ρ ε Lab) (hh : Prog.HSim R h₁ h₂) (Inv : ρ × τ₁ → Prop) :
    M.StepSim₂ R h₁ h₂ Inv (fun _ _ => True) :=
  stepSim₂_of_hsim M hh fun _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial

/-- **Handler substitution with fairness and a two-sided invariant.** As `fair_subst`, with a
relation `J` between the worlds of `M[h₁]` and `M[h₂]` that holds initially (`hI`), is kept by
the matched steps (`hs`), and may be assumed where enabledness is reflected (`hr`). The matched
behaviour satisfies `J` at every index. `Inv` is an invariant of `b₁`, as in `fair_subst`. -/
theorem fair_subst₂ {V : Type} {R : τ₁ → τ₂ → Prop} {h₁ : Handler E τ₁ ε}
    {h₂ : Handler E τ₂ ε} {I₁ : τ₁ → Prop} {I₂ : τ₂ → Prop} {v₁ : ρ × τ₁ → V}
    {v₂ : ρ × τ₂ → V} {wf sf : Lab → Prop} {Inv : ρ × τ₁ → Prop}
    {J : ρ × τ₁ → ρ × τ₂ → Prop} (M : EModel E ρ ε Lab)
    (hs : M.StepSim₂ R h₁ h₂ Inv J) (hl : ∀ l, wf l ∨ sf l → l ∈ M.labels)
    (hI : ∀ w₁, M.init w₁.1 → I₁ w₁.2 → Inv w₁ → ∃ t₂, I₂ t₂ ∧ R w₁.2 t₂ ∧ J w₁ (w₁.1, t₂))
    (hv : ∀ w₁ w₂, Prog.World R w₁ w₂ → v₁ w₁ = v₂ w₂)
    (hr : ∀ l, wf l ∨ sf l → M.Reflects₂ R h₁ h₂ v₁ v₂ (fun w₁ w₂ => Inv w₁ ∧ J w₁ w₂) l)
    {b₁ : Behavior (ρ × τ₁)} (hb : M.Fair h₁ I₁ v₁ wf sf b₁) (hinv : ∀ k, Inv (b₁ k)) :
    ∃ b₂ : Behavior (ρ × τ₂), M.Fair h₂ I₂ v₂ wf sf b₂ ∧
      ∀ k, Prog.World R (b₁ k) (b₂ k) ∧ J (b₁ k) (b₂ k) := by
  obtain ⟨pick, hp, hfair⟩ := fair_sched M.labels
    (fun l k => NonStutterStep (Lentil.angle v₁ (M.step h₁ l)) (b₁ k) (b₁ (k + 1)))
  obtain ⟨b₂, hP, hQ⟩ := Leslie.dep_choice
    (P := fun k w₂ => Prog.World R (b₁ k) w₂ ∧ J (b₁ k) w₂ ∧ (k = 0 → I₂ w₂.2))
    (Q := fun k w₂ w₂' => ((M.toSpec h₂ I₂).next w₂ w₂' ∨ w₂' = w₂) ∧
      ∀ l, pick k = some l → M.step h₂ l w₂ w₂')
    (by
      obtain ⟨t₂, hi, hr, hj⟩ := hI _ hb.1.1.1 hb.1.1.2 (hinv 0)
      exact ⟨((b₁ 0).1, t₂), ⟨rfl, hr⟩, hj, fun _ => hi⟩)
    (fun k w₂ ⟨hR, hj, _⟩ => by
      cases hpk : pick k with
      | some l =>
        obtain ⟨hlm, ⟨hst, -⟩, -⟩ := hp k l hpk
        obtain ⟨w₂', hs₂, hR', hj'⟩ := hs l hlm _ _ _ (hinv k) (hinv (k + 1)) hj hR hst
        refine ⟨w₂', ⟨Or.inl ((toSpec_next M h₂ I₂ _ _).2 ⟨l, hlm, hs₂⟩), ?_⟩, hR', hj',
          fun h => absurd h (Nat.succ_ne_zero k)⟩
        intro l' hl'; cases hl'; exact hs₂
      | none =>
        rcases hb.1.2 k with hn | heq
        · obtain ⟨l, hlm, hst⟩ := (toSpec_next M h₁ I₁ _ _).1 hn
          obtain ⟨w₂', hs₂, hR', hj'⟩ := hs l hlm _ _ _ (hinv k) (hinv (k + 1)) hj hR hst
          exact ⟨w₂', ⟨Or.inl ((toSpec_next M h₂ I₂ _ _).2 ⟨l, hlm, hs₂⟩), fun _ h => nomatch h⟩,
            hR', hj', fun h => absurd h (Nat.succ_ne_zero k)⟩
        · exact ⟨w₂, ⟨Or.inr rfl, fun _ h => nomatch h⟩, heq ▸ hR, heq ▸ hj,
            fun h => absurd h (Nat.succ_ne_zero k)⟩)
  have hR : ∀ k, Prog.World R (b₁ k) (b₂ k) := fun k => (hP k).1
  -- A label `b₁` takes visibly infinitely often is scheduled, so taken by `b₂`, as often.
  have hstep : ∀ l, l ∈ M.labels →
      (∀ k, ∃ m, m ≥ k ∧ NonStutterStep (Lentil.angle v₁ (M.step h₁ l)) (b₁ m) (b₁ (m + 1))) →
      ∀ k, ∃ m, m ≥ k ∧ NonStutterStep (Lentil.angle v₂ (M.step h₂ l)) (b₂ m) (b₂ (m + 1)) := by
    intro l hlm hinf k
    obtain ⟨m, hm, hpm⟩ := hfair l hlm hinf k
    obtain ⟨-, ⟨-, hne⟩, -⟩ := hp m l hpm
    have hne' : v₂ (b₂ (m + 1)) ≠ v₂ (b₂ m) := by
      rw [← hv _ _ (hR (m + 1)), ← hv _ _ (hR m)]; exact hne
    exact ⟨m, hm, ⟨(hQ m).2 l hpm, hne'⟩, fun h => hne' (h ▸ rfl)⟩
  -- Disabled for `b₁` is disabled for `b₂`.
  have hdis : ∀ l, M.Reflects₂ R h₁ h₂ v₁ v₂ (fun w₁ w₂ => Inv w₁ ∧ J w₁ w₂) l → ∀ k,
      ¬ Enabled (Lentil.angle v₁ (M.step h₁ l)) (b₁ k) →
      ¬ Enabled (Lentil.angle v₂ (M.step h₂ l)) (b₂ k) :=
    fun l hr k hn he => hn (hr _ _ ⟨hinv k, (hP k).2.1⟩ (hR k) he)
  refine ⟨b₂, ⟨⟨⟨?_, (hP 0).2.2 rfl⟩, fun k => (hQ k).1⟩, fun l hwl => ?_, fun l hsl => ?_⟩,
    fun k => ⟨hR k, (hP k).2.1⟩⟩
  · rw [← (hP 0).1.1]; exact hb.1.1.1
  · rcases hb.2.1 l hwl with h | h
    · exact Or.inl fun k => (h k).imp fun m ⟨hm, hn⟩ => ⟨hm, hdis l (hr l (Or.inl hwl)) m hn⟩
    · exact Or.inr (hstep l (hl l (Or.inl hwl)) h)
  · rcases hb.2.2 l hsl with ⟨k, h⟩ | h
    · exact Or.inl ⟨k, fun m hm => hdis l (hr l (Or.inr hsl)) m (h m hm)⟩
    · exact Or.inr (hstep l (hl l (Or.inr hsl)) h)

/-- **Handler substitution with a two-sided invariant**, without fairness: `fair_subst₂` with
no fair label, so there is nothing to reflect. -/
theorem behaviour_subst₂ {R : τ₁ → τ₂ → Prop} {h₁ : Handler E τ₁ ε} {h₂ : Handler E τ₂ ε}
    {I₁ : τ₁ → Prop} {I₂ : τ₂ → Prop} {Inv : ρ × τ₁ → Prop} {J : ρ × τ₁ → ρ × τ₂ → Prop}
    (M : EModel E ρ ε Lab) (hs : M.StepSim₂ R h₁ h₂ Inv J)
    (hI : ∀ w₁, M.init w₁.1 → I₁ w₁.2 → Inv w₁ → ∃ t₂, I₂ t₂ ∧ R w₁.2 t₂ ∧ J w₁ (w₁.1, t₂))
    {b₁ : Behavior (ρ × τ₁)} (hb : (M.toSpec h₁ I₁).IsBehavior b₁) (hinv : ∀ k, Inv (b₁ k)) :
    ∃ b₂ : Behavior (ρ × τ₂), (M.toSpec h₂ I₂).IsBehavior b₂ ∧
      ∀ k, Prog.World R (b₁ k) (b₂ k) ∧ J (b₁ k) (b₂ k) := by
  obtain ⟨b₂, hf, hk⟩ := fair_subst₂ (V := Unit) (v₁ := fun _ => ()) (v₂ := fun _ => ())
    (wf := fun _ => False) (sf := fun _ => False) M hs (fun _ h => (h.elim id id).elim) hI
    (fun _ _ _ => rfl) (fun _ h => (h.elim id id).elim)
    ⟨hb, fun _ h => h.elim, fun _ h => h.elim⟩ hinv
  exact ⟨b₂, hf.1, hk⟩

/-- **Observation properties transfer**, with a two-sided invariant: `obs_subst` from
`fair_subst₂`. -/
theorem obs_subst₂ {V : Type} {R : τ₁ → τ₂ → Prop} {h₁ : Handler E τ₁ ε}
    {h₂ : Handler E τ₂ ε} {I₁ : τ₁ → Prop} {I₂ : τ₂ → Prop} {v₁ : ρ × τ₁ → V}
    {v₂ : ρ × τ₂ → V} {wf sf : Lab → Prop} {Inv : ρ × τ₁ → Prop}
    {J : ρ × τ₁ → ρ × τ₂ → Prop} (M : EModel E ρ ε Lab)
    (hs : M.StepSim₂ R h₁ h₂ Inv J) (hl : ∀ l, wf l ∨ sf l → l ∈ M.labels)
    (hI : ∀ w₁, M.init w₁.1 → I₁ w₁.2 → Inv w₁ → ∃ t₂, I₂ t₂ ∧ R w₁.2 t₂ ∧ J w₁ (w₁.1, t₂))
    (hv : ∀ w₁ w₂, Prog.World R w₁ w₂ → v₁ w₁ = v₂ w₂)
    (hr : ∀ l, wf l ∨ sf l → M.Reflects₂ R h₁ h₂ v₁ v₂ (fun w₁ w₂ => Inv w₁ ∧ J w₁ w₂) l)
    (Φ : Behavior V → Prop) (hΦ : ∀ b₂, M.Fair h₂ I₂ v₂ wf sf b₂ → Φ (fun k => v₂ (b₂ k)))
    {b₁ : Behavior (ρ × τ₁)} (hb : M.Fair h₁ I₁ v₁ wf sf b₁) (hinv : ∀ k, Inv (b₁ k)) :
    Φ (fun k => v₁ (b₁ k)) := by
  obtain ⟨b₂, hf, hR⟩ := fair_subst₂ M hs hl hI hv hr hb hinv
  have : (fun k => v₁ (b₁ k)) = fun k => v₂ (b₂ k) := funext fun k => hv _ _ (hR k).1
  rw [this]
  exact hΦ b₂ hf

/-- **`fair_subst` is the case `J := ⊤`.** The statement of `fair_subst`, proved from
`fair_subst₂`. -/
theorem fair_subst_of₂ {V : Type} {R : τ₁ → τ₂ → Prop} {h₁ : Handler E τ₁ ε}
    {h₂ : Handler E τ₂ ε} {I₁ : τ₁ → Prop} {I₂ : τ₂ → Prop} {v₁ : ρ × τ₁ → V}
    {v₂ : ρ × τ₂ → V} {wf sf : Lab → Prop} {Inv : ρ × τ₁ → Prop} (M : EModel E ρ ε Lab)
    (hh : Prog.HSim R h₁ h₂) (hl : ∀ l, wf l ∨ sf l → l ∈ M.labels)
    (hI : ∀ t₁, I₁ t₁ → ∃ t₂, I₂ t₂ ∧ R t₁ t₂)
    (hv : ∀ w₁ w₂, Prog.World R w₁ w₂ → v₁ w₁ = v₂ w₂)
    (hr : ∀ l, wf l ∨ sf l → M.Reflects R h₁ h₂ v₁ v₂ Inv l)
    {b₁ : Behavior (ρ × τ₁)} (hb : M.Fair h₁ I₁ v₁ wf sf b₁) (hinv : ∀ k, Inv (b₁ k)) :
    ∃ b₂ : Behavior (ρ × τ₂), M.Fair h₂ I₂ v₂ wf sf b₂ ∧ ∀ k, Prog.World R (b₁ k) (b₂ k) := by
  obtain ⟨b₂, hf, hk⟩ := fair_subst₂ (J := fun _ _ => True) M (stepSim₂_top M hh Inv) hl
    (fun w₁ _ h₁ _ => (hI _ h₁).imp fun _ h => ⟨h.1, h.2, trivial⟩) hv
    (fun l hl' w₁ w₂ hj => hr l hl' w₁ w₂ hj.1) hb hinv
  exact ⟨b₂, hf, fun k => (hk k).1⟩

/-! ## Separation: a two-sided invariant that no `R` and one-sided `Inv` replace -/

/-- Two operations: `tick`, and `chk`, which a handler may refuse. -/
inductive Sync : Type → Type where
  | tick : Sync Unit
  | chk : Sync Unit

/-- The workload holds a flag, initially `false`. Label `false`: `tick`, then toggle the flag.
Label `true`: `chk`, then raise the flag, which is visible only where the flag is down. -/
def syncM : EModel Sync Bool Empty Bool where
  init r := r = false
  labels := [false, true]
  acts l := .bind (.op (if l then .chk else .tick)) fun _ => .act (Act.modify fun r => l || !r)

/-- The driver keeps no state and never answers `chk`. -/
def syncDrv : Handler Sync Unit Empty := fun _ c =>
  match c with | .tick => Act.pure () | .chk => Act.pick (.list [])

/-- The model's handler keeps a bit: `tick` toggles it, `chk` answers where it is up. -/
def syncMod : Handler Sync Bool Empty := fun _ c =>
  match c with
  | .tick => Act.modify not
  | .chk => Act.bind Act.get fun m => Act.assume (m = true)

theorem sync_step {τ : Type} (h : Handler Sync τ Empty) (l : Bool) (w w' : Bool × τ) :
    syncM.step h l w w' ↔
      ∃ t', (h Unit (if l then .chk else .tick)).Run w.2 (.ok () t') ∧ w' = (l || !w.1, t') := by
  simp only [step, bound, syncM, Prog.inWorld, Prog.lift, Prog.handle, Handler.at,
    Act.toTransition, Act.run_bind, Act.run_zoom, Act.modify, Act.run_det]
  constructor
  · rintro ⟨_, ⟨_, _, ⟨o, ho, he⟩, ⟨o', rfl, he'⟩⟩ | ⟨e, _⟩⟩
    · cases o with
      | err e _ => exact e.elim
      | ok u t' =>
        simp only [Out.mapState, Out.ok.injEq, Lens.snd, Lens.fst] at he he'
        obtain ⟨-, rfl⟩ := he
        exact ⟨t', ho, he'.2⟩
    · exact e.elim
  · rintro ⟨t', ho, rfl⟩
    exact ⟨(), Or.inl ⟨(), (w.1, t'), ⟨.ok () t', ho, rfl⟩, ⟨_, rfl, rfl⟩⟩⟩

theorem sync_step_drv_tick (w w' : Bool × Unit) :
    syncM.step syncDrv false w w' ↔ w' = (!w.1, ()) := by
  rw [sync_step]
  simp [syncDrv, Act.run_pure]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨(), h⟩⟩

theorem sync_step_drv_chk (w w' : Bool × Unit) : ¬ syncM.step syncDrv true w w' := by
  rw [sync_step]
  rintro ⟨_, ho, -⟩
  simp only [syncDrv, ite_true, Act.run_pick] at ho
  obtain ⟨_, hx, _⟩ := ho
  exact absurd hx List.not_mem_nil

theorem sync_step_mod_tick (w w' : Bool × Bool) :
    syncM.step syncMod false w w' ↔ w' = (!w.1, !w.2) := by
  rw [sync_step]; simp [syncMod, Act.modify, Act.run_det]

theorem sync_step_mod_chk (w w' : Bool × Bool) :
    syncM.step syncMod true w w' ↔ w.2 = true ∧ w' = (true, true) := by
  rw [sync_step]
  simp only [syncMod, ite_true, Act.run_get_bind, Act.run_assume, Out.ok.injEq, true_and,
    Bool.true_or]
  constructor
  · rintro ⟨t', ⟨h, rfl⟩, rfl⟩; exact ⟨h, by rw [h]⟩
  · rintro ⟨h, rfl⟩; exact ⟨true, ⟨h, h.symm⟩, rfl⟩

theorem sync_hsim : Prog.HSim (fun _ _ => True) syncDrv syncMod := by
  intro β c s₁ s₂ b s₁' _ ho
  cases c
  · exact ⟨!s₂, Act.run_det.2 rfl, trivial⟩
  · simp only [syncDrv, Act.run_pick] at ho
    obtain ⟨_, hx, _⟩ := ho
    exact absurd hx List.not_mem_nil

/-- **`Reflects` fails for every one-sided choice.** Let `R` be simulated through (`HSim`) and
relate the initial handler states, as `fair_subst` asks. `tick` then forces `R` to relate the
driver's state to both bits, whatever the flag. So at the initial world of the driver, `R`
admits the model world with the bit up and the flag down, where `chk` answers and label `true`
is enabled; the driver never takes it. No `Inv` that holds at the initial world helps, because
`Inv` does not see the bit. -/
theorem sync_reflects_fails (R : Unit → Bool → Prop) (Inv : Bool × Unit → Prop)
    (hh : Prog.HSim R syncDrv syncMod) (hI : ∀ t₁ : Unit, True → ∃ t₂, t₂ = false ∧ R t₁ t₂)
    (h0 : Inv (false, ())) :
    ¬ syncM.Reflects R syncDrv syncMod Prod.fst Prod.fst Inv true := by
  intro hr
  obtain ⟨_, rfl, hf⟩ := hI () trivial
  obtain ⟨m, hm, ht⟩ := hh Unit .tick () false () () hf (Act.run_pure.2 rfl)
  have : m = true := by
    have := Act.run_det.1 hm
    simp only [Out.ok.injEq, true_and] at this
    rw [this]; rfl
  subst this
  obtain ⟨w', ⟨hs, -⟩, -⟩ := hr (false, ()) (false, true) h0 ⟨rfl, ht⟩
    ⟨(true, true), ⟨(sync_step_mod_chk _ _).2 ⟨rfl, rfl⟩, by simp⟩, by simp⟩
  exact sync_step_drv_chk _ _ hs

/-- **`fair_subst` does not apply to `syncM`**, whatever `R` and `Inv`: its hypotheses on `R`
and an `Inv` that holds along a behaviour of `M[syncDrv]` refute `Reflects` for label `true`,
which `fair_subst` needs as soon as that label is fair. -/
theorem sync_fair_subst_inapplicable (R : Unit → Bool → Prop) (Inv : Bool × Unit → Prop)
    (hh : Prog.HSim R syncDrv syncMod) (hI : ∀ t₁ : Unit, True → ∃ t₂, t₂ = false ∧ R t₁ t₂)
    {b₁ : Behavior (Bool × Unit)} (hb : (syncM.toSpec syncDrv fun _ => True).IsBehavior b₁)
    (hinv : ∀ k, Inv (b₁ k)) :
    ¬ syncM.Reflects R syncDrv syncMod Prod.fst Prod.fst Inv true := by
  have h0 : b₁ 0 = (false, ()) := Prod.ext hb.1.1 rfl
  exact sync_reflects_fails R Inv hh hI (h0 ▸ hinv 0)

/-- The two-sided invariant of `syncM`: the model's bit is the workload's flag. -/
def syncJ (w₁ : Bool × Unit) (w₂ : Bool × Bool) : Prop := w₂.2 = w₁.1

theorem sync_stepSim₂ :
    syncM.StepSim₂ (fun _ _ => True) syncDrv syncMod (fun _ => True) syncJ := by
  refine stepSim₂_of_hsim syncM sync_hsim ?_
  intro l _ w₁ w₁' w₂ w₂' _ _ hj _ hs₁ hs₂ _
  cases l
  · rw [(sync_step_drv_tick _ _).1 hs₁, (sync_step_mod_tick _ _).1 hs₂]
    simp only [syncJ] at hj ⊢
    rw [hj]
  · exact absurd hs₁ (sync_step_drv_chk _ _)

theorem sync_reflects₂ (l : Bool) :
    syncM.Reflects₂ (fun _ _ => True) syncDrv syncMod Prod.fst Prod.fst
      (fun w₁ w₂ => True ∧ syncJ w₁ w₂) l := by
  rintro w₁ w₂ ⟨-, hj⟩ ⟨hw, -⟩ ⟨w₂', ⟨hs, hne⟩, -⟩
  cases l
  · refine ⟨(!w₁.1, ()), ⟨(sync_step_drv_tick _ _).2 rfl, by simp⟩, fun h => ?_⟩
    have := congrArg Prod.fst h; simp at this
  · obtain ⟨hm, rfl⟩ := (sync_step_mod_chk _ _).1 hs
    simp only [syncJ] at hj
    exact absurd (hw ▸ hj ▸ hm).symm hne

/-- **`fair_subst₂` applies to `syncM`.** With `J := syncJ`, every fair behaviour of the driver
has a fair behaviour of the model with the same flag at every index, on which the bit equals
the flag. By `sync_fair_subst_inapplicable`, `fair_subst` gives this with no `R` and `Inv`. -/
theorem sync_fair_subst₂ {b₁ : Behavior (Bool × Unit)}
    (hb : syncM.Fair syncDrv (fun _ => True) Prod.fst (fun _ => True) (fun _ => False) b₁) :
    ∃ b₂, syncM.Fair syncMod (· = false) Prod.fst (fun _ => True) (fun _ => False) b₂ ∧
      ∀ k, (b₂ k).1 = (b₁ k).1 ∧ (b₂ k).2 = (b₁ k).1 := by
  obtain ⟨b₂, hf, hk⟩ := fair_subst₂ (Inv := fun _ => True) (I₂ := (· = false)) syncM sync_stepSim₂
    (fun l _ => by cases l <;> simp [syncM])
    (fun w₁ h _ _ => ⟨false, rfl, trivial, h.symm⟩) (fun _ _ h => h.1)
    (fun l _ => sync_reflects₂ l) hb (fun _ => trivial)
  exact ⟨b₂, hf, fun k => ⟨(hk k).1.1.symm, (hk k).2⟩⟩

end EModel

end Composed
