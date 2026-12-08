import Cert.Compose
/-
Structural composition of two `FairObsSim`s into one. Std only, Lean 4.36.
-/

namespace LeslieSim

universe u v w x y z

theorem cum_mono {m : Nat → Nat} {a b : Nat} (h : a ≤ b) : cum m a ≤ cum m b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => simp only [cum]; omega

/-- Concatenating segments `c j → c (j+1)` for `j < M` gives one segment `c 0 → c M`,
    provided the endpoint observations `obs (c j)` themselves follow the one-change pattern
    from `c 0` to `c M`. Segments beyond `M` only need to exist (any stutter will do). -/
theorem Seg.concat {τ : Type v} {O : Type w} {next : action τ} {obs : τ → O}
    (M : Nat) (hM : 0 < M) (c : Nat → τ) (m : Nat → Nat) (g : Nat → Nat → τ)
    (hseg : ∀ j, Seg next obs (c j) (c (j + 1)) (m j) (g j))
    (hpat : ∀ j, j ≤ M → obs (c j) = obs (c 0) ∨ obs (c j) = obs (c M))
    (hmono : ∀ j, j < M → obs (c j) = obs (c M) → obs (c (j + 1)) = obs (c M)) :
    Seg next obs (c 0) (c M) (cum m M) (glue m g) := by
  have hm : ∀ j, 0 < m j := fun j => (hseg j).1
  have hlink : ∀ j, g j (m j) = g (j + 1) 0 := fun j => by
    rw [(hseg j).2.2.1, (hseg (j + 1)).2.1]
  have hat := glue_at hm hlink
  have hstart : ∀ k, glue m g (cum m k) = c k := fun k => by
    have := hat k 0 (Nat.zero_le _); simp at this; rw [this]; exact (hseg k).2.1
  -- Index decomposition for points strictly inside.
  have hdec : ∀ n, n < cum m M → ∃ k t, k < M ∧ t < m k ∧ n = cum m k + t := by
    intro n hn
    obtain ⟨k, t, ht, rfl⟩ := glue_cover hm n
    refine ⟨k, t, ?_, ht, rfl⟩
    apply Classical.byContradiction; intro hk
    have := cum_mono (m := m) (show M ≤ k by omega); omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := cum_mono (m := m) (show 1 ≤ M from hM); simp [cum] at this; have := hm 0; omega
  · have := hstart 0; simpa [cum] using this
  · exact hstart M
  · intro n hn
    obtain ⟨k, t, _, ht, rfl⟩ := hdec n hn
    rw [hat k t (by omega), show cum m k + t + 1 = cum m k + (t + 1) by omega,
      hat k (t + 1) (by omega)]
    exact (hseg k).2.2.2.1 t ht
  · intro n hn
    rcases Nat.lt_or_ge n (cum m M) with hn' | hn'
    · obtain ⟨k, t, hk, ht, rfl⟩ := hdec n hn'
      rw [hat k t (by omega)]
      rcases (hseg k).2.2.2.2.1 t (by omega) with h | h <;> rw [h]
      · exact hpat k (by omega)
      · exact hpat (k + 1) (by omega)
    · rw [show n = cum m M by omega, hstart]; exact Or.inr rfl
  · intro n hn hT
    obtain ⟨k, t, hk, ht, rfl⟩ := hdec n hn
    rw [hat k t (by omega)] at hT
    rw [show cum m k + t + 1 = cum m k + (t + 1) by omega, hat k (t + 1) (by omega)]
    -- the point shows obs (c (k+1)), which equals the target
    have hk1 : obs (g k t) = obs (c (k + 1)) ∧ obs (c (k + 1)) = obs (c M) := by
      rcases (hseg k).2.2.2.2.1 t (by omega) with h | h
      · have h2 := hmono k hk (h.symm.trans hT)
        exact ⟨hT.trans h2.symm, h2⟩
      · exact ⟨h, h ▸ hT⟩
    rw [← hk1.2]
    exact (hseg k).2.2.2.2.2 t ht hk1.1

/-- **Structural composition.** Two simulations sharing the observation on τ compose into one
    simulation σ → υ, with `R s c := ∃ b, R₁ s b ∧ R₂ b c`. Each `sim₁` segment step is
    replayed through `sim₂` (stutters as stutters) and the pieces concatenated.
    Hypotheses are inclusions, as in `refines_trans`. A pair is strong in the composition
    iff it is strong in both layers: an enabled point of `sim₂.A i` inside a glued segment
    is traced to `sim₂.Q i` by the clause of `sim₂`, and from there (`hQ`) to `sim₁.Q i`
    by the clause of `sim₁`. -/
def FairObsSim.comp {σ : Type u} {τ : Type v} {υ : Type y} {O : Type w} {ι : Type x}
    (sim₁ : FairObsSim σ τ O ι) (sim₂ : FairObsSim τ υ O ι)
    (hinit : ∀ a, sim₁.abstract.init a → sim₂.concrete.init a)
    (hnext : ∀ a a', sim₁.abstract.next a a' → sim₂.concrete.next a a')
    (hobs : ∀ a, sim₂.obs_c a = sim₁.obs_a a)
    (hAC : ∀ i a a', sim₁.A i a a' → sim₂.C i a a')
    (hQ : ∀ i a, sim₂.Q i a → enabled (sim₁.A i) a)
    (hns₂ : ∀ i a, ¬ sim₂.C i a a) : FairObsSim σ υ O ι where
  concrete := sim₁.concrete
  abstract := sim₂.abstract
  R := fun s c => ∃ b, sim₁.R s b ∧ sim₂.R b c
  obs_c := sim₁.obs_c
  obs_a := sim₂.obs_a
  C := sim₁.C
  A := sim₂.A
  Q := sim₁.Q
  SF := fun i => sim₁.SF i ∧ sim₂.SF i
  init_sim := fun s hs => by
    obtain ⟨b, hb, hr₁⟩ := sim₁.init_sim s hs
    obtain ⟨c, hc, hr₂⟩ := sim₂.init_sim b (hinit b hb)
    exact ⟨c, hc, b, hr₁, hr₂⟩
  R_obs := fun s c ⟨b, h₁, h₂⟩ => by rw [sim₁.R_obs s b h₁, ← hobs, sim₂.R_obs b c h₂]
  wf_reflect := fun i s c ⟨b, h₁, h₂⟩ hen =>
    sim₁.wf_reflect i s b h₁ (hQ i b (sim₂.wf_reflect i b c h₂ hen))
  step_seg := fun s s' c ⟨b, hR₁, hR₂⟩ hn => by
    obtain ⟨b', m₁, g₁, hR₁', hseg₁, hf₁, hr₁⟩ := sim₁.step_seg s s' b hR₁ hn
    have hm₁ := hseg₁.1
    -- Replay each sim₁ step through sim₂, starting at c.
    let Sub : Nat → υ → υ → Prop := fun j x y => ∃ p : Nat × (Nat → υ),
      Seg sim₂.abstract.next sim₂.obs_a x y p.1 p.2 ∧
      (j < m₁ → ∀ i, sim₂.C i (g₁ j) (g₁ (j + 1)) →
        ∃ t, t < p.1 ∧ sim₂.A i (p.2 t) (p.2 (t + 1))) ∧
      (j < m₁ → ∀ i t, t < p.1 → enabled (sim₂.A i) (p.2 t) → sim₂.SF i →
        sim₂.Q i (g₁ j) ∨ sim₂.Q i (g₁ (j + 1)) ∨
          ∃ t', t < t' ∧ t' < p.1 ∧ sim₂.A i (p.2 t') (p.2 (t' + 1)))
    obtain ⟨cs, hP, hS⟩ := dep_choice
      (P := fun j x => (j = 0 → x = c) ∧ (j ≤ m₁ → sim₂.R (g₁ j) x)) (Q := Sub)
      ⟨c, fun _ => rfl, fun _ => by rw [hseg₁.2.1]; exact hR₂⟩
      (fun j x hx => by
        by_cases hj : j < m₁
        · have hRx := hx.2 (by omega)
          by_cases hN : sim₂.concrete.next (g₁ j) (g₁ (j + 1))
          · obtain ⟨y, mm, gg, hRy, hsy, hcy, hey⟩ := sim₂.step_seg _ _ x hRx hN
            exact ⟨y, ⟨(mm, gg), hsy, fun _ => hcy, fun _ => hey⟩,
              fun h => absurd h (Nat.succ_ne_zero j), fun _ => hRy⟩
          · have heq : g₁ j = g₁ (j + 1) := by
              rcases hseg₁.2.2.2.1 j hj with h | h
              · exact absurd (hnext _ _ h) hN
              · exact h
            refine ⟨x, ⟨(1, fun t => if t = 0 then x else x), Seg.single (Or.inr rfl),
              fun _ i hc => ?_, fun _ i t _ hen _ => ?_⟩,
              fun h => absurd h (Nat.succ_ne_zero j), fun _ => heq ▸ hRx⟩
            · rw [heq] at hc; exact absurd hc (hns₂ i _)
            · exact Or.inl (sim₂.wf_reflect i _ x hRx (by simpa using hen))
        · exact ⟨x, ⟨(1, fun t => if t = 0 then x else x), Seg.single (Or.inr rfl),
            fun h => absurd h hj, fun h => absurd h hj⟩,
            fun h => absurd h (Nat.succ_ne_zero j), fun h => absurd h (by omega)⟩)
    have hp := fun j => Classical.choose_spec (hS j)
    let m₂ := fun j => (Classical.choose (hS j)).1
    let g₂ := fun j => (Classical.choose (hS j)).2
    have hseg₂ : ∀ j, Seg sim₂.abstract.next sim₂.obs_a (cs j) (cs (j + 1)) (m₂ j) (g₂ j) :=
      fun j => (hp j).1
    have hf₂ : ∀ j, j < m₁ → ∀ i, sim₂.C i (g₁ j) (g₁ (j + 1)) →
        ∃ t, t < m₂ j ∧ sim₂.A i (g₂ j t) (g₂ j (t + 1)) := fun j => (hp j).2.1
    have hr₂ : ∀ j, j < m₁ → ∀ i t, t < m₂ j → enabled (sim₂.A i) (g₂ j t) → sim₂.SF i →
        sim₂.Q i (g₁ j) ∨ sim₂.Q i (g₁ (j + 1)) ∨
          ∃ t', t < t' ∧ t' < m₂ j ∧ sim₂.A i (g₂ j t') (g₂ j (t' + 1)) := fun j => (hp j).2.2
    have hm₂ : ∀ j, 0 < m₂ j := fun j => (hseg₂ j).1
    have hlink : ∀ j, g₂ j (m₂ j) = g₂ (j + 1) 0 := fun j => by
      rw [(hseg₂ j).2.2.1, (hseg₂ (j + 1)).2.1]
    have hat := glue_at hm₂ hlink
    have hc0 : cs 0 = c := (hP 0).1 rfl
    have hRj : ∀ j, j ≤ m₁ → sim₂.R (g₁ j) (cs j) := fun j => (hP j).2
    have hO : ∀ j, j ≤ m₁ → sim₂.obs_a (cs j) = sim₁.obs_a (g₁ j) := fun j hj => by
      rw [← sim₂.R_obs _ _ (hRj j hj), hobs]
    have hsegc := Seg.concat m₁ hm₁ cs m₂ g₂ hseg₂
      (fun j hj => by
        rw [hO j hj, hO 0 (Nat.zero_le _), hO m₁ (Nat.le_refl _)]
        rcases hseg₁.2.2.2.2.1 j hj with h | h
        · left; rw [h, hseg₁.2.1]
        · right; rw [h, hseg₁.2.2.1])
      (fun j hj h => by
        rw [hO j (by omega), hO m₁ (Nat.le_refl _)] at h
        rw [hO (j + 1) (by omega), hO m₁ (Nat.le_refl _)]
        rw [hseg₁.2.2.1] at h ⊢
        exact hseg₁.2.2.2.2.2 j hj h)
    rw [hc0] at hsegc
    -- an A₁ step at j lifts to an A₂ step inside sub-segment j
    have lift : ∀ i j, j < m₁ → sim₁.A i (g₁ j) (g₁ (j + 1)) →
        ∃ t, cum m₂ j ≤ t ∧ t < cum m₂ m₁ ∧
          sim₂.A i (glue m₂ g₂ t) (glue m₂ g₂ (t + 1)) := by
      intro i j hj hA
      obtain ⟨t, ht, hA₂⟩ := hf₂ j hj i (hAC i _ _ hA)
      have hle := cum_mono (m := m₂) (show j + 1 ≤ m₁ by omega)
      simp only [cum] at hle
      refine ⟨cum m₂ j + t, by omega, by omega, ?_⟩
      rw [show cum m₂ j + t + 1 = cum m₂ j + (t + 1) by omega, hat j t (by omega),
        hat j (t + 1) (by omega)]
      exact hA₂
    refine ⟨cs m₁, cum m₂ m₁, glue m₂ g₂, ⟨b', hR₁', ?_⟩, hsegc, fun i hc => ?_,
      fun i n hn hen hSF => ?_⟩
    · rw [← hseg₁.2.2.1]; exact hRj m₁ (Nat.le_refl _)
    · obtain ⟨j, hj, hA⟩ := hf₁ i hc
      obtain ⟨t, _, ht, hA₂⟩ := lift i j hj hA
      exact ⟨t, ht, hA₂⟩
    · obtain ⟨k, t, ht, rfl⟩ := glue_cover hm₂ n
      have hk : k < m₁ := by
        apply Classical.byContradiction; intro hk
        have := cum_mono (m := m₂) (show m₁ ≤ k by omega); omega
      have hk1 := cum_mono (m := m₂) (show k + 1 ≤ m₁ by omega)
      simp only [cum] at hk1
      rw [hat k t (by omega)] at hen
      -- from Q₂ at a sim₁ segment point j ≥ k to the conclusion
      have fromQ₁ : ∀ j, k ≤ j → j < m₁ → sim₂.Q i (g₁ j) →
          sim₁.Q i s ∨ sim₁.Q i s' ∨ ∃ t', cum m₂ k + t < t' ∧ t' < cum m₂ m₁ ∧
            sim₂.A i (glue m₂ g₂ t') (glue m₂ g₂ (t' + 1)) := by
        intro j hkj hj hq
        rcases hr₁ i j hj (hQ i _ hq) hSF.1 with h | h | ⟨j', hjj, hj', hA⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · obtain ⟨t', ht1, ht2, hA₂⟩ := lift i j' hj' hA
          have := cum_mono (m := m₂) (show k + 1 ≤ j' by omega)
          simp only [cum] at this
          exact Or.inr (Or.inr ⟨t', by omega, ht2, hA₂⟩)
      rcases hr₂ k hk i t ht hen hSF.2 with hq | hq | ⟨t', htt, ht', hA⟩
      · exact fromQ₁ k (Nat.le_refl _) hk hq
      · by_cases hk' : k + 1 < m₁
        · exact fromQ₁ (k + 1) (by omega) hk' hq
        · have hb' : g₁ (k + 1) = b' := by rw [show k + 1 = m₁ by omega]; exact hseg₁.2.2.1
          rw [hb'] at hq
          exact Or.inr (Or.inl (sim₁.wf_reflect i s' b' hR₁' (hQ i _ hq)))
      · refine Or.inr (Or.inr ⟨cum m₂ k + t', by omega, by omega, ?_⟩)
        rw [show cum m₂ k + t' + 1 = cum m₂ k + (t' + 1) by omega, hat k t' (by omega),
          hat k (t' + 1) (by omega)]
        exact hA

/-- The composed simulation is an ordinary `FairObsSim`, so it can be composed again or fed
    to any theorem. Example: two-phase counter → ticker → ticker, as one simulation. -/
def twoPhaseComp : FairObsSim (Nat × Bool) Nat Nat Unit :=
  FairObsSim.comp twoPhaseAngle tickerSelf (fun _ h => h) (fun _ _ h => h) (fun _ => rfl)
    (fun _ _ _ h => h) (fun _ _ h => h) (fun _ _ h => h.2 rfl)

theorem twoPhaseComp_refines (e : exec (Nat × Bool)) (he : twoPhase.safety_stutter e)
    (hp : Progress (fun _ => True) incr e) :
    ∃ ea, ticker.safety_stutter ea ∧ weak_fairness (angle ticker.next id) ea := by
  obtain ⟨ea, hs, _, _, _, hw, _⟩ := twoPhaseComp.refines_stutter
    (fun _ s h => by
      simp only [twoPhaseComp, FairObsSim.comp, twoPhaseAngle, incr] at h
      have := congrArg Prod.fst h.2; simp at this) e he
  exact ⟨ea, hs, hw () hp⟩

/-- Three layers by repeated `comp`. -/
def twoPhaseComp3 : FairObsSim (Nat × Bool) Nat Nat Unit :=
  FairObsSim.comp twoPhaseComp tickerSelf (fun _ h => h) (fun _ _ h => h) (fun _ => rfl)
    (fun _ _ _ h => h) (fun _ _ h => h) (fun _ _ h => h.2 rfl)

/-! ### Reindexing fairness sets -/

/-- Rename (or select) fairness pairs: index `k : κ` stands for pair `r k` of `sim`.
    Pairs outside the range of `r` are dropped; a pair may be used more than once. -/
def FairObsSim.reindex {σ : Type u} {τ : Type v} {O : Type w} {ι : Type x} {κ : Type y}
    (sim : FairObsSim σ τ O ι) (r : κ → ι) : FairObsSim σ τ O κ where
  concrete := sim.concrete
  abstract := sim.abstract
  R := sim.R
  obs_c := sim.obs_c
  obs_a := sim.obs_a
  C := fun k => sim.C (r k)
  A := fun k => sim.A (r k)
  Q := fun k => sim.Q (r k)
  SF := fun k => sim.SF (r k)
  init_sim := sim.init_sim
  R_obs := sim.R_obs
  step_seg := fun s s' a hr hx => by
    obtain ⟨a', m, g, hR, hs, hc, hq⟩ := sim.step_seg s s' a hr hx
    exact ⟨a', m, g, hR, hs, fun k => hc (r k), fun k => hq (r k)⟩
  wf_reflect := fun k => sim.wf_reflect (r k)

/-- `comp` for layers with different fairness index types: pair `k` of the upper layer
    is fed by pair `r k` of the lower layer. -/
def FairObsSim.compVia {σ : Type u} {τ : Type v} {υ : Type y} {O : Type w} {ι : Type x}
    {κ : Type z} (sim₁ : FairObsSim σ τ O ι) (sim₂ : FairObsSim τ υ O κ) (r : κ → ι)
    (hinit : ∀ a, sim₁.abstract.init a → sim₂.concrete.init a)
    (hnext : ∀ a a', sim₁.abstract.next a a' → sim₂.concrete.next a a')
    (hobs : ∀ a, sim₂.obs_c a = sim₁.obs_a a)
    (hAC : ∀ k a a', sim₁.A (r k) a a' → sim₂.C k a a')
    (hQ : ∀ k a, sim₂.Q k a → enabled (sim₁.A (r k)) a)
    (hns₂ : ∀ k a, ¬ sim₂.C k a a) : FairObsSim σ υ O κ :=
  FairObsSim.comp (sim₁.reindex r) sim₂ hinit hnext hobs hAC hQ hns₂

/-- `compVia` across different index types: the lower layer is indexed by `Bool` (both
    indices name the same pair here), the upper by `Unit`, fed by lower pair `true`. -/
def twoPhaseCompVia : FairObsSim (Nat × Bool) Nat Nat Unit :=
  FairObsSim.compVia (twoPhaseAngle.reindex (fun _ : Bool => ())) tickerSelf (fun _ => true)
    (fun _ h => h) (fun _ _ h => h) (fun _ => rfl) (fun _ _ _ h => h) (fun _ _ h => h)
    (fun _ _ h => h.2 rfl)

end LeslieSim
