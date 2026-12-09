import Cert.Sim
/-
Refinement with an observation function and fairness transfer, on top of Sim.lean.
Std only, Lean 4.36.
-/

namespace LeslieSim

universe u v w x

/-! ### More of Leslie's operators -/

def enabled {σ : Type u} (a : action σ) (s : σ) : Prop := ∃ s', a s s'
def tla_enabled {σ : Type u} (a : action σ) : pred σ := state_pred (enabled a)
def eventually {σ : Type u} (p : pred σ) : pred σ := fun e => ∃ k, p (e.drop k)
def tla_implies {σ : Type u} (p q : pred σ) : pred σ := fun e => p e → q e

/-- Leslie's `𝒲ℱ a` = `□ ((□ Enabled a) → ◇ ⟨a⟩)`. -/
def weak_fairness {σ : Type u} (a : action σ) : pred σ :=
  always (tla_implies (always (tla_enabled a)) (eventually (action_pred a)))

/-- `□ ((□ ◇ Enabled a) → ◇ ⟨a⟩)` (Leslie defines no SF; this is the standard form). -/
def strong_fairness {σ : Type u} (a : action σ) : pred σ :=
  always (tla_implies (always (eventually (tla_enabled a))) (eventually (action_pred a)))

theorem wf_iff {σ : Type u} {a : action σ} {e : exec σ} :
    weak_fairness a e ↔
      ∀ n, (∀ m, enabled a (e (n + m))) → ∃ t, a (e (n + t)) (e (n + t + 1)) := by
  simp [weak_fairness, always, tla_implies, tla_enabled, state_pred, eventually, action_pred,
    exec.drop, Nat.add_assoc]

theorem sf_iff {σ : Type u} {a : action σ} {e : exec σ} :
    strong_fairness a e ↔
      ∀ n, (∀ m, ∃ t, enabled a (e (n + (m + t)))) → ∃ t, a (e (n + t)) (e (n + t + 1)) := by
  simp [strong_fairness, always, tla_implies, tla_enabled, state_pred, eventually, action_pred,
    exec.drop, Nat.add_assoc]

/-- TLA's `⟨A⟩_v`: an `A` step that changes `v`. `weak_fairness (angle A v)` is `WF_v(A)`. -/
def angle {σ : Type u} {V : Type w} (A : action σ) (v : σ → V) : action σ :=
  fun s s' => A s s' ∧ v s' ≠ v s

/-- Raw (unsubscripted) weak fairness of a reflexive action holds on a constant run, which is
    why fairness should be stated with `angle`. -/
theorem wf_reflexive_constant {σ : Type u} (A : action σ) (hA : ∀ s, A s s) (s : σ) :
    weak_fairness A (fun _ => s) :=
  wf_iff.mpr fun _ _ => ⟨0, hA s⟩

theorem wf_angle_constant {σ : Type u} {V : Type w} (A : action σ) (v : σ → V) (s : σ)
    (h : enabled (angle A v) s) : ¬ weak_fairness (angle A v) (fun _ => s) := by
  intro hwf
  obtain ⟨t, _, hne⟩ := wf_iff.mp hwf 0 (fun _ => h)
  exact hne rfl

/-! ### Gluing explicit segments -/

/-- Concatenation of segments `g i 0 .. g i (m i - 1)`. -/
def glue {τ : Type v} (m : Nat → Nat) (g : Nat → Nat → τ) (n : Nat) : τ :=
  g (pos m n).1 (pos m n).2

theorem pos_sum {m : Nat → Nat} (hm : ∀ i, 0 < m i) :
    ∀ n, cum m (pos m n).1 + (pos m n).2 = n
  | 0 => rfl
  | n + 1 => by
    have ih := pos_sum hm n
    have hlt := pos_lt hm n
    simp only [pos]
    split
    · simp only; omega
    · simp only [cum]; omega

theorem cum_ge {m : Nat → Nat} (hm : ∀ i, 0 < m i) : ∀ k, k ≤ cum m k
  | 0 => Nat.le_refl 0
  | k + 1 => by have := cum_ge hm k; have := hm k; simp only [cum]; omega

theorem glue_at {τ : Type v} {m : Nat → Nat} {g : Nat → Nat → τ} (hm : ∀ i, 0 < m i)
    (hlink : ∀ i, g i (m i) = g (i + 1) 0) (k j : Nat) (hj : j ≤ m k) :
    glue m g (cum m k + j) = g k j := by
  by_cases h : j < m k
  · simp only [glue, pos_from k (pos_cum hm k) j h]
  · have hj' : j = m k := by omega
    subst hj'
    have : cum m k + m k = cum m (k + 1) + 0 := by simp [cum]
    rw [this, hlink]
    simp only [glue, pos_from (k + 1) (pos_cum hm (k + 1)) 0 (hm _)]

/-- Every index lies in exactly one segment. -/
theorem glue_cover {m : Nat → Nat} (hm : ∀ i, 0 < m i) (n : Nat) :
    ∃ k j, j < m k ∧ n = cum m k + j :=
  ⟨(pos m n).1, (pos m n).2, pos_lt hm n, (pos_sum hm n).symm⟩

/-! ### Observed segments -/

/-- An abstract segment from `a` to `c` of length `m ≥ 1`: real or stuttering steps, and
    its observations read `obs a … obs a obs c … obs c` (at most one visible change). -/
def Seg {τ : Type v} {O : Type w} (next : action τ) (obs : τ → O) (a c : τ) (m : Nat)
    (g : Nat → τ) : Prop :=
  0 < m ∧ g 0 = a ∧ g m = c ∧
  (∀ j, j < m → next (g j) (g (j + 1)) ∨ g j = g (j + 1)) ∧
  (∀ j, j ≤ m → obs (g j) = obs a ∨ obs (g j) = obs c) ∧
  (∀ j, j < m → obs (g j) = obs c → obs (g (j + 1)) = obs c)

/-- A one-step segment (a real step or a stutter): explicit states `g 0 = a`, `g 1 = c`. -/
theorem Seg.single {τ : Type v} {O : Type w} {next : action τ} {obs : τ → O} {a c : τ}
    (h : next a c ∨ a = c) : Seg next obs a c 1 (fun j => if j = 0 then a else c) := by
  refine ⟨Nat.one_pos, rfl, rfl, fun j hj => ?_, fun j hj => ?_, fun j hj hc => ?_⟩
  · have : j = 0 := by omega
    subst this; simpa using h
  · by_cases h0 : j = 0 <;> simp [h0]
  · have : j = 0 := by omega
    subst this; simp

/-- Internal (observation-preserving) step. -/
def IStep {τ : Type v} {O : Type w} (next : action τ) (obs : τ → O) : action τ :=
  fun a b => next a b ∧ obs a = obs b

theorem istar_path {τ : Type v} {O : Type w} {next : action τ} {obs : τ → O} {a c : τ}
    (h : Star (IStep next obs) a c) :
    ∃ p : Nat × (Nat → τ), 0 < p.1 ∧ p.2 0 = a ∧ p.2 p.1 = c ∧
      (∀ j, j < p.1 → next (p.2 j) (p.2 (j + 1)) ∨ p.2 j = p.2 (j + 1)) ∧
      ∀ j, j ≤ p.1 → obs (p.2 j) = obs a := by
  obtain ⟨⟨m, g⟩, hm, h0, hmc, hs⟩ := Star.toPath h
  simp only at hm h0 hmc hs
  refine ⟨(m, g), hm, h0, hmc, fun j hj => ?_, ?_⟩
  · rcases hs j hj with h | h
    · exact Or.inl h.1
    · exact Or.inr h
  · show ∀ j, j ≤ m → obs (g j) = obs a
    intro j hj
    induction j with
    | zero => rw [h0]
    | succ j ih =>
      rw [← ih (by omega)]
      rcases hs j (by omega) with h | h
      · exact h.2.symm
      · rw [h]

/-- A path of internal steps only. -/
theorem Seg.of_internal {τ : Type v} {O : Type w} {next : action τ} {obs : τ → O} {a c : τ}
    (h : Star (IStep next obs) a c) : ∃ m g, Seg next obs a c m g := by
  obtain ⟨⟨m, g⟩, hm, h0, hmc, hs, ho⟩ := istar_path h
  simp only at hm h0 hmc hs ho
  have hac : obs c = obs a := by rw [← hmc]; exact ho m (Nat.le_refl _)
  exact ⟨m, g, hm, h0, hmc, hs, fun j hj => Or.inl (ho j hj),
    fun j hj _ => by rw [ho (j + 1) (by omega), hac]⟩

/-- Internal steps, one step `b → b'`, internal steps. The middle step is reported at index
    `j` so fairness obligations can point at it. -/
theorem Seg.of_visible {τ : Type v} {O : Type w} {next : action τ} {obs : τ → O}
    {a b b' c : τ} (h1 : Star (IStep next obs) a b) (hv : next b b')
    (h2 : Star (IStep next obs) b' c) :
    ∃ m g, Seg next obs a c m g ∧ ∃ j, j < m ∧ g j = b ∧ g (j + 1) = b' := by
  obtain ⟨⟨m1, g1⟩, hm1, h10, h1m, hs1, ho1⟩ := istar_path h1
  obtain ⟨⟨m2, g2⟩, hm2, h20, h2m, hs2, ho2⟩ := istar_path h2
  simp only at hm1 h10 h1m hs1 ho1 hm2 h20 h2m hs2 ho2
  have hc : obs c = obs b' := by rw [← h2m]; exact ho2 m2 (Nat.le_refl _)
  let g : Nat → τ := fun j => if j ≤ m1 then g1 j else g2 (j - (m1 + 1))
  have gl : ∀ j, j ≤ m1 → g j = g1 j := fun j hj => by simp [g, hj]
  have gr : ∀ j, m1 < j → g j = g2 (j - (m1 + 1)) := fun j hj => by
    simp [g, show ¬ j ≤ m1 by omega]
  have hobs : ∀ j, j ≤ m1 + 1 + m2 → obs (g j) = if j ≤ m1 then obs a else obs c := by
    intro j hjm
    by_cases hj : j ≤ m1
    · rw [gl j hj, ho1 j hj]; simp [hj]
    · rw [gr j (by omega), ho2 _ (by omega), hc]; simp [hj]
  refine ⟨m1 + 1 + m2, g, ⟨by omega, by rw [gl 0 (Nat.zero_le _), h10], ?_, ?_, ?_, ?_⟩,
    m1, by omega, by rw [gl m1 (Nat.le_refl _), h1m], by rw [gr _ (by omega)]; simpa using h20⟩
  · rw [gr _ (by omega)]; simpa [show m1 + 1 + m2 - (m1 + 1) = m2 by omega] using h2m
  · intro j hj
    by_cases hj1 : j < m1
    · rw [gl j (by omega), gl (j + 1) (by omega)]; exact hs1 j hj1
    · by_cases hj2 : j = m1
      · subst hj2
        rw [gl _ (Nat.le_refl _), gr _ (by omega), h1m]
        left; simpa [h20] using hv
      · rw [gr j (by omega), gr (j + 1) (by omega),
          show j + 1 - (m1 + 1) = (j - (m1 + 1)) + 1 by omega]
        exact hs2 _ (by omega)
  · intro j hj
    rw [hobs j hj]; split <;> simp
  · intro j hj hjc
    rw [hobs (j + 1) (by omega)]
    split
    · rw [hobs j (by omega)] at hjc; simpa [show j ≤ m1 by omega] using hjc
    · rfl

/-! ### Refinement with observations and fairness -/

/-- `y` is `x` with every element repeated one or more times: `y` shows the same observations
    as `x` up to stuttering. `y (f k) = x k`; block `[f k, f (k+1))` reads
    `x k … x k x (k+1) … x (k+1)`. -/
def StutterExpands {O : Type w} (f : Nat → Nat) (y x : Nat → O) : Prop :=
  f 0 = 0 ∧ (∀ k, f k < f (k + 1)) ∧ (∀ k, y (f k) = x k) ∧
  ∀ k n, f k ≤ n → n < f (k + 1) →
    (y n = x k ∨ y n = x (k + 1)) ∧ (y n = x (k + 1) → y (n + 1) = x (k + 1))

/-- Concrete progress for `C` relative to a state predicate `Q`: if `Q` holds from some
    point on, a `C` step follows. `weak_fairness C` gives this for `Q := enabled C`
    (`progress_of_wf`); other `Q` let any concrete liveness proof feed the transfer, as in
    Lamport's rule WF2. -/
def Progress {σ : Type u} (Q : σ → Prop) (C : action σ) (e : exec σ) : Prop :=
  ∀ n, (∀ m, Q (e (n + m))) → ∃ t, C (e (n + t)) (e (n + t + 1))

/-- Strong version: `Q` infinitely often forces a `C` step. -/
def SProgress {σ : Type u} (Q : σ → Prop) (C : action σ) (e : exec σ) : Prop :=
  ∀ n, (∀ m, ∃ t, Q (e (n + (m + t)))) → ∃ t, C (e (n + t)) (e (n + t + 1))

theorem progress_of_wf {σ : Type u} {C : action σ} {e : exec σ} (h : weak_fairness C e) :
    Progress (enabled C) C e := wf_iff.mp h

theorem sprogress_of_sf {σ : Type u} {C : action σ} {e : exec σ} (h : strong_fairness C e) :
    SProgress (enabled C) C e := sf_iff.mp h

/-- A forward simulation that matches each concrete step with an observed segment, and
    carries fairness obligations for pairs `(C i, A i)`:
    - `step_seg`: a concrete `C i` step is matched by a segment containing an `A i` step;
      wherever `A i` is enabled inside the segment, the concrete pre- or post-state
      satisfies `Q i`, or an `A i` step follows strictly later in the same segment (needed
      for SF only; for a one-step segment it is `wf_reflect` again). This form is closed
      under composition (`FairObsSim.comp`).
    - `wf_reflect`: at matched states, `A i` enabled implies `Q i` (all WF needs).
    Fairness premises are concrete progress facts (`Progress`, `SProgress`), the conclusion
    of WF2/SF2's temporal premise, left to the user. For TLA's `WF_v(A)` instantiate
    `A i := angle A v` (raw Leslie `𝒲ℱ` counts stuttering steps). Use `ι := Empty` for no
    fairness. -/
structure FairObsSim (σ : Type u) (τ : Type v) (O : Type w) (ι : Type x) where
  concrete : Spec σ
  abstract : Spec τ
  R : σ → τ → Prop
  obs_c : σ → O
  obs_a : τ → O
  C : ι → action σ
  A : ι → action τ
  Q : ι → σ → Prop
  /-- The pairs whose strong fairness is transferred; only these need the in-segment
      clause of `step_seg`. The default is the strictest choice: an instance that omits
      `SF` owes the clause for every pair. Set `SF i := False` for a pair that is only
      weakly fair (`gap_no_sf` in NodeCert.lean shows the clause cannot be dropped for the
      strong conclusion). -/
  SF : ι → Prop := fun _ => True
  init_sim : ∀ s, concrete.init s → ∃ a, abstract.init a ∧ R s a
  R_obs : ∀ s a, R s a → obs_c s = obs_a a
  step_seg : ∀ s s' a, R s a → concrete.next s s' →
    ∃ a' m g, R s' a' ∧ Seg abstract.next obs_a a a' m g ∧
      (∀ i, C i s s' → ∃ j, j < m ∧ A i (g j) (g (j + 1))) ∧
      (∀ i j, j < m → enabled (A i) (g j) → SF i →
        Q i s ∨ Q i s' ∨ ∃ j', j < j' ∧ j' < m ∧ A i (g j') (g (j' + 1)))
  wf_reflect : ∀ i s a, R s a → enabled (A i) a → Q i s

/-- Main theorem: every concrete behavior has an abstract stuttering behavior with the same
    observations up to stuttering, related at the matched points, and inheriting weak and
    strong fairness of each `A i` from the concrete `C i` (strong only for `SF i`). -/
theorem FairObsSim.refines {σ : Type u} {τ : Type v} {O : Type w} {ι : Type x}
    (sim : FairObsSim σ τ O ι) (e : exec σ) (he : sim.concrete.safety e) :
    ∃ ea, sim.abstract.safety_stutter ea ∧
      ∃ f, StutterExpands f (fun n => sim.obs_a (ea n)) (fun k => sim.obs_c (e k)) ∧
        (∀ k, sim.R (e k) (ea (f k))) ∧
        (∀ i, Progress (sim.Q i) (sim.C i) e → weak_fairness (sim.A i) ea) ∧
        (∀ i, sim.SF i → SProgress (sim.Q i) (sim.C i) e → strong_fairness (sim.A i) ea) := by
  obtain ⟨hinit, hnext⟩ := he
  have hn := always_action_iff.mp hnext
  -- Abstract matched states, with a chosen segment for each concrete step.
  obtain ⟨a, hP, hQ⟩ := dep_choice
    (P := fun k x => sim.R (e k) x ∧ (k = 0 → sim.abstract.init x))
    (Q := fun k x y => ∃ m g, Seg sim.abstract.next sim.obs_a x y m g ∧
      (∀ i, sim.C i (e k) (e (k + 1)) → ∃ j, j < m ∧ sim.A i (g j) (g (j + 1))) ∧
      (∀ i j, j < m → enabled (sim.A i) (g j) → sim.SF i →
        sim.Q i (e k) ∨ sim.Q i (e (k + 1)) ∨ ∃ j', j < j' ∧ j' < m ∧ sim.A i (g j') (g (j' + 1))))
    (by obtain ⟨x, hx, hr⟩ := sim.init_sim (e 0) hinit; exact ⟨x, hr, fun _ => hx⟩)
    (fun k x hx => by
      obtain ⟨y, m, g, hr, hseg, hc, hen⟩ := sim.step_seg _ _ x hx.1 (hn k)
      exact ⟨y, ⟨m, g, hseg, hc, hen⟩, hr, fun h => absurd h (Nat.succ_ne_zero k)⟩)
  have hQ' := fun k => Classical.choose_spec (hQ k)
  let m := fun k => Classical.choose (hQ k)
  have hQ'' := fun k => Classical.choose_spec (hQ' k)
  let g := fun k => Classical.choose (hQ' k)
  have hseg : ∀ k, Seg sim.abstract.next sim.obs_a (a k) (a (k + 1)) (m k) (g k) :=
    fun k => (hQ'' k).1
  have hfairC : ∀ k i, sim.C i (e k) (e (k + 1)) →
      ∃ j, j < m k ∧ sim.A i (g k j) (g k (j + 1)) := fun k => (hQ'' k).2.1
  have hen : ∀ k i j, j < m k → enabled (sim.A i) (g k j) → sim.SF i →
      sim.Q i (e k) ∨ sim.Q i (e (k + 1)) ∨
        ∃ j', j < j' ∧ j' < m k ∧ sim.A i (g k j') (g k (j' + 1)) :=
    fun k => (hQ'' k).2.2
  have hm : ∀ k, 0 < m k := fun k => (hseg k).1
  have hlink : ∀ k, g k (m k) = g (k + 1) 0 := fun k => by
    rw [(hseg k).2.2.1, (hseg (k + 1)).2.1]
  have hR : ∀ k, sim.R (e k) (a k) := fun k => (hP k).1
  let ea := glue m g
  have hat : ∀ k j, j ≤ m k → ea (cum m k + j) = g k j := glue_at hm hlink
  have hatf : ∀ k, ea (cum m k) = a k := fun k => by
    have := hat k 0 (Nat.zero_le _); simp at this; rw [this]; exact (hseg k).2.1
  -- Steps of `ea`.
  have hstep : ∀ n, sim.abstract.next (ea n) (ea (n + 1)) ∨ ea n = ea (n + 1) := by
    intro n
    obtain ⟨k, j, hj, rfl⟩ := glue_cover hm n
    rw [hat k j (by omega), show cum m k + j + 1 = cum m k + (j + 1) by omega,
      hat k (j + 1) (by omega)]
    exact (hseg k).2.2.2.1 j hj
  refine ⟨ea, ⟨?_, always_action_iff.mpr hstep⟩, cum m, ⟨rfl, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · show sim.abstract.init (ea 0)
    have := hatf 0; simp [cum] at this; rw [this]; exact (hP 0).2 rfl
  · intro k; simp only [cum]; have := hm k; omega
  · intro k; show sim.obs_a (ea (cum m k)) = sim.obs_c (e k)
    rw [hatf, sim.R_obs _ _ (hR k)]
  · intro k n h1 h2
    have hj : n - cum m k < m k := by simp only [cum] at h2; omega
    have hn' : n = cum m k + (n - cum m k) := by omega
    have hobs := (hseg k).2.2.2.2
    show (sim.obs_a (ea n) = sim.obs_c (e k) ∨ sim.obs_a (ea n) = sim.obs_c (e (k + 1))) ∧
      (sim.obs_a (ea n) = sim.obs_c (e (k + 1)) → sim.obs_a (ea (n + 1)) = sim.obs_c (e (k + 1)))
    rw [sim.R_obs _ _ (hR k), sim.R_obs _ _ (hR (k + 1))]
    refine ⟨?_, fun h => ?_⟩
    · rw [hn', hat k _ (by omega)]; exact hobs.1 _ (by omega)
    · rw [show n + 1 = cum m k + (n - cum m k + 1) by omega, hat k _ (by omega)]
      rw [hn', hat k _ (by omega)] at h
      exact hobs.2 _ hj h
  · intro k; rw [hatf]; exact hR k
  -- Weak fairness: continuous enabledness of `A i` reaches the matched points.
  · intro i hwf
    apply wf_iff.mpr
    intro n hcont
    obtain ⟨t, ht⟩ := hwf n (fun t => by
      apply sim.wf_reflect i _ _ (hR (n + t))
      have := hcont (cum m (n + t) - n)
      have hle := cum_ge hm (n + t)
      rwa [show n + (cum m (n + t) - n) = cum m (n + t) by omega, hatf] at this)
    obtain ⟨j, hj, hA⟩ := hfairC (n + t) i ht
    have hle := cum_ge hm (n + t)
    refine ⟨cum m (n + t) + j - n, ?_⟩
    rw [show n + (cum m (n + t) + j - n) = cum m (n + t) + j by omega,
      show cum m (n + t) + j + 1 = cum m (n + t) + (j + 1) by omega,
      hat _ _ (by omega), hat _ _ (by omega)]
    exact hA
  -- Strong fairness: every enabled point of `A i` lies in some segment, whose concrete
  -- state has `C i` enabled.
  · intro i hSF hsf
    apply sf_iff.mpr
    intro n hinf
    apply Classical.byContradiction
    intro hdir
    apply hdir
    obtain ⟨t, ht⟩ := hsf n (fun mm => by
      obtain ⟨t, htA⟩ := hinf (cum m (n + mm) - n)
      have hle := cum_ge hm (n + mm)
      obtain ⟨k, j, hj, hkj⟩ := glue_cover hm (n + (cum m (n + mm) - n + t))
      -- k ≥ n + mm, since the point is at or after cum (n + mm).
      have hk : n + mm ≤ k := by
        apply Classical.byContradiction; intro hlt
        have hmono : ∀ a b, a ≤ b → cum m a ≤ cum m b := by
          intro a b hab
          induction hab with
          | refl => exact Nat.le_refl _
          | step _ ih => simp only [cum]; omega
        have h1 := hmono (k + 1) (n + mm) (by omega)
        simp only [cum] at h1
        omega
      rcases hen k i j hj (by rw [hkj, hat k j (by omega)] at htA; exact htA) hSF with
        hq | hq | ⟨j', hjj, hj', hA⟩
      · exact ⟨k - (n + mm), by rwa [show n + (mm + (k - (n + mm))) = k by omega]⟩
      · exact ⟨k + 1 - (n + mm), by rwa [show n + (mm + (k + 1 - (n + mm))) = k + 1 by omega]⟩
      · exfalso; apply hdir
        refine ⟨cum m k + j' - n, ?_⟩
        rw [show n + (cum m k + j' - n) = cum m k + j' by omega,
          show cum m k + j' + 1 = cum m k + (j' + 1) by omega,
          hat _ _ (by omega), hat _ _ (by omega)]
        exact hA)
    obtain ⟨j, hj, hA⟩ := hfairC (n + t) i ht
    have hle := cum_ge hm (n + t)
    refine ⟨cum m (n + t) + j - n, ?_⟩
    rw [show n + (cum m (n + t) + j - n) = cum m (n + t) + j by omega,
      show cum m (n + t) + j + 1 = cum m (n + t) + (j + 1) by omega,
      hat _ _ (by omega), hat _ _ (by omega)]
    exact hA

/-! ### Without fairness: step condition in `Star` form -/

/-- Each concrete step is matched by internal abstract steps, optionally around one visible
    step. -/
def VPath {τ : Type v} {O : Type w} (next : action τ) (obs : τ → O) (a c : τ) : Prop :=
  Star (IStep next obs) a c ∨
    ∃ b b', Star (IStep next obs) a b ∧ next b b' ∧ Star (IStep next obs) b' c

/-- A `Star` of internal steps or one visible step between internal steps (`VPath`) is an
    observed segment. Lets semantic proofs state `step_back` with `VPath`. -/
theorem VPath.toSeg {τ : Type v} {O : Type w} {next : action τ} {obs : τ → O} {a c : τ}
    (h : VPath next obs a c) : ∃ m g, Seg next obs a c m g := by
  rcases h with hi | ⟨b, b', h1, hv, h2⟩
  · exact Seg.of_internal hi
  · obtain ⟨m, g, hs, _⟩ := Seg.of_visible h1 hv h2
    exact ⟨m, g, hs⟩

structure ObsSim (σ : Type u) (τ : Type v) (O : Type w) where
  concrete : Spec σ
  abstract : Spec τ
  R : σ → τ → Prop
  obs_c : σ → O
  obs_a : τ → O
  init_sim : ∀ s, concrete.init s → ∃ a, abstract.init a ∧ R s a
  R_obs : ∀ s a, R s a → obs_c s = obs_a a
  step_sim : ∀ s s' a, R s a → concrete.next s s' →
    ∃ a', VPath abstract.next obs_a a a' ∧ R s' a'

/-- Refinement with hiding: the concrete observations are, up to stuttering, those of an
    abstract behavior. -/
theorem ObsSim.refines {σ : Type u} {τ : Type v} {O : Type w} (sim : ObsSim σ τ O)
    (e : exec σ) (he : sim.concrete.safety e) :
    ∃ ea, sim.abstract.safety_stutter ea ∧
      ∃ f, StutterExpands f (fun n => sim.obs_a (ea n)) (fun k => sim.obs_c (e k)) ∧
        ∀ k, sim.R (e k) (ea (f k)) := by
  let fs : FairObsSim σ τ O Empty :=
    { concrete := sim.concrete, abstract := sim.abstract, R := sim.R, obs_c := sim.obs_c,
      obs_a := sim.obs_a, C := Empty.elim, A := Empty.elim, Q := Empty.elim,
      init_sim := sim.init_sim, R_obs := sim.R_obs, wf_reflect := fun i => i.elim
      step_seg := fun s s' a hr hn => by
        obtain ⟨a', hp, hr'⟩ := sim.step_sim s s' a hr hn
        obtain ⟨m, g, hs⟩ := hp.toSeg
        exact ⟨a', m, g, hr', hs, fun i => i.elim, fun i => i.elim⟩ }
  obtain ⟨ea, hs, f, hx, hR, _⟩ := fs.refines e he
  exact ⟨ea, hs, f, hx, hR⟩

/-! ### Worked example: fairness through an internal step

Concrete: `(x, pc)` first sets `pc` (invisible), then increments `x` and clears `pc`.
Abstract: `x` ticks under weak fairness. The concrete increment is never continuously
enabled, so `WF(increment) ⇒ WF(tick)` does not apply; the transfer goes through
`Progress True increment`, which concrete safety alone implies. -/

def twoPhase : Spec (Nat × Bool) where
  init := fun s => s = (0, false)
  next := fun s s' => (s.2 = false ∧ s' = (s.1, true)) ∨ (s.2 = true ∧ s' = (s.1 + 1, false))

def incr : action (Nat × Bool) := fun s s' => s.2 = true ∧ s' = (s.1 + 1, false)

def ticker : Spec Nat where
  init := fun a => a = 0
  next := fun a a' => a' = a + 1

def twoPhaseSim : FairObsSim (Nat × Bool) Nat Nat Unit where
  concrete := twoPhase
  abstract := ticker
  R := fun s a => a = s.1
  obs_c := fun s => s.1
  obs_a := fun a => a
  C := fun _ => incr
  A := fun _ => ticker.next
  Q := fun _ _ => True
  wf_reflect := fun _ _ _ _ _ => trivial
  init_sim := fun s hs => ⟨0, rfl, by subst hs; rfl⟩
  R_obs := fun s a h => h.symm
  step_seg := fun s s' a hr hn => by
    rcases hn with ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    · obtain ⟨m, g, hs⟩ := Seg.of_internal (next := ticker.next) (obs := fun a : Nat => a)
        (Star.refl (a := a))
      refine ⟨a, m, g, hr, hs, fun _ hc => ?_, fun _ _ _ _ _ => Or.inl trivial⟩
      simp [incr, hpc] at hc
    · obtain ⟨m, g, hs, j, hj, hgj, hgj'⟩ := Seg.of_visible (next := ticker.next)
        (obs := fun a : Nat => a) (Star.refl (a := a)) (show ticker.next a (a + 1) from rfl)
        Star.refl
      refine ⟨a + 1, m, g, by simp [hr], hs, fun _ _ => ⟨j, hj, ?_⟩, fun _ _ _ _ _ => Or.inl trivial⟩
      rw [hgj, hgj']; rfl

theorem twoPhase_progress (e : exec (Nat × Bool)) (he : twoPhase.safety e) :
    Progress (fun _ => True) incr e := by
  intro n _
  have hn := always_action_iff.mp he.2
  rcases hn n with ⟨_, h⟩ | ⟨hpc, h⟩
  · refine ⟨1, ?_⟩
    rcases hn (n + 1) with ⟨hpc', _⟩ | h2
    · rw [h] at hpc'; simp at hpc'
    · exact h2
  · exact ⟨0, hpc, h⟩

theorem twoPhase_refines (e : exec (Nat × Bool)) (he : twoPhase.safety e) :
    ∃ ea, ticker.safety_stutter ea ∧
      (∃ f, StutterExpands f (fun n => ea n) (fun k => (e k).1)) ∧
      weak_fairness ticker.next ea := by
  obtain ⟨ea, hs, f, hx, _, hwf, _⟩ := twoPhaseSim.refines e he
  exact ⟨ea, hs, ⟨f, hx⟩, hwf () (twoPhase_progress e he)⟩

/-- Standard-rule instance: identity refinement of `ticker` with `Q := enabled C` and
    `WF_v` via `angle`, discharged through `Seg.single`. -/
def tickerSelf : FairObsSim Nat Nat Nat Unit where
  concrete := ticker
  abstract := ticker
  R := fun s a => a = s
  obs_c := fun s => s
  obs_a := fun a => a
  C := fun _ => angle ticker.next id
  A := fun _ => angle ticker.next id
  Q := fun _ => enabled (angle ticker.next id)
  wf_reflect := fun _ s a hr h => by subst hr; exact h
  init_sim := fun s hs => ⟨s, hs, rfl⟩
  R_obs := fun s a h => h.symm
  step_seg := fun s s' a hr hn => by
    subst hr
    refine ⟨s', 1, _, rfl, Seg.single (Or.inl hn), fun _ hc => ⟨0, Nat.one_pos, by simpa using hc⟩,
      fun _ j hj h _ => Or.inl ?_⟩
    have : j = 0 := by omega
    subst this; simpa using h

theorem tickerSelf_wf (e : exec Nat) (he : ticker.safety e)
    (hwf : weak_fairness (angle ticker.next id) e) :
    ∃ ea, ticker.safety_stutter ea ∧ weak_fairness (angle ticker.next id) ea := by
  obtain ⟨ea, hs, _, _, _, hw, _⟩ := tickerSelf.refines e he
  exact ⟨ea, hs, hw () (progress_of_wf hwf)⟩

end LeslieSim
