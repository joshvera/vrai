import Cert.ObsFair
/-
Stuttering concrete side, composition, and list-checked segments. Std only, Lean 4.36.
-/

namespace LeslieSim

universe u v w x y

/-! ### Concrete behaviors that stutter -/

/-- Same as `FairObsSim.refines`, for a concrete behavior that may stutter
    (`safety_stutter`, i.e. `□[next]`), so terminating and quiescent models are covered.
    Concrete stutters map to abstract stutters; a stutter cannot be a fair `C i` step.
    Irreflexivity of `C i` is only needed at `R`-related (hence reachable) states, so a
    certificate checker can establish it by enumeration. -/
theorem FairObsSim.refines_stutter_on {σ : Type u} {τ : Type v} {O : Type w} {ι : Type x}
    (sim : FairObsSim σ τ O ι) (hC : ∀ i s a, sim.R s a → ¬ sim.C i s s) (e : exec σ)
    (he : sim.concrete.safety_stutter e) :
    ∃ ea, sim.abstract.safety_stutter ea ∧
      ∃ f, StutterExpands f (fun n => sim.obs_a (ea n)) (fun k => sim.obs_c (e k)) ∧
        (∀ k, sim.R (e k) (ea (f k))) ∧
        (∀ i, Progress (sim.Q i) (sim.C i) e → weak_fairness (sim.A i) ea) ∧
        (∀ i, sim.SF i → SProgress (sim.Q i) (sim.C i) e → strong_fairness (sim.A i) ea) := by
  let sim' : FairObsSim σ τ O ι :=
    { sim with
      concrete := { init := sim.concrete.init
                    next := fun s s' => sim.concrete.next s s' ∨ s = s' }
      step_seg := fun s s' a hr hn => by
        rcases hn with hn | rfl
        · exact sim.step_seg s s' a hr hn
        · refine ⟨a, 1, fun j => if j = 0 then a else a, hr, Seg.single (Or.inr rfl),
            fun i hc => absurd hc (hC i s a hr), fun i j hj h _ => Or.inl ?_⟩
          exact sim.wf_reflect i s a hr (by simpa using h) }
  exact sim'.refines e he

/-- `refines_stutter_on` with `C i` irreflexive everywhere (e.g. `angle` actions). -/
theorem FairObsSim.refines_stutter {σ : Type u} {τ : Type v} {O : Type w} {ι : Type x}
    (sim : FairObsSim σ τ O ι) (hC : ∀ i s, ¬ sim.C i s s) (e : exec σ)
    (he : sim.concrete.safety_stutter e) :
    ∃ ea, sim.abstract.safety_stutter ea ∧
      ∃ f, StutterExpands f (fun n => sim.obs_a (ea n)) (fun k => sim.obs_c (e k)) ∧
        (∀ k, sim.R (e k) (ea (f k))) ∧
        (∀ i, Progress (sim.Q i) (sim.C i) e → weak_fairness (sim.A i) ea) ∧
        (∀ i, sim.SF i → SProgress (sim.Q i) (sim.C i) e → strong_fairness (sim.A i) ea) :=
  sim.refines_stutter_on (fun i s _ _ => hC i s) e he

/-! ### Stuttering expansion composes -/

theorem strict_mono_of_succ {f : Nat → Nat} (hf : ∀ k, f k < f (k + 1)) :
    ∀ a b, a < b → f a < f b := by
  intro a b hab
  induction hab with
  | refl => exact hf a
  | step _ ih => exact Nat.lt_trans ih (hf _)

theorem mono_of_succ {f : Nat → Nat} (hf : ∀ k, f k < f (k + 1)) {a b : Nat} (h : a ≤ b) :
    f a ≤ f b := by
  rcases Nat.eq_or_lt_of_le h with rfl | h
  · exact Nat.le_refl _
  · exact Nat.le_of_lt (strict_mono_of_succ hf a b h)

/-- Every index falls in a block `[g p, g (p+1))`. -/
theorem block_of {g : Nat → Nat} (h0 : g 0 = 0) (hg : ∀ k, g k < g (k + 1)) :
    ∀ n, ∃ p, g p ≤ n ∧ n < g (p + 1)
  | 0 => ⟨0, by rw [h0]; exact Nat.le_refl 0, by have := hg 0; omega⟩
  | n + 1 => by
    obtain ⟨p, h1, h2⟩ := block_of h0 hg n
    by_cases h : n + 1 < g (p + 1)
    · exact ⟨p, by omega, h⟩
    · exact ⟨p + 1, by omega, by have := hg (p + 1); omega⟩

theorem StutterExpands.trans {O : Type w} {f g : Nat → Nat} {x y z : Nat → O}
    (hf : StutterExpands f y x) (hg : StutterExpands g z y) :
    StutterExpands (fun k => g (f k)) z x := by
  obtain ⟨f0, fs, fx, fb⟩ := hf
  obtain ⟨g0, gs, gy, gb⟩ := hg
  refine ⟨by simp [f0, g0], fun k => strict_mono_of_succ gs _ _ (fs k),
    fun k => by simp [gy, fx], ?_⟩
  intro k n h1 h2
  obtain ⟨p, hp1, hp2⟩ := block_of g0 gs n
  -- p lies in f's block k
  simp only at h1 h2
  have hpk1 : f k ≤ p := by
    apply Classical.byContradiction; intro hc
    have := mono_of_succ gs (show p + 1 ≤ f k by omega); omega
  have hpk2 : p < f (k + 1) := by
    apply Classical.byContradiction; intro hc
    have := mono_of_succ gs (show f (k + 1) ≤ p by omega); omega
  -- y p and y (p+1) are in {x k, x (k+1)}
  have hyp := fb k p hpk1 hpk2
  have hyp1 : y (p + 1) = x k ∨ y (p + 1) = x (k + 1) := by
    by_cases hlt : p + 1 < f (k + 1)
    · exact (fb k (p + 1) (by omega) hlt).1
    · rw [show p + 1 = f (k + 1) by omega, fx]; exact Or.inr rfl
  have hzn := gb p n hp1 hp2
  refine ⟨?_, fun hz => ?_⟩
  · rcases hzn.1 with h | h <;> rw [h]
    · exact hyp.1
    · exact hyp1
  · -- z n = x (k+1) forces z n = y (p+1) = x (k+1)
    have hy1 : y (p + 1) = x (k + 1) ∧ z n = y (p + 1) := by
      rcases hzn.1 with h | h
      · have hyp' : y p = x (k + 1) := h ▸ hz
        have := hyp.2 hyp'
        exact ⟨this, by rw [h, hyp', this]⟩
      · exact ⟨h ▸ hz, h⟩
    rw [← hy1.1]
    exact hzn.2 hy1.2

/-! ### Composing two simulations -/

/-- Stack two refinements: `sim₁` refines σ into τ, `sim₂` refines τ into υ, sharing the
    observation on τ. The concrete side may stutter. Hypotheses are inclusions: τ's spec as
    produced by `sim₁` satisfies `sim₂`'s concrete spec, each middle fair action `sim₁.A i`
    is a `sim₂.C i` step, and `sim₂.Q i` implies `sim₁.A i` enabled. Fairness of `sim₂.A i`
    then follows from concrete progress for `sim₁`, through WF/SF of `sim₁.A i`. With
    `angle` actions the irreflexivity hypotheses hold by `fun _ _ h => h.2 rfl`. -/
theorem FairObsSim.refines_trans {σ : Type u} {τ : Type v} {υ : Type y} {O : Type w}
    {ι : Type x} (sim₁ : FairObsSim σ τ O ι) (sim₂ : FairObsSim τ υ O ι)
    (hinit : ∀ a, sim₁.abstract.init a → sim₂.concrete.init a)
    (hnext : ∀ a a', sim₁.abstract.next a a' → sim₂.concrete.next a a')
    (hobs : ∀ a, sim₂.obs_c a = sim₁.obs_a a)
    (hAC : ∀ i a a', sim₁.A i a a' → sim₂.C i a a')
    (hQ : ∀ i a, sim₂.Q i a → enabled (sim₁.A i) a)
    (hns₁ : ∀ i s, ¬ sim₁.C i s s) (hns₂ : ∀ i a, ¬ sim₂.C i a a)
    (e : exec σ) (he : sim₁.concrete.safety_stutter e) :
    ∃ eb, sim₂.abstract.safety_stutter eb ∧
      ∃ f, StutterExpands f (fun n => sim₂.obs_a (eb n)) (fun k => sim₁.obs_c (e k)) ∧
        (∀ k, ∃ b, sim₁.R (e k) b ∧ sim₂.R b (eb (f k))) ∧
        (∀ i, Progress (sim₁.Q i) (sim₁.C i) e → weak_fairness (sim₂.A i) eb) ∧
        (∀ i, sim₁.SF i → sim₂.SF i → SProgress (sim₁.Q i) (sim₁.C i) e →
          strong_fairness (sim₂.A i) eb) := by
  obtain ⟨ea, ⟨hai, hastep⟩, f₁, hx₁, hR₁, hw₁, hs₁⟩ := sim₁.refines_stutter hns₁ e he
  have hsa : sim₂.concrete.safety_stutter ea := by
    refine ⟨hinit _ hai, always_action_iff.mpr fun k => ?_⟩
    rcases always_action_iff.mp hastep k with h | h
    · exact Or.inl (hnext _ _ h)
    · exact Or.inr h
  obtain ⟨eb, hsb, f₂, hx₂, hR₂, hw₂, hs₂⟩ := sim₂.refines_stutter hns₂ ea hsa
  refine ⟨eb, hsb, fun k => f₂ (f₁ k), ?_, fun k => ⟨ea (f₁ k), hR₁ k, hR₂ _⟩, ?_, ?_⟩
  · have hx₂' : StutterExpands f₂ (fun n => sim₂.obs_a (eb n)) (fun n => sim₁.obs_a (ea n)) := by
      simpa [hobs] using hx₂
    exact hx₁.trans hx₂'
  · intro i hp
    apply hw₂ i
    intro n hq
    obtain ⟨t, ht⟩ := wf_iff.mp (hw₁ i hp) n (fun m => hQ i _ (hq m))
    exact ⟨t, hAC i _ _ ht⟩
  · intro i h1 h2 hp
    apply hs₂ i h2
    intro n hq
    obtain ⟨t, ht⟩ := sf_iff.mp (hs₁ i h1 hp) n (fun m => by
      obtain ⟨t, h⟩ := hq m; exact ⟨t, hQ i _ h⟩)
    exact ⟨t, hAC i _ _ ht⟩

/-- `twoPhaseSim` with the abstract fair action stated as TLA's `⟨tick⟩_id`. -/
def twoPhaseAngle : FairObsSim (Nat × Bool) Nat Nat Unit where
  concrete := twoPhase
  abstract := ticker
  R := fun s a => a = s.1
  obs_c := fun s => s.1
  obs_a := fun a => a
  C := fun _ => incr
  A := fun _ => angle ticker.next id
  Q := fun _ _ => True
  wf_reflect := fun _ _ _ _ _ => trivial
  init_sim := twoPhaseSim.init_sim
  R_obs := twoPhaseSim.R_obs
  step_seg := fun s s' a hr hn => by
    obtain ⟨a', m, g, h1, h2, h3, _⟩ := twoPhaseSim.step_seg s s' a hr hn
    refine ⟨a', m, g, h1, h2, fun i hc => ?_, fun _ _ _ _ _ => Or.inl trivial⟩
    obtain ⟨j, hj, hA⟩ := h3 i hc
    have hA' : g (j + 1) = g j + 1 := hA
    exact ⟨j, hj, hA, by show g (j + 1) ≠ g j; omega⟩

/-- Composition example: the two-phase counter refines `ticker` with `WF_id(tick)`,
    stacked through `tickerSelf`. The concrete run may stutter, so concrete progress of
    `incr` is a premise (from concrete fairness or a liveness proof). -/
theorem twoPhase_refines_trans (e : exec (Nat × Bool)) (he : twoPhase.safety_stutter e)
    (hp : Progress (fun _ => True) incr e) :
    ∃ eb, ticker.safety_stutter eb ∧ weak_fairness (angle ticker.next id) eb := by
  obtain ⟨eb, hsb, _, _, _, hw, _⟩ := FairObsSim.refines_trans twoPhaseAngle tickerSelf
    (fun _ h => h) (fun _ _ h => h) (fun _ => rfl) (fun _ _ _ h => h) (fun _ _ h => h)
    (fun _ s h => by
      simp only [twoPhaseAngle, incr] at h
      obtain ⟨h1, h2⟩ := h
      have := congrArg Prod.fst h2; simp at this) (fun _ _ h => h.2 rfl) e he
  exact ⟨eb, hsb, hw () hp⟩

/-! ### Segments as checked lists (certificate interface)

A model checker emits each segment as the explicit list `[a, …, c]` (at least two states;
a stutter is `[a, a]`). `segCheck` decides `Seg` for it with Boolean tests the checker can
provide; `segCheck_sound` turns a passing check into a `Seg`. -/

def segCheck {τ : Type v} (nextB eqB obsEqB : τ → τ → Bool) (a c : τ) (L : List τ) : Bool :=
  let g := fun j => L.getD j a
  let m := L.length - 1
  decide (2 ≤ L.length) && eqB (g 0) a && eqB (g m) c &&
  (List.range m).all (fun j => nextB (g j) (g (j + 1)) || eqB (g j) (g (j + 1))) &&
  (List.range (m + 1)).all (fun j => obsEqB (g j) a || obsEqB (g j) c) &&
  (List.range m).all (fun j => !obsEqB (g j) c || obsEqB (g (j + 1)) c)

theorem segCheck_sound {τ : Type v} {O : Type w} {next : action τ} {obs : τ → O}
    {nextB eqB obsEqB : τ → τ → Bool}
    (hnext : ∀ s t, nextB s t = true → next s t)
    (heq : ∀ s t, eqB s t = true → s = t)
    (hobs : ∀ s t, obsEqB s t = true ↔ obs s = obs t)
    {a c : τ} {L : List τ} (h : segCheck nextB eqB obsEqB a c L = true) :
    Seg next obs a c (L.length - 1) (fun j => L.getD j a) := by
  simp only [segCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨hlen, h0⟩, hm⟩, hs⟩, ho⟩, hmono⟩ := h
  refine ⟨by omega, heq _ _ h0, heq _ _ hm, fun j hj => ?_, fun j hj => ?_, fun j hj hc => ?_⟩
  · rcases hs j hj with h | h
    · exact Or.inl (hnext _ _ h)
    · exact Or.inr (heq _ _ h)
  · rcases ho j (by omega) with h | h
    · exact Or.inl ((hobs _ _).mp h)
    · exact Or.inr ((hobs _ _).mp h)
  · rcases hmono j hj with h | h
    · have h' := (hobs (L.getD j a) c).mpr hc
      rw [h'] at h; exact absurd h (by decide)
    · exact (hobs _ _).mp h

/-! ### Concrete invariants -/

/-- `FairObsSim` whose obligations need only hold on concrete states satisfying an inductive
    invariant `I` (WF2's side condition `P` lives here). -/
structure FairObsSimInv (σ : Type u) (τ : Type v) (O : Type w) (ι : Type x) where
  concrete : Spec σ
  abstract : Spec τ
  R : σ → τ → Prop
  obs_c : σ → O
  obs_a : τ → O
  C : ι → action σ
  A : ι → action τ
  Q : ι → σ → Prop
  SF : ι → Prop := fun _ => True
  I : σ → Prop
  I_init : ∀ s, concrete.init s → I s
  I_next : ∀ s s', I s → concrete.next s s' → I s'
  init_sim : ∀ s, concrete.init s → ∃ a, abstract.init a ∧ R s a
  R_obs : ∀ s a, I s → R s a → obs_c s = obs_a a
  step_seg : ∀ s s' a, I s → R s a → concrete.next s s' →
    ∃ a' m g, R s' a' ∧ Seg abstract.next obs_a a a' m g ∧
      (∀ i, C i s s' → ∃ j, j < m ∧ A i (g j) (g (j + 1))) ∧
      (∀ i j, j < m → enabled (A i) (g j) → SF i →
        Q i s ∨ Q i s' ∨ ∃ j', j < j' ∧ j' < m ∧ A i (g j') (g (j' + 1)))
  wf_reflect : ∀ i s a, I s → R s a → enabled (A i) a → Q i s

/-- Fold the invariant into the relation. -/
def FairObsSimInv.toFairObsSim {σ : Type u} {τ : Type v} {O : Type w} {ι : Type x}
    (sim : FairObsSimInv σ τ O ι) : FairObsSim σ τ O ι where
  concrete := sim.concrete
  abstract := sim.abstract
  R := fun s a => sim.R s a ∧ sim.I s
  obs_c := sim.obs_c
  obs_a := sim.obs_a
  C := sim.C
  A := sim.A
  Q := sim.Q
  SF := sim.SF
  init_sim := fun s hs => by
    obtain ⟨a, ha, hr⟩ := sim.init_sim s hs
    exact ⟨a, ha, hr, sim.I_init s hs⟩
  R_obs := fun s a h => sim.R_obs s a h.2 h.1
  step_seg := fun s s' a h hn => by
    obtain ⟨a', m, g, hr, hs, hc, he⟩ := sim.step_seg s s' a h.2 h.1 hn
    exact ⟨a', m, g, ⟨hr, sim.I_next s s' h.2 hn⟩, hs, hc, he⟩
  wf_reflect := fun i s a h hen => sim.wf_reflect i s a h.2 h.1 hen

/-- A certificate segment checked by evaluation: `ticker` goes 3 → 4 with a leading
    internal stutter, as a model checker would emit it. -/
example : Seg ticker.next (fun a : Nat => a) 3 4 2 (fun j => [3, 3, 4].getD j 3) :=
  segCheck_sound (next := ticker.next) (obs := fun a : Nat => a) (a := 3) (c := 4)
    (L := [3, 3, 4]) (nextB := fun a b => b == a + 1) (eqB := fun a b => a == b)
    (obsEqB := fun a b => a == b)
    (fun s t h => by simpa [ticker] using h) (fun s t h => by simpa using h)
    (fun s t => by simp) (by decide)

end LeslieSim
