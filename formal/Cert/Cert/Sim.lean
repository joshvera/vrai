/-
Simulation soundness for Leslie-style TLA specs (std only, Lean 4.36).
Definitions mirror rupakm/leslie @ 58e58b2 (Basic.lean, Refinement.lean).
-/
namespace LeslieSim

universe u v w

/-! ### Mirror of Leslie's definitions -/

def exec (σ : Type u) := Nat → σ
def pred (σ : Type u) := exec σ → Prop
def action (σ : Type u) := σ → σ → Prop
def exec.drop {σ : Type u} (k : Nat) (e : exec σ) : exec σ := fun n => e (k + n)
def state_pred {σ : Type u} (f : σ → Prop) : pred σ := fun e => f (e 0)
def action_pred {σ : Type u} (a : action σ) : pred σ := fun e => a (e 0) (e 1)
def tla_and {σ : Type u} (p q : pred σ) : pred σ := fun e => p e ∧ q e
def always {σ : Type u} (p : pred σ) : pred σ := fun e => ∀ k, p (e.drop k)
def pred_implies {σ : Type u} (p q : pred σ) : Prop := ∀ e, p e → q e

structure Spec (σ : Type u) where
  init : σ → Prop
  next : action σ
  fair : List (action σ) := []

/-- `⌜ init ⌝ ∧ □ ⟨next⟩` -/
def Spec.safety {σ : Type u} (spec : Spec σ) : pred σ :=
  tla_and (state_pred spec.init) (always (action_pred spec.next))

/-- `⌜ init ⌝ ∧ □ ⟨fun s s' => next s s' ∨ s = s'⟩` -/
def Spec.safety_stutter {σ : Type u} (spec : Spec σ) : pred σ :=
  tla_and (state_pred spec.init)
    (always (action_pred (fun s s' => spec.next s s' ∨ s = s')))

inductive Star {α : Type u} (r : α → α → Prop) : α → α → Prop where
  | refl : Star r a a
  | step : r a b → Star r b c → Star r a c

theorem always_action_iff {σ : Type u} {a : action σ} {e : exec σ} :
    always (action_pred a) e ↔ ∀ k, a (e k) (e (k + 1)) := by
  simp [always, action_pred, exec.drop]

theorem Star.preserve_inv {α : Type u} {r : α → α → Prop} {inv : α → Prop}
    (h : ∀ a b, inv a → r a b → inv b) {a b : α} (hs : Star r a b) (ha : inv a) : inv b := by
  induction hs with
  | refl => exact ha
  | step hab _ ih => exact ih (h _ _ ha hab)

/-! ### General tools -/

/-- A `Star` path as a function on `[0, m]` with `m ≥ 1`, each step a real step or a
    stutter (an empty path becomes one stutter step). -/
theorem Star.toPath {α : Type u} {r : α → α → Prop} {a b : α} (h : Star r a b) :
    ∃ p : Nat × (Nat → α), 0 < p.1 ∧ p.2 0 = a ∧ p.2 p.1 = b ∧
      ∀ j, j < p.1 → r (p.2 j) (p.2 (j + 1)) ∨ p.2 j = p.2 (j + 1) := by
  induction h with
  | @refl a => exact ⟨(1, fun _ => a), Nat.one_pos, rfl, rfl, fun _ _ => Or.inr rfl⟩
  | @step a b c hab _ ih =>
    obtain ⟨⟨m, g⟩, hm, h0, hmc, hs⟩ := ih
    simp only at hm h0 hmc hs
    refine ⟨(m + 1, fun j => if j = 0 then a else g (j - 1)), by omega, by simp, ?_, ?_⟩
    · simpa using hmc
    · intro j hj
      cases j with
      | zero => left; simpa [h0] using hab
      | succ k => simpa using hs k (by simp at hj; omega)

/-- Infinite pigeonhole on a list, for properties downward closed in `n`. -/
theorem list_pigeon {α : Type u} {P : α → Nat → Prop}
    (hmono : ∀ x m n, m ≤ n → P x n → P x m) :
    ∀ (l : List α), (∀ n, ∃ x ∈ l, P x n) → ∃ x ∈ l, ∀ n, P x n
  | [], h => by obtain ⟨x, hx, _⟩ := h 0; cases hx
  | y :: t, h => by
    by_cases hy : ∀ n, P y n
    · exact ⟨y, by simp, hy⟩
    · obtain ⟨n0, hn0⟩ := Classical.not_forall.mp hy
      have ht : ∀ n, ∃ x ∈ t, P x n := fun n => by
        obtain ⟨x, hx, hp⟩ := h (max n n0)
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact absurd (hmono _ _ _ (Nat.le_max_right n n0) hp) hn0
        · exact ⟨x, hx', hmono _ _ _ (Nat.le_max_left n n0) hp⟩
      obtain ⟨x, hx, hp⟩ := list_pigeon hmono t ht
      exact ⟨x, List.mem_cons_of_mem _ hx, hp⟩

/-- Sequence built by dependent choice. -/
noncomputable def dcSeq {α : Type u} {P : Nat → α → Prop} {Q : Nat → α → α → Prop}
    (h0 : ∃ x, P 0 x) (hs : ∀ i x, P i x → ∃ y, Q i x y ∧ P (i + 1) y) :
    (i : Nat) → {x // P i x}
  | 0 => ⟨Classical.choose h0, Classical.choose_spec h0⟩
  | i + 1 =>
    let p := dcSeq h0 hs i
    ⟨Classical.choose (hs i p.1 p.2), (Classical.choose_spec (hs i p.1 p.2)).2⟩

theorem dep_choice {α : Type u} {P : Nat → α → Prop} {Q : Nat → α → α → Prop}
    (h0 : ∃ x, P 0 x) (hs : ∀ i x, P i x → ∃ y, Q i x y ∧ P (i + 1) y) :
    ∃ f : Nat → α, (∀ i, P i (f i)) ∧ ∀ i, Q i (f i) (f (i + 1)) :=
  ⟨fun i => (dcSeq h0 hs i).1, fun i => (dcSeq h0 hs i).2,
   fun i => (Classical.choose_spec (hs i (dcSeq h0 hs i).1 (dcSeq h0 hs i).2)).1⟩

/-! ### Flattening: a sequence of `Star` segments is one stuttering execution -/

def cum (m : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => cum m k + m k

/-- Position (segment, offset) of global index `n`. -/
def pos (m : Nat → Nat) : Nat → Nat × Nat
  | 0 => (0, 0)
  | n + 1 =>
    let p := pos m n
    if p.2 + 1 < m p.1 then (p.1, p.2 + 1) else (p.1 + 1, 0)

theorem pos_lt {m : Nat → Nat} (hm : ∀ i, 0 < m i) : ∀ n, (pos m n).2 < m (pos m n).1
  | 0 => hm 0
  | n + 1 => by
    simp only [pos]
    split
    · assumption
    · exact hm _

theorem pos_from {m : Nat → Nat} (k : Nat) (h : pos m (cum m k) = (k, 0)) :
    ∀ j, j < m k → pos m (cum m k + j) = (k, j)
  | 0, _ => by simpa using h
  | j + 1, hj => by
    have ih := pos_from k h j (by omega)
    show pos m ((cum m k + j) + 1) = (k, j + 1)
    simp only [pos, ih]
    simp [hj]

theorem pos_cum {m : Nat → Nat} (hm : ∀ i, 0 < m i) : ∀ k, pos m (cum m k) = (k, 0)
  | 0 => rfl
  | k + 1 => by
    have hk := hm k
    have h1 := pos_from k (pos_cum hm k) (m k - 1) (by omega)
    have e : cum m (k + 1) = (cum m k + (m k - 1)) + 1 := by simp [cum]; omega
    rw [e]
    simp only [pos, h1]
    simp
    omega

theorem flatten {τ : Type v} {next : action τ} (a : Nat → τ)
    (hstep : ∀ i, Star next (a i) (a (i + 1))) :
    ∃ ea : exec τ, ea 0 = a 0 ∧ (∀ n, next (ea n) (ea (n + 1)) ∨ ea n = ea (n + 1)) ∧
      ∃ f : Nat → Nat, (∀ k, f k ≤ f (k + 1)) ∧ ∀ k, ea (f k) = a k := by
  have hp := fun i => Star.toPath (hstep i)
  let F := fun i => Classical.choose (hp i)
  have hF := fun i => Classical.choose_spec (hp i)
  let m := fun i => (F i).1
  let g := fun i => (F i).2
  have hm : ∀ i, 0 < m i := fun i => (hF i).1
  have hg0 : ∀ i, g i 0 = a i := fun i => (hF i).2.1
  have hgm : ∀ i, g i (m i) = a (i + 1) := fun i => (hF i).2.2.1
  have hgs : ∀ i j, j < m i → next (g i j) (g i (j + 1)) ∨ g i j = g i (j + 1) :=
    fun i => (hF i).2.2.2
  refine ⟨fun n => g (pos m n).1 (pos m n).2, ?_, ?_, cum m, ?_, ?_⟩
  · exact hg0 0
  · intro n
    have hlt := pos_lt hm n
    show next (g (pos m n).1 (pos m n).2) (g (pos m (n + 1)).1 (pos m (n + 1)).2) ∨ _
    simp only [pos]
    split
    · exact hgs _ _ hlt
    · rename_i hn
      have he : (pos m n).2 + 1 = m (pos m n).1 := by omega
      simp only [hg0]
      rw [← hgm, ← he]
      exact hgs _ _ hlt
  · intro k; simp [cum]
  · intro k
    show g (pos m (cum m k)).1 (pos m (cum m k)).2 = a k
    rw [pos_cum hm k]
    exact hg0 k

/-- Package a flattened execution as Leslie's `safety_stutter`. -/
theorem safety_stutter_of_segments {τ : Type v} (spec : Spec τ) (a : Nat → τ)
    (hinit : spec.init (a 0)) (hstep : ∀ i, Star spec.next (a i) (a (i + 1))) :
    ∃ ea, spec.safety_stutter ea ∧
      ∃ f : Nat → Nat, (∀ k, f k ≤ f (k + 1)) ∧ ∀ k, ea (f k) = a k := by
  obtain ⟨ea, h0, hs, f, hf, hfa⟩ := flatten a hstep
  refine ⟨ea, ⟨?_, always_action_iff.mpr hs⟩, f, hf, hfa⟩
  show spec.init (ea 0)
  rw [h0]; exact hinit

/-! ### Forward simulation (Leslie's `SimulationRel`) -/

structure SimulationRel (σ : Type u) (τ : Type v) where
  concrete : Spec σ
  abstract : Spec τ
  R : σ → τ → Prop
  init_sim : ∀ s, concrete.init s → ∃ a, abstract.init a ∧ R s a
  step_sim : ∀ s s' a, R s a → concrete.next s s' →
    ∃ a', Star abstract.next a a' ∧ R s' a'

/-- Leslie's `SimulationRel.soundness`, verbatim statement, now proved. -/
theorem SimulationRel.soundness {σ : Type u} {τ : Type v}
    (sim : SimulationRel σ τ)
    : ∀ e, sim.concrete.safety e →
        ∃ ea, sim.abstract.safety_stutter ea ∧
          ∃ f : Nat → Nat, (∀ k, f k ≤ f (k + 1)) ∧ ∀ k, sim.R (e k) (ea (f k)) := by
  intro e ⟨hinit, hnext⟩
  have hn := always_action_iff.mp hnext
  obtain ⟨a, hP, hQ⟩ := dep_choice
    (P := fun i x => sim.R (e i) x ∧ (i = 0 → sim.abstract.init x))
    (Q := fun _ x y => Star sim.abstract.next x y)
    (by obtain ⟨x, hx, hr⟩ := sim.init_sim (e 0) hinit; exact ⟨x, hr, fun _ => hx⟩)
    (fun i x hx => by
      obtain ⟨y, hy, hr⟩ := sim.step_sim _ _ x hx.1 (hn i)
      exact ⟨y, hy, hr, fun h => absurd h (Nat.succ_ne_zero i)⟩)
  obtain ⟨ea, hsafe, f, hf, hfa⟩ :=
    safety_stutter_of_segments sim.abstract a ((hP 0).2 rfl) hQ
  exact ⟨ea, hsafe, f, hf, fun k => by rw [hfa]; exact (hP k).1⟩

/-! ### König's lemma for backward chains -/

/-- `d` steps of `T` matching positions `i .. i+d` of `R`, starting at `x`. -/
def BExt {τ : Type v} (R : Nat → τ → Prop) (T : τ → τ → Prop) (i : Nat) (x : τ) (d : Nat) :
    Prop :=
  ∃ c : Nat → τ, c 0 = x ∧ (∀ j, j ≤ d → R (i + j) (c j)) ∧ (∀ j, j < d → T (c j) (c (j + 1)))

theorem BExt.mono {τ : Type v} {R : Nat → τ → Prop} {T : τ → τ → Prop} {i : Nat} {x : τ}
    {m n : Nat} (hmn : m ≤ n) (h : BExt R T i x n) : BExt R T i x m := by
  obtain ⟨c, h0, hR, hS⟩ := h
  exact ⟨c, h0, fun j hj => hR j (by omega), fun j hj => hS j (by omega)⟩

/-- Every image of position `N` ends a `T`-chain matching positions `0 .. N` and starting
    in `I` (Lynch-Vaandrager 1995, Thm 3.17(1); needs no finiteness). -/
theorem back_prefix {τ : Type v} (R : Nat → τ → Prop) (I : τ → Prop) (T : τ → τ → Prop)
    (init_back : ∀ a, R 0 a → I a)
    (step_back : ∀ k a', R (k + 1) a' → ∃ a, T a a' ∧ R k a) :
    ∀ N a', R N a' → ∃ c : Nat → τ, c N = a' ∧ I (c 0) ∧
      (∀ j, j ≤ N → R j (c j)) ∧ (∀ j, j < N → T (c j) (c (j + 1)))
  | 0, a', hr => ⟨fun _ => a', rfl, init_back _ hr,
      fun j hj => by rw [Nat.le_zero.mp hj]; exact hr, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | N + 1, a', hr => by
    obtain ⟨a, hs, ha⟩ := step_back N a' hr
    obtain ⟨c, hcN, hc0, hcR, hcS⟩ := back_prefix R I T init_back step_back N a ha
    refine ⟨fun j => if j = N + 1 then a' else c j, by simp, ?_, ?_, ?_⟩
    · simpa using hc0
    · intro j hj
      by_cases h : j = N + 1
      · subst h; simpa using hr
      · simpa [h] using hcR j (by omega)
    · intro j hj
      by_cases h : j = N
      · subst h; simpa [hcN] using hs
      · have h1 : j ≠ N + 1 := by omega
        simpa [h1, h] using hcS j (by omega)

/-- **König's lemma for backward chains.** If every position has a nonempty, finite set of
    images, images at position 0 satisfy `I`, and every image at `k+1` has a `T`-predecessor
    among the images at `k`, then one infinite `T`-chain runs through images at every
    position. -/
theorem back_koenig {τ : Type v} (R : Nat → τ → Prop) (I : τ → Prop) (T : τ → τ → Prop)
    (fin : ∀ k, ∃ l : List τ, ∀ a, R k a → a ∈ l)
    (total : ∀ k, ∃ a, R k a)
    (init_back : ∀ a, R 0 a → I a)
    (step_back : ∀ k a', R (k + 1) a' → ∃ a, T a a' ∧ R k a) :
    ∃ a : Nat → τ, I (a 0) ∧ (∀ k, R k (a k)) ∧ ∀ k, T (a k) (a (k + 1)) := by
  have pre := back_prefix R I T init_back step_back
  -- Root: an image of position 0 extendable to every depth.
  have root : ∃ x, ∀ d, BExt R T 0 x d := by
    obtain ⟨l, hl⟩ := fin 0
    obtain ⟨x, _, hx⟩ := list_pigeon (P := fun x d => BExt R T 0 x d)
      (fun x m n hmn h => h.mono hmn) l (fun d => by
        obtain ⟨a, ha⟩ := total d
        obtain ⟨c, _, _, hcR, hcS⟩ := pre d a ha
        exact ⟨c 0, hl _ (hcR 0 (Nat.zero_le _)), c, rfl,
          fun j hj => by simpa using hcR j hj, hcS⟩)
    exact ⟨x, hx⟩
  -- Step: an extendable image has an extendable `T`-successor (finite branching).
  have step : ∀ i x, (∀ d, BExt R T i x d) → ∃ y, T x y ∧ ∀ d, BExt R T (i + 1) y d := by
    intro i x hx
    obtain ⟨l, hl⟩ := fin (i + 1)
    obtain ⟨y, _, hy⟩ := list_pigeon (P := fun y d => T x y ∧ BExt R T (i + 1) y d)
      (fun y m n hmn h => ⟨h.1, h.2.mono hmn⟩) l (fun d => by
        obtain ⟨c, hc0, hcR, hcS⟩ := hx (d + 1)
        refine ⟨c 1, hl _ (hcR 1 (by omega)), by rw [← hc0]; exact hcS 0 (by omega),
          fun j => c (j + 1), rfl, fun j hj => ?_, fun j hj => hcS (j + 1) (by omega)⟩
        have := hcR (j + 1) (by omega)
        rwa [show i + (j + 1) = i + 1 + j by omega] at this)
    exact ⟨y, (hy 0).1, fun d => (hy d).2⟩
  obtain ⟨a, hP, hQ⟩ := dep_choice (P := fun i x => ∀ d, BExt R T i x d)
    (Q := fun _ x y => T x y) root step
  have hR : ∀ k, R k (a k) := fun k => by
    obtain ⟨c, hc0, hcR, _⟩ := hP k 0
    have := hcR 0 (Nat.le_refl 0)
    simpa [hc0] using this
  exact ⟨a, init_back _ (hR 0), hR, hQ⟩

theorem Star.trans {α : Type u} {r : α → α → Prop} {a b c : α} (h1 : Star r a b)
    (h2 : Star r b c) : Star r a c := by
  induction h1 with
  | refl => exact h2
  | step hab _ ih => exact Star.step hab (ih h2)

/-! ### Backward simulation -/

/-- Leslie's `BackwardSimulationRel` (forward-style init, no totality). -/
structure BackwardSimulationRel (σ : Type u) (τ : Type v) where
  concrete : Spec σ
  abstract : Spec τ
  R : σ → τ → Prop
  init_sim : ∀ s, concrete.init s → ∃ a, abstract.init a ∧ R s a
  step_sim : ∀ s s' a', R s' a' → concrete.next s s' →
    ∃ a, Star abstract.next a a' ∧ R s a

/-- The invariant-transfer statement Leslie leaves as `sorry`. -/
def LeslieBackwardInvClaim : Prop :=
  ∀ (σ τ : Type) (sim : BackwardSimulationRel σ τ) (inv : τ → Prop),
    (∀ a, sim.abstract.init a → inv a) →
    (∀ a a', inv a → sim.abstract.next a a' → inv a') →
    ∀ (P : σ → Prop), (∀ s a, sim.R s a → inv a → P s) →
    pred_implies sim.concrete.safety (always (state_pred P))

/-- Counterexample 1: `R` relates only the initial state, so `step_sim` holds vacuously. -/
theorem leslie_backward_inv_false : ¬ LeslieBackwardInvClaim := by
  intro h
  let sim : BackwardSimulationRel Bool Unit :=
    { concrete := { init := fun s => s = false, next := fun _ s' => s' = true }
      abstract := { init := fun _ => True, next := fun _ _ => True }
      R := fun s _ => s = false
      init_sim := fun s hs => ⟨(), trivial, hs⟩
      step_sim := fun s s' a' hr hn => by simp_all }
  have := h Bool Unit sim (fun _ => True) (fun _ _ => trivial) (fun _ _ _ _ => trivial)
    (fun s => s = false) (fun _ _ hr _ => hr) (fun k => if k = 0 then false else true)
    ⟨rfl, always_action_iff.mpr (fun k => by simp [sim])⟩ 1
  simp [state_pred, exec.drop] at this

/-- Counterexample 2: even with totality, Leslie's forward-style init is too weak. The
    unreachable abstract state `true` is related to the concrete initial state. -/
theorem leslie_backward_inv_false_total :
    ∃ (sim : BackwardSimulationRel Nat Bool) (inv : Bool → Prop) (P : Nat → Prop),
      (∀ s, ∃ a, sim.R s a) ∧
      (∀ a, sim.abstract.init a → inv a) ∧
      (∀ a a', inv a → sim.abstract.next a a' → inv a') ∧
      (∀ s a, sim.R s a → inv a → P s) ∧
      ¬ pred_implies sim.concrete.safety (always (state_pred P)) := by
  refine ⟨{ concrete := { init := fun s => s = 0, next := fun s s' => s' = s + 1 }
            abstract := { init := fun a => a = false, next := fun a a' => a' = a }
            R := fun s a => (s = 0 ∧ a = false) ∨ a = true
            init_sim := fun s hs => ⟨false, rfl, Or.inl ⟨hs, rfl⟩⟩
            step_sim := fun s s' a' hr hn => by
              rcases hr with ⟨h0, _⟩ | rfl
              · simp at hn; omega
              · exact ⟨true, Star.refl, Or.inr rfl⟩ },
          fun a => a = false, fun s => s = 0, ?_, ?_, ?_, ?_, ?_⟩
  · intro s; exact ⟨true, Or.inr rfl⟩
  · intro a h; exact h
  · intro a a' h h'; simp_all
  · intro s a hr hi; rcases hr with ⟨h, _⟩ | rfl
    · exact h
    · simp at hi
  · intro h
    have := h (fun k => k) ⟨rfl, always_action_iff.mpr (fun k => rfl)⟩ 1
    simp [state_pred, exec.drop] at this

/-- Lynch-Vaandrager backward simulation, state-based: every image of a concrete
    initial state is abstract-initial, steps are matched backward by `Star`, and `R` is
    total. Step matching and totality are required only on states satisfying a concrete
    inductive invariant `cinv` (take `fun _ => True` for the plain LV definition), so `R`
    need not be extended to unreachable states. -/
structure BackwardSim (σ : Type u) (τ : Type v) where
  concrete : Spec σ
  abstract : Spec τ
  R : σ → τ → Prop
  cinv : σ → Prop := fun _ => True
  cinv_init : ∀ s, concrete.init s → cinv s := by intros; trivial
  cinv_next : ∀ s s', cinv s → concrete.next s s' → cinv s' := by intros; trivial
  init_back : ∀ s a, concrete.init s → R s a → abstract.init a
  step_back : ∀ s s' a', cinv s → R s' a' → concrete.next s s' →
    ∃ a, Star abstract.next a a' ∧ R s a
  total : ∀ s, cinv s → ∃ a, R s a

theorem BackwardSim.cinv_exec {σ : Type u} {τ : Type v} (sim : BackwardSim σ τ)
    (e : exec σ) (hinit : sim.concrete.init (e 0))
    (hn : ∀ k, sim.concrete.next (e k) (e (k + 1))) : ∀ k, sim.cinv (e k)
  | 0 => sim.cinv_init _ hinit
  | k + 1 => sim.cinv_next _ _ (BackwardSim.cinv_exec sim e hinit hn k) (hn k)

/-- Finite-trace soundness (state form of Lynch-Vaandrager 1995, Thm 3.17(1); needs no
    finiteness): every abstract image of the `N`-th concrete state ends an abstract chain
    from an initial state that matches the concrete prefix. -/
theorem BackwardSim.prefix {σ : Type u} {τ : Type v} (sim : BackwardSim σ τ)
    (e : exec σ) (hinit : sim.concrete.init (e 0))
    (hn : ∀ k, sim.concrete.next (e k) (e (k + 1))) :
    ∀ N a', sim.R (e N) a' → ∃ c : Nat → τ, c N = a' ∧ sim.abstract.init (c 0) ∧
      (∀ j, j ≤ N → sim.R (e j) (c j)) ∧ (∀ j, j < N → Star sim.abstract.next (c j) (c (j + 1))) :=
  back_prefix (fun k x => sim.R (e k) x) sim.abstract.init (Star sim.abstract.next)
    (fun _ h => sim.init_back _ _ hinit h)
    (fun k a' h => sim.step_back _ _ a' (sim.cinv_exec e hinit hn k) h (hn k))

/-- Corrected invariant transfer for backward simulations. -/
theorem BackwardSim.preserves_invariant {σ : Type u} {τ : Type v} (sim : BackwardSim σ τ)
    (inv : τ → Prop)
    (hinv_init : ∀ a, sim.abstract.init a → inv a)
    (hinv_next : ∀ a a', inv a → sim.abstract.next a a' → inv a')
    (P : σ → Prop)
    (hRP : ∀ s a, sim.R s a → inv a → P s)
    : pred_implies sim.concrete.safety (always (state_pred P)) := by
  intro e ⟨hinit, hnext⟩ k
  have hn := always_action_iff.mp hnext
  obtain ⟨a, ha⟩ := sim.total (e k) (sim.cinv_exec e hinit hn k)
  obtain ⟨c, hck, hc0, _, hcS⟩ := sim.prefix e hinit hn k a ha
  have : ∀ j, j ≤ k → inv (c j) := by
    intro j hj
    induction j with
    | zero => exact hinv_init _ hc0
    | succ j ih => exact Star.preserve_inv hinv_next (hcS j (by omega)) (ih (by omega))
  show P (e (k + 0))
  simpa [← hck] using hRP _ _ ha (by rw [← hck]; exact this k (Nat.le_refl k))

/-- **Textbook result** (Lynch-Vaandrager 1995, Thm 3.17(2), state-based with stuttering):
    an image-finite backward simulation gives every concrete behavior a matching abstract
    behavior. Same conclusion as `SimulationRel.soundness`. Proof by König's lemma
    (`back_koenig`). -/
theorem BackwardSim.soundness {σ : Type u} {τ : Type v} (sim : BackwardSim σ τ)
    (fin : ∀ s, sim.cinv s → ∃ l : List τ, ∀ a, sim.R s a → a ∈ l)
    : ∀ e, sim.concrete.safety e →
        ∃ ea, sim.abstract.safety_stutter ea ∧
          ∃ f : Nat → Nat, (∀ k, f k ≤ f (k + 1)) ∧ ∀ k, sim.R (e k) (ea (f k)) := by
  intro e ⟨hinit, hnext⟩
  have hn := always_action_iff.mp hnext
  have hc := sim.cinv_exec e hinit hn
  obtain ⟨a, hI, hR, hQ⟩ := back_koenig (fun k x => sim.R (e k) x) sim.abstract.init
    (Star sim.abstract.next) (fun k => fin _ (hc k)) (fun k => sim.total _ (hc k))
    (fun _ h => sim.init_back _ _ hinit h)
    (fun k a' h => sim.step_back _ _ a' (hc k) h (hn k))
  obtain ⟨ea, hsafe, f, hf, hfa⟩ := safety_stutter_of_segments sim.abstract a hI hQ
  exact ⟨ea, hsafe, f, hf, fun k => by rw [hfa]; exact hR k⟩

/-- Image-finiteness cannot simply be dropped: an infinite-image backward simulation whose concrete
    side runs forever while every abstract behavior has a finite step budget. -/
theorem backward_needs_image_finite :
    ∃ sim : BackwardSim Nat (Nat × Nat), ∃ e, sim.concrete.safety e ∧
      ¬ ∃ ea, sim.abstract.safety_stutter ea ∧
          ∃ f : Nat → Nat, (∀ k, f k ≤ f (k + 1)) ∧ ∀ k, sim.R (e k) (ea (f k)) := by
  refine ⟨{ concrete := { init := fun s => s = 0, next := fun s s' => s' = s + 1 }
            abstract := { init := fun a => a.1 = 0
                          next := fun a a' => a'.1 = a.1 + 1 ∧ a'.2 + 1 = a.2 }
            R := fun s a => a.1 = s
            init_back := fun s a hs hr => by simp_all
            step_back := fun s s' a' _ hr hn => ⟨(s, a'.2 + 1),
              Star.step (b := a') (by simp_all) Star.refl, rfl⟩
            total := fun s _ => ⟨(s, 0), rfl⟩ },
          fun k => k, ⟨rfl, always_action_iff.mpr (fun k => rfl)⟩, ?_⟩
  rintro ⟨ea, ⟨h0, hs⟩, f, _, hR⟩
  have hs' := always_action_iff.mp hs
  -- c + b is invariant along any stuttering abstract behavior.
  have hinv : ∀ n, (ea n).1 + (ea n).2 = (ea 0).1 + (ea 0).2 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rcases hs' n with ⟨h1, h2⟩ | h
      · omega
      · rw [← h]; exact ih
  have := hinv (f ((ea 0).2 + 1))
  have hk := hR ((ea 0).2 + 1)
  simp at hk
  have h0' : (ea 0).1 = 0 := h0
  omega

/-! ### Worked example: a prophecy-style backward simulation

The abstract spec commits to an output bit at initialization; the concrete spec picks it
only when it outputs. No forward simulation exists from the undecided concrete state,
but a backward one does, with images of size at most 2. -/

def ProphecyR : Option Bool → Bool × Bool → Prop
  | none, a => a.1 = false
  | some b, a => a = (true, b)

def prophecySim : BackwardSim (Option Bool) (Bool × Bool) where
  concrete := { init := fun s => s = none
                next := fun s s' => (s = none ∧ s' ≠ none) ∨ (s ≠ none ∧ s' = s) }
  abstract := { init := fun a => a.1 = false
                next := fun a a' => a.1 = false ∧ a' = (true, a.2) }
  R := ProphecyR
  init_back := fun s a hs hr => by subst hs; exact hr
  step_back := fun s s' a' _ hr hn => by
    rcases hn with ⟨rfl, hs'⟩ | ⟨hs, rfl⟩
    · match s', hr with
      | none, _ => exact absurd rfl hs'
      | some b, hr =>
        simp only [ProphecyR] at hr; subst hr
        exact ⟨(false, b), Star.step ⟨rfl, rfl⟩ Star.refl, rfl⟩
    · exact ⟨a', Star.refl, hr⟩
  total := fun s _ => match s with
    | none => ⟨(false, false), rfl⟩
    | some b => ⟨(true, b), rfl⟩

theorem prophecy_sound : ∀ e, prophecySim.concrete.safety e →
    ∃ ea, prophecySim.abstract.safety_stutter ea ∧
      ∃ f : Nat → Nat, (∀ k, f k ≤ f (k + 1)) ∧ ∀ k, prophecySim.R (e k) (ea (f k)) :=
  prophecySim.soundness fun s _ => match s with
    | none => ⟨[(false, false), (false, true)], fun a ha => by
        obtain ⟨x, y⟩ := a
        simp only [prophecySim, ProphecyR] at ha; subst ha; cases y <;> simp⟩
    | some b => ⟨[(true, b)], fun a ha => by
        simp only [prophecySim, ProphecyR] at ha; simp [ha]⟩

end LeslieSim
