import Cert.Cert
/-
Backward simulations with observations, and a certificate format and checker for them.
Std only, Lean 4.36.

A forward simulation must pick the abstract successor when the concrete step happens; a
backward simulation picks the abstract predecessor, so it can relate a concrete state to
*all* abstract states whose future is still open (prophecy). Soundness needs every concrete
state to have finitely many images (`BackwardSim.soundness`, König's lemma); the
certificate below lists each node's images, so it is image-finite by construction.

Contents:
- `back_koenig`: König's lemma for backward chains, over any step relation.
- `BackObsSim`: a backward simulation with observations and observed segments; `refines`
  and `refines_stutter` give the conclusion of `FairObsSim.refines` without fairness.
- `refines_fwd_bwd`: a forward `ObsSim` followed by a `BackObsSim` (the shape the
  completeness theorem in `Complete.lean` produces).
- `SafeOracle`, `BCert`, `SafeOracle.checkB`, `checkB_sound`: the certificate format,
  the Boolean checker, and its soundness theorem.
- A prophecy example checked by `decide`, and a proof that no forward simulation with the
  same observations exists for it.
-/

namespace LeslieSim

universe u v w x y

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

/-! ### Backward simulation with observations -/

/-- A backward simulation that matches each concrete step `s → s'` backward: every image
    `a'` of `s'` is reached from some image `a` of `s` by an observed segment (`Seg`: real
    or stuttering abstract steps, at most one visible change). Obligations other than
    `init_back` and `R_obs` need only hold on states satisfying a concrete inductive
    invariant `cinv` (for a certificate: the certified reachable states). -/
structure BackObsSim (σ : Type u) (τ : Type v) (O : Type w) where
  concrete : Spec σ
  abstract : Spec τ
  R : σ → τ → Prop
  obs_c : σ → O
  obs_a : τ → O
  cinv : σ → Prop
  cinv_init : ∀ s, concrete.init s → cinv s
  cinv_next : ∀ s s', cinv s → concrete.next s s' → cinv s'
  init_back : ∀ s a, concrete.init s → R s a → abstract.init a
  R_obs : ∀ s a, R s a → obs_c s = obs_a a
  step_back : ∀ s s' a', cinv s → R s' a' → concrete.next s s' →
    ∃ a m g, R s a ∧ Seg abstract.next obs_a a a' m g
  total : ∀ s, cinv s → ∃ a, R s a

/-- Image-finiteness on invariant states. -/
def BackObsSim.ImageFinite {σ : Type u} {τ : Type v} {O : Type w} (sim : BackObsSim σ τ O) :
    Prop :=
  ∀ s, sim.cinv s → ∃ l : List τ, ∀ a, sim.R s a → a ∈ l

theorem BackObsSim.cinv_exec {σ : Type u} {τ : Type v} {O : Type w} (sim : BackObsSim σ τ O)
    (e : exec σ) (hinit : sim.concrete.init (e 0))
    (hn : ∀ k, sim.concrete.next (e k) (e (k + 1))) : ∀ k, sim.cinv (e k)
  | 0 => sim.cinv_init _ hinit
  | k + 1 => sim.cinv_next _ _ (BackObsSim.cinv_exec sim e hinit hn k) (hn k)

/-- **Soundness.** An image-finite backward simulation gives every concrete behavior an
    abstract stuttering behavior with the same observations up to stuttering, related at
    the matched points: the conclusion of `FairObsSim.refines` without fairness. The chain
    of matched abstract states comes from `back_koenig`; gluing its segments reuses
    `FairObsSim.refines` on the index line `0 → 1 → 2 → …`. -/
theorem BackObsSim.refines {σ : Type u} {τ : Type v} {O : Type w} (sim : BackObsSim σ τ O)
    (fin : sim.ImageFinite) (e : exec σ) (he : sim.concrete.safety e) :
    ∃ ea, sim.abstract.safety_stutter ea ∧
      ∃ f, StutterExpands f (fun n => sim.obs_a (ea n)) (fun k => sim.obs_c (e k)) ∧
        ∀ k, sim.R (e k) (ea (f k)) := by
  obtain ⟨hinit, hnext⟩ := he
  have hn := always_action_iff.mp hnext
  have hc := sim.cinv_exec e hinit hn
  obtain ⟨a, hI, hR, hT⟩ := back_koenig (fun k x => sim.R (e k) x) sim.abstract.init
    (fun x y => ∃ m g, Seg sim.abstract.next sim.obs_a x y m g)
    (fun k => fin _ (hc k)) (fun k => sim.total _ (hc k))
    (fun x h => sim.init_back _ _ hinit h)
    (fun k a' h => by
      obtain ⟨a, m, g, hr, hs⟩ := sim.step_back _ _ a' (hc k) h (hn k)
      exact ⟨a, ⟨m, g, hs⟩, hr⟩)
  let line : FairObsSim Nat τ O Empty :=
    { concrete := { init := fun k => k = 0, next := fun k k' => k' = k + 1 }
      abstract := sim.abstract
      R := fun k x => x = a k
      obs_c := fun k => sim.obs_c (e k)
      obs_a := sim.obs_a
      C := Empty.elim, A := Empty.elim, Q := Empty.elim
      init_sim := fun k hk => ⟨a k, by subst hk; exact hI, rfl⟩
      R_obs := fun k x hx => by subst hx; exact sim.R_obs _ _ (hR k)
      step_seg := fun k k' x hx hk => by
        subst hx; subst hk
        obtain ⟨m, g, hs⟩ := hT k
        exact ⟨a (k + 1), m, g, rfl, hs, fun i => i.elim, fun i => i.elim⟩
      wf_reflect := fun i => i.elim }
  obtain ⟨ea, hs, f, hx, hR', _⟩ := line.refines (fun k => k)
    ⟨rfl, always_action_iff.mpr fun _ => rfl⟩
  refine ⟨ea, hs, f, hx, fun k => ?_⟩
  have h' : ea (f k) = a k := hR' k
  rw [h']; exact hR k

/-- The same simulation for `[next]` (concrete stuttering allowed): a concrete stutter is
    matched by an abstract stutter. -/
def BackObsSim.withStutter {σ : Type u} {τ : Type v} {O : Type w} (sim : BackObsSim σ τ O) :
    BackObsSim σ τ O where
  concrete := { init := sim.concrete.init, next := fun s s' => sim.concrete.next s s' ∨ s = s' }
  abstract := sim.abstract
  R := sim.R
  obs_c := sim.obs_c
  obs_a := sim.obs_a
  cinv := sim.cinv
  cinv_init := sim.cinv_init
  cinv_next := fun s s' hc hn => by
    rcases hn with hn | rfl
    · exact sim.cinv_next _ _ hc hn
    · exact hc
  init_back := sim.init_back
  R_obs := sim.R_obs
  step_back := fun s s' a' hc hr hn => by
    rcases hn with hn | rfl
    · exact sim.step_back _ _ _ hc hr hn
    · exact ⟨a', 1, _, hr, Seg.single (Or.inr rfl)⟩
  total := sim.total

/-- `refines` for TLA behaviors `Init ∧ □[Next]`. -/
theorem BackObsSim.refines_stutter {σ : Type u} {τ : Type v} {O : Type w}
    (sim : BackObsSim σ τ O) (fin : sim.ImageFinite) (e : exec σ)
    (he : sim.concrete.safety_stutter e) :
    ∃ ea, sim.abstract.safety_stutter ea ∧
      ∃ f, StutterExpands f (fun n => sim.obs_a (ea n)) (fun k => sim.obs_c (e k)) ∧
        ∀ k, sim.R (e k) (ea (f k)) :=
  sim.withStutter.refines fin e he

/-- A `Star` of internal steps or one visible step between internal steps (`VPath`) is an
    observed segment. Lets semantic proofs state `step_back` with `VPath`. -/
theorem VPath.toSeg {τ : Type v} {O : Type w} {next : action τ} {obs : τ → O} {a c : τ}
    (h : VPath next obs a c) : ∃ m g, Seg next obs a c m g := by
  rcases h with hi | ⟨b, b', h1, hv, h2⟩
  · exact Seg.of_internal hi
  · obtain ⟨m, g, hs, _⟩ := Seg.of_visible h1 hv h2
    exact ⟨m, g, hs⟩

/-! ### Forward then backward -/

/-- **Forward-backward soundness.** A forward simulation from σ to an intermediate μ,
    followed by an image-finite backward simulation from μ to τ (sharing the observation on
    μ), refines σ into τ. The intermediate behavior may stutter. -/
theorem refines_fwd_bwd {σ : Type u} {μ : Type y} {τ : Type v} {O : Type w}
    (fw : ObsSim σ μ O) (bw : BackObsSim μ τ O)
    (hinit : ∀ x, fw.abstract.init x → bw.concrete.init x)
    (hnext : ∀ x x', fw.abstract.next x x' → bw.concrete.next x x')
    (hobs : ∀ x, bw.obs_c x = fw.obs_a x)
    (fin : bw.ImageFinite) (e : exec σ) (he : fw.concrete.safety e) :
    ∃ ea, bw.abstract.safety_stutter ea ∧
      ∃ f, StutterExpands f (fun n => bw.obs_a (ea n)) (fun k => fw.obs_c (e k)) ∧
        ∀ k, ∃ x, fw.R (e k) x ∧ bw.R x (ea (f k)) := by
  obtain ⟨em, ⟨hmi, hmstep⟩, f₁, hx₁, hR₁⟩ := fw.refines e he
  have hsm : bw.concrete.safety_stutter em := by
    refine ⟨hinit _ hmi, always_action_iff.mpr fun k => ?_⟩
    rcases always_action_iff.mp hmstep k with h | h
    · exact Or.inl (hnext _ _ h)
    · exact Or.inr h
  obtain ⟨ea, hsa, f₂, hx₂, hR₂⟩ := bw.refines_stutter fin em hsm
  have hx₂' : StutterExpands f₂ (fun n => bw.obs_a (ea n)) (fun n => fw.obs_a (em n)) := by
    simpa [hobs] using hx₂
  exact ⟨ea, hsa, fun k => f₂ (f₁ k), hx₁.trans hx₂', fun k => ⟨em (f₁ k), hR₁ k, hR₂ _⟩⟩

/-! ### Certificate format and checker -/

/-- Executable side for safety certificates: `CertOracle` without the fairness fields.
    Every field is proved; what stays trusted is that the specs render the sources. -/
structure SafeOracle (σ : Type u) (τ : Type v) (O : Type w) where
  concrete : Spec σ
  abstract : Spec τ
  obs_c : σ → O
  obs_a : τ → O
  inits : List σ
  inits_complete : ∀ s, concrete.init s → s ∈ inits
  succ : σ → List σ
  succ_complete : ∀ s s', concrete.next s s' → s' ∈ succ s
  initB : τ → Bool
  initB_sound : ∀ a, initB a = true → abstract.init a
  nextB : τ → τ → Bool
  nextB_sound : ∀ a b, nextB a b = true → abstract.next a b

/-- Every forward-certificate oracle (Spock's included) serves backward certificates. -/
def CertOracle.toSafe {σ : Type u} {τ : Type v} {O : Type w} {ι : Type x}
    (o : CertOracle σ τ O ι) : SafeOracle σ τ O where
  concrete := o.concrete
  abstract := o.abstract
  obs_c := o.obs_c
  obs_a := o.obs_a
  inits := o.inits
  inits_complete := o.inits_complete
  succ := o.succ
  succ_complete := o.succ_complete
  initB := o.initB
  initB_sound := o.initB_sound
  nextB := o.nextB
  nextB_sound := o.nextB_sound

/-- A backward certificate: the concrete reachability graph with nodes `0 … size-1`, each
    node `n` carrying its concrete state `st n` and its full list of abstract images
    `imgs n`. Edges are addressed as in `Cert`: `ini k` is the node of the `k`-th initial
    state, `tgt n k` the node of the `k`-th successor of `st n`. For that edge and the
    `j`-th image `a'` of its target, `back n k j` is an abstract segment `[a, …, a']` whose
    first state `a` is an image of `n`. `node` is an untrusted lookup from states to
    nodes; the checker verifies `node (st n) = n`, which makes `st` injective, so the
    images of a state are exactly the images of its one node. -/
structure BCert (σ : Type u) (τ : Type v) where
  size : Nat
  st : Nat → σ
  imgs : Nat → List τ
  ini : Nat → Nat
  tgt : Nat → Nat → Nat
  back : Nat → Nat → Nat → List τ
  node : σ → Nat

variable {σ : Type u} {τ : Type v} {O : Type w} [DecidableEq σ] [DecidableEq τ] [DecidableEq O]

/-- The relation a backward certificate denotes. -/
def BCert.R (c : BCert σ τ) (s : σ) (a : τ) : Prop :=
  ∃ n, n < c.size ∧ c.st n = s ∧ a ∈ c.imgs n

/-- The `j`-th image `a'` of the target of edge `(n, k)` has a segment from an image of
    `n`. -/
def SafeOracle.checkBack (o : SafeOracle σ τ O) (c : BCert σ τ) (n k j : Nat) (a' : τ) :
    Bool :=
  let L := c.back n k j
  decide (L.headD a' ∈ c.imgs n) &&
  segCheck o.nextB (fun x y => decide (x = y)) (fun x y => decide (o.obs_a x = o.obs_a y))
    (L.headD a') a' L

/-- Edge check: `s'` is the `k`-th successor of `st n`, and every image of its node is
    reached backward. -/
def SafeOracle.checkBTrans (o : SafeOracle σ τ O) (c : BCert σ τ) (n k : Nat) (s' : σ) :
    Bool :=
  decide (c.tgt n k < c.size) && decide (c.st (c.tgt n k) = s') &&
  allIdx (o.checkBack c n k) (c.imgs (c.tgt n k)) 0

def SafeOracle.checkBNode (o : SafeOracle σ τ O) (c : BCert σ τ) (n : Nat) : Bool :=
  decide (c.node (c.st n) = n) && !(c.imgs n).isEmpty &&
  (c.imgs n).all (fun a => decide (o.obs_c (c.st n) = o.obs_a a)) &&
  allIdx (o.checkBTrans c n) (o.succ (c.st n)) 0

/-- Initial-state check: `s` is the `k`-th initial state and all its images are initial. -/
def SafeOracle.checkBInit (o : SafeOracle σ τ O) (c : BCert σ τ) (k : Nat) (s : σ) : Bool :=
  decide (c.ini k < c.size) && decide (c.st (c.ini k) = s) && (c.imgs (c.ini k)).all o.initB

def SafeOracle.checkB (o : SafeOracle σ τ O) (c : BCert σ τ) : Bool :=
  allIdx (o.checkBInit c) o.inits 0 && (List.range c.size).all (o.checkBNode c)

section
variable {o : SafeOracle σ τ O} {c : BCert σ τ}

theorem SafeOracle.checkB_node (h : o.checkB c = true) {n : Nat} (hn : n < c.size) :
    o.checkBNode c n = true := by
  simp only [SafeOracle.checkB, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  exact h.2 n hn

theorem SafeOracle.checkB_inj (h : o.checkB c = true) {n n' : Nat} (hn : n < c.size)
    (hn' : n' < c.size) (he : c.st n = c.st n') : n = n' := by
  have h1 := o.checkB_node h hn
  have h2 := o.checkB_node h hn'
  simp only [SafeOracle.checkBNode, Bool.and_eq_true, decide_eq_true_eq] at h1 h2
  rw [← h1.1.1.1, ← h2.1.1.1, he]

theorem SafeOracle.checkB_init (h : o.checkB c = true) {s : σ} (hs : o.concrete.init s) :
    ∃ n, n < c.size ∧ c.st n = s ∧ ∀ a, a ∈ c.imgs n → o.initB a = true := by
  simp only [SafeOracle.checkB, Bool.and_eq_true] at h
  obtain ⟨k, hk⟩ := allIdx_mem h.1 s (o.inits_complete s hs)
  simp only [SafeOracle.checkBInit, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hk
  exact ⟨c.ini k, hk.1.1, hk.1.2, hk.2⟩

/-- The certified states: those carried by some node. -/
def BCert.Reach (c : BCert σ τ) (s : σ) : Prop := ∃ n, n < c.size ∧ c.st n = s

/-- A passing check is a `BackObsSim` with `R := c.R` and `cinv := c.Reach`. -/
def SafeOracle.toBackSim (o : SafeOracle σ τ O) (c : BCert σ τ) (h : o.checkB c = true) :
    BackObsSim σ τ O where
  concrete := o.concrete
  abstract := o.abstract
  R := c.R
  obs_c := o.obs_c
  obs_a := o.obs_a
  cinv := c.Reach
  cinv_init := fun s hs => by
    obtain ⟨n, hn, hst, _⟩ := o.checkB_init h hs
    exact ⟨n, hn, hst⟩
  cinv_next := fun s s' hc hx => by
    obtain ⟨n, hn, rfl⟩ := hc
    have hnode := o.checkB_node h hn
    simp only [SafeOracle.checkBNode, Bool.and_eq_true] at hnode
    obtain ⟨k, ht⟩ := allIdx_mem hnode.2 s' (o.succ_complete _ s' hx)
    simp only [SafeOracle.checkBTrans, Bool.and_eq_true, decide_eq_true_eq] at ht
    exact ⟨c.tgt n k, ht.1.1, ht.1.2⟩
  init_back := fun s a hs hr => by
    obtain ⟨n, hn, hst, hi⟩ := o.checkB_init h hs
    obtain ⟨n', hn', hst', ha⟩ := hr
    have := o.checkB_inj h hn hn' (by rw [hst, hst'])
    subst this
    exact o.initB_sound _ (hi a ha)
  R_obs := fun s a hr => by
    obtain ⟨n, hn, rfl, ha⟩ := hr
    have := o.checkB_node h hn
    simp only [SafeOracle.checkBNode, Bool.and_eq_true, List.all_eq_true,
      decide_eq_true_eq] at this
    exact this.1.2 a ha
  step_back := fun s s' a' hc hr hx => by
    obtain ⟨n, hn, rfl⟩ := hc
    obtain ⟨n', hn', hst', ha'⟩ := hr
    have hnode := o.checkB_node h hn
    simp only [SafeOracle.checkBNode, Bool.and_eq_true] at hnode
    obtain ⟨k, ht⟩ := allIdx_mem hnode.2 s' (o.succ_complete _ s' hx)
    simp only [SafeOracle.checkBTrans, Bool.and_eq_true, decide_eq_true_eq] at ht
    obtain ⟨⟨hlt, hst⟩, hback⟩ := ht
    have := o.checkB_inj h hn' hlt (by rw [hst', hst])
    subst this
    obtain ⟨j, hj⟩ := allIdx_mem hback a' ha'
    simp only [SafeOracle.checkBack, Bool.and_eq_true, decide_eq_true_eq] at hj
    exact ⟨_, _, _, ⟨n, hn, rfl, hj.1⟩,
      segCheck_sound o.nextB_sound (fun a b h => by simpa using h) (fun a b => by simp) hj.2⟩
  total := fun s hc => by
    obtain ⟨n, hn, rfl⟩ := hc
    have := o.checkB_node h hn
    simp only [SafeOracle.checkBNode, Bool.and_eq_true, Bool.not_eq_true',
      List.isEmpty_eq_false_iff] at this
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ this.1.1.2
    exact ⟨a, n, hn, rfl, ha⟩

/-- Certificates are image-finite: a certified state's images are its node's list. -/
theorem SafeOracle.toBackSim_fin (h : o.checkB c = true) : (o.toBackSim c h).ImageFinite := by
  intro s _
  refine ⟨c.imgs (c.node s), fun a hr => ?_⟩
  obtain ⟨n, hn, rfl, ha⟩ := hr
  have := o.checkB_node h hn
  simp only [SafeOracle.checkBNode, Bool.and_eq_true, decide_eq_true_eq] at this
  rw [this.1.1.1]; exact ha

end

/-- **Backward-certificate soundness** for TLA behaviors (`Init ∧ □[Next]_vars`): a passing
    check makes every concrete behavior's observations, up to stuttering, those of an
    abstract behavior, related by the certificate at the matched points. -/
theorem SafeOracle.refinesB (o : SafeOracle σ τ O) (c : BCert σ τ) (h : o.checkB c = true)
    (e : exec σ) (he : o.concrete.safety_stutter e) :
    ∃ ea, o.abstract.safety_stutter ea ∧
      ∃ f, StutterExpands f (fun n => o.obs_a (ea n)) (fun k => o.obs_c (e k)) ∧
        ∀ k, c.R (e k) (ea (f k)) :=
  (o.toBackSim c h).refines_stutter (o.toBackSim_fin h) e he

/-! ### Example: prophecy

The concrete spec outputs a bit only when it acts (`none → some b`); the abstract spec
commits to the bit at initialization (`(false, b) → (true, b)`). Observations: the output
so far. No forward simulation with these observations exists (`prophecy_no_forward`): the
abstract initial state must already fix `b`. The backward certificate relates `none` to
both undecided abstract states. -/

def pcSpec : Spec (Option Bool) where
  init := fun s => s = none
  next := fun s s' => s = none ∧ s' ≠ none

def paSpec : Spec (Bool × Bool) where
  init := fun a => a.1 = false
  next := fun a a' => a.1 = false ∧ a' = (true, a.2)

def paObs (a : Bool × Bool) : Option Bool := if a.1 then some a.2 else none

def prophOracle : SafeOracle (Option Bool) (Bool × Bool) (Option Bool) where
  concrete := pcSpec
  abstract := paSpec
  obs_c := id
  obs_a := paObs
  inits := [none]
  inits_complete := fun s hs => by subst hs; simp
  succ := fun s => if s = none then [some false, some true] else []
  succ_complete := fun s s' ⟨hs, hs'⟩ => by
    subst hs
    match s' with
    | none => exact absurd rfl hs'
    | some b => cases b <;> simp
  initB := fun a => !a.1
  initB_sound := fun a h => by simpa [paSpec] using h
  nextB := fun a a' => !a.1 && decide (a' = (true, a.2))
  nextB_sound := fun a a' h => by
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
    exact h

/-- Node 0: `none`, images `(false, false)`, `(false, true)`; nodes 1, 2: `some false`,
    `some true`, one image each. -/
def prophCert : BCert (Option Bool) (Bool × Bool) where
  size := 3
  st := fun n => if n = 0 then none else if n = 1 then some false else some true
  imgs := fun n => if n = 0 then [(false, false), (false, true)]
    else if n = 1 then [(true, false)] else [(true, true)]
  ini := fun _ => 0
  tgt := fun _ k => k + 1
  back := fun _ k _ => if k = 0 then [(false, false), (true, false)]
    else [(false, true), (true, true)]
  node := fun s => match s with
    | none => 0
    | some false => 1
    | some true => 2

theorem proph_check : prophOracle.checkB prophCert = true := by decide

/-- Seeded wrong certificates are rejected: `none` missing the image `(false, true)` (the
    edge to `some true` has no backward predecessor), and an image that is not initial. -/
theorem proph_reject_missing :
    prophOracle.checkB { prophCert with
      imgs := fun n => if n = 0 then [(false, false)]
        else if n = 1 then [(true, false)] else [(true, true)] } = false := by decide

theorem proph_reject_noninit :
    prophOracle.checkB { prophCert with
      imgs := fun n => if n = 0 then [(false, false), (false, true), (true, true)]
        else if n = 1 then [(true, false)] else [(true, true)] } = false := by decide

theorem proph_refines (e : exec (Option Bool)) (he : pcSpec.safety_stutter e) :
    ∃ ea, paSpec.safety_stutter ea ∧
      ∃ f, StutterExpands f (fun n => paObs (ea n)) (fun k => e k) :=
  let ⟨ea, hs, f, hx, _⟩ := prophOracle.refinesB prophCert proph_check e he
  ⟨ea, hs, f, hx⟩

/-- Along a `paSpec` segment from `(false, b)`, the bit stays `b`. -/
theorem paSpec_seg_bit {b : Bool} {a' : Bool × Bool} {m : Nat} {g : Nat → Bool × Bool}
    (hs : Seg paSpec.next paObs (false, b) a' m g) : a'.2 = b := by
  obtain ⟨_, h0, hm, hst, _⟩ := hs
  have : ∀ j, j ≤ m → (g j).2 = b := by
    intro j hj
    induction j with
    | zero => rw [h0]
    | succ j ih =>
      rcases hst j (by omega) with ⟨_, h⟩ | h
      · rw [h]; exact ih (by omega)
      · rw [← h]; exact ih (by omega)
  rw [← hm]; exact this m (Nat.le_refl _)

/-- Forward simulations are incomplete: no `FairObsSim` (with any fairness index) relates
    `pcSpec` to `paSpec` with these observations. -/
theorem prophecy_no_forward {ι : Type x} (sim : FairObsSim (Option Bool) (Bool × Bool)
      (Option Bool) ι)
    (hc : sim.concrete = pcSpec) (ha : sim.abstract = paSpec)
    (hoc : sim.obs_c = id) (hoa : sim.obs_a = paObs) : False := by
  obtain ⟨a, hai, hr⟩ := sim.init_sim none (by rw [hc]; rfl)
  rw [ha] at hai
  obtain ⟨d, b⟩ := a
  simp only [paSpec] at hai
  subst hai
  obtain ⟨a', m, g, hr', hs, _⟩ :=
    sim.step_seg none (some (!b)) (false, b) hr (by rw [hc]; exact ⟨rfl, by simp⟩)
  rw [ha, hoa] at hs
  have hb := paSpec_seg_bit hs
  have ho := sim.R_obs _ _ hr'
  rw [hoc, hoa] at ho
  obtain ⟨d', b'⟩ := a'
  simp only at hb
  subst hb
  cases d' <;> cases b' <;> simp [paObs] at ho

end LeslieSim
