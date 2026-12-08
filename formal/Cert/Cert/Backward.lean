import Cert.Cert
/-
Backward simulations with observations, and a certificate format and checker for them.
Std only, Lean 4.36.

A forward simulation must pick the abstract successor when the concrete step happens; a
backward simulation picks the abstract predecessor, so it can relate a concrete state to
*all* abstract states whose future is still open (prophecy). Soundness needs every concrete
state to have finitely many images (`back_koenig`, Sim.lean); the certificate below lists
each node's images, so it is image-finite by construction.

Contents:
- `BackObsSim`: a backward simulation with observations and observed segments; `refines`
  and `refines_stutter` give the conclusion of `FairObsSim.refines` without fairness.
- `refines_fwd_bwd`: a forward `ObsSim` (history) followed by a `BackObsSim` (prophecy),
  the shape the completeness theorem in `Complete.lean` produces.
- `SafeOracle`, `BCert`, `SafeOracle.checkB`, `SafeOracle.refinesB`: the certificate
  format, the Boolean checker, and its soundness theorem. A certificate is a graph whose
  nodes carry a concrete state and a list of abstract images; it denotes a forward
  simulation into the graph and a backward one out of it, so it covers history and
  prophecy, and `Cert`'s safety part is the case of one image per node.
- Examples checked by `decide`: prophecy alone, history and prophecy together, and seeded
  wrong certificates rejected; `prophecy_no_forward`.
-/

namespace LeslieSim

universe u v w x y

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
  cinv : σ → Prop := fun _ => True
  cinv_init : ∀ s, concrete.init s → cinv s := by intros; trivial
  cinv_next : ∀ s s', cinv s → concrete.next s s' → cinv s' := by intros; trivial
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

/-! ### Forward then backward -/

/-- The same forward simulation for `[next]`: a concrete stutter is matched by none. -/
def ObsSim.withStutter {σ : Type u} {τ : Type v} {O : Type w} (sim : ObsSim σ τ O) :
    ObsSim σ τ O where
  concrete := { init := sim.concrete.init, next := fun s s' => sim.concrete.next s s' ∨ s = s' }
  abstract := sim.abstract
  R := sim.R
  obs_c := sim.obs_c
  obs_a := sim.obs_a
  init_sim := sim.init_sim
  R_obs := sim.R_obs
  step_sim := fun s s' a hr hn => by
    rcases hn with hn | rfl
    · exact sim.step_sim _ _ _ hr hn
    · exact ⟨a, Or.inl Star.refl, hr⟩

/-- **Forward-backward soundness.** A forward simulation from σ to an intermediate μ
    (history), followed by an image-finite backward simulation from μ to τ (prophecy),
    sharing the observation on μ, refines σ into τ, for TLA behaviors `Init ∧ □[Next]`. -/
theorem refines_fwd_bwd {σ : Type u} {μ : Type y} {τ : Type v} {O : Type w}
    (fw : ObsSim σ μ O) (bw : BackObsSim μ τ O)
    (hinit : ∀ x, fw.abstract.init x → bw.concrete.init x)
    (hnext : ∀ x x', fw.abstract.next x x' → bw.concrete.next x x')
    (hobs : ∀ x, bw.obs_c x = fw.obs_a x)
    (fin : bw.ImageFinite) (e : exec σ) (he : fw.concrete.safety_stutter e) :
    ∃ ea, bw.abstract.safety_stutter ea ∧
      ∃ f, StutterExpands f (fun n => bw.obs_a (ea n)) (fun k => fw.obs_c (e k)) ∧
        ∀ k, ∃ x, fw.R (e k) x ∧ bw.R x (ea (f k)) := by
  obtain ⟨em, ⟨hmi, hmstep⟩, f₁, hx₁, hR₁⟩ := fw.withStutter.refines e he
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

/-- Executable side for safety certificates: the fields of `CertOracle` without fairness.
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

/-- A forward-backward certificate: a graph whose nodes `0 … size-1` each carry a concrete
    state `st n` and a nonempty list of abstract images `imgs n`. Several nodes may carry
    the same state (history, as in `Cert`); a node may carry several images (prophecy).
    `ini k` is the node of the `k`-th initial state, `tgt n k` the node of the `k`-th
    successor of `st n`. For that edge and the `j`-th image `a'` of its target,
    `back n k j` is an abstract segment `[a, …, a']` whose first state `a` is an image of
    `n`. A `Cert` is the special case of one image per node, `back n k 0 = seg n k`. -/
structure BCert (σ : Type u) (τ : Type v) where
  size : Nat
  st : Nat → σ
  imgs : Nat → List τ
  ini : Nat → Nat
  tgt : Nat → Nat → Nat
  back : Nat → Nat → Nat → List τ

variable {σ : Type u} {τ : Type v} {O : Type w} [DecidableEq σ] [DecidableEq τ] [DecidableEq O]

/-- The relation a certificate denotes, from concrete to abstract states. -/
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

/-- Edge check: `s'` is the `k`-th successor of `st n`, and every image of its target node
    is reached backward. -/
def SafeOracle.checkBTrans (o : SafeOracle σ τ O) (c : BCert σ τ) (n k : Nat) (s' : σ) :
    Bool :=
  decide (c.tgt n k < c.size) && decide (c.st (c.tgt n k) = s') &&
  allIdx (o.checkBack c n k) (c.imgs (c.tgt n k)) 0

def SafeOracle.checkBNode (o : SafeOracle σ τ O) (c : BCert σ τ) (n : Nat) : Bool :=
  !(c.imgs n).isEmpty &&
  (c.imgs n).all (fun a => decide (o.obs_c (c.st n) = o.obs_a a)) &&
  allIdx (o.checkBTrans c n) (o.succ (c.st n)) 0

/-- Initial-state check: `s` is the `k`-th initial state and all its node's images are
    initial. -/
def SafeOracle.checkBInit (o : SafeOracle σ τ O) (c : BCert σ τ) (k : Nat) (s : σ) : Bool :=
  decide (c.ini k < c.size) && decide (c.st (c.ini k) = s) && (c.imgs (c.ini k)).all o.initB

def SafeOracle.checkB (o : SafeOracle σ τ O) (c : BCert σ τ) : Bool :=
  allIdx (o.checkBInit c) o.inits 0 && (List.range c.size).all (o.checkBNode c)

/-- Nodes `lo … lo+len-1` pass; lets a large certificate be checked in chunks. -/
def SafeOracle.checkBRange (o : SafeOracle σ τ O) (c : BCert σ τ) (lo len : Nat) : Bool :=
  (List.range len).all (fun d => o.checkBNode c (lo + d))

section
variable {o : SafeOracle σ τ O} {c : BCert σ τ}

theorem SafeOracle.checkBRange_sound {lo len : Nat} (h : o.checkBRange c lo len = true)
    {n : Nat} (h1 : lo ≤ n) (h2 : n < lo + len) : o.checkBNode c n = true := by
  simp only [SafeOracle.checkBRange, List.all_eq_true, List.mem_range] at h
  have := h (n - lo) (by omega)
  rwa [show lo + (n - lo) = n by omega] at this

theorem SafeOracle.checkB_intro (hi : allIdx (o.checkBInit c) o.inits 0 = true)
    (hn : ∀ n, n < c.size → o.checkBNode c n = true) : o.checkB c = true := by
  simp only [SafeOracle.checkB, Bool.and_eq_true, List.all_eq_true, List.mem_range]
  exact ⟨hi, hn⟩

theorem SafeOracle.checkB_node (h : o.checkB c = true) {n : Nat} (hn : n < c.size) :
    o.checkBNode c n = true := by
  simp only [SafeOracle.checkB, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  exact h.2 n hn

theorem SafeOracle.checkB_init (h : o.checkB c = true) {s : σ} (hs : o.concrete.init s) :
    ∃ n, n < c.size ∧ c.st n = s ∧ (c.imgs n).all o.initB = true := by
  simp only [SafeOracle.checkB, Bool.and_eq_true] at h
  obtain ⟨k, hk⟩ := allIdx_mem h.1 s (o.inits_complete s hs)
  simp only [SafeOracle.checkBInit, Bool.and_eq_true, decide_eq_true_eq] at hk
  exact ⟨c.ini k, hk.1.1, hk.1.2, hk.2⟩

theorem SafeOracle.checkB_trans (h : o.checkB c = true) {n : Nat} {s' : σ} (hn : n < c.size)
    (hx : o.concrete.next (c.st n) s') : ∃ k, o.checkBTrans c n k s' = true := by
  have := o.checkB_node h hn
  simp only [SafeOracle.checkBNode, Bool.and_eq_true] at this
  exact allIdx_mem this.2 s' (o.succ_complete _ s' hx)

/-- The certificate's graph as a spec on node numbers (the intermediate of
    `refines_fwd_bwd`). -/
def BCert.graph (o : SafeOracle σ τ O) (c : BCert σ τ) : Spec Nat where
  init := fun n => n < c.size ∧ (c.imgs n).all o.initB = true
  next := fun n n' => n < c.size ∧ ∃ k s', o.checkBTrans c n k s' = true ∧ n' = c.tgt n k

/-- Forward half: a concrete state is related to every node carrying it. -/
def SafeOracle.toFwd (o : SafeOracle σ τ O) (c : BCert σ τ) (h : o.checkB c = true) :
    ObsSim σ Nat O where
  concrete := o.concrete
  abstract := c.graph o
  R := fun s n => n < c.size ∧ c.st n = s
  obs_c := o.obs_c
  obs_a := fun n => o.obs_c (c.st n)
  init_sim := fun s hs => by
    obtain ⟨n, hn, hst, hi⟩ := o.checkB_init h hs
    exact ⟨n, ⟨hn, hi⟩, hn, hst⟩
  R_obs := fun s n ⟨_, hst⟩ => by rw [hst]
  step_sim := fun s s' n ⟨hn, hst⟩ hx => by
    subst hst
    obtain ⟨k, ht⟩ := o.checkB_trans h hn hx
    have ht' := ht
    simp only [SafeOracle.checkBTrans, Bool.and_eq_true, decide_eq_true_eq] at ht'
    exact ⟨c.tgt n k, Or.inr ⟨n, c.tgt n k, Star.refl, ⟨hn, k, s', ht, rfl⟩, Star.refl⟩,
      ht'.1.1, ht'.1.2⟩

/-- Backward half: a node is related to each of its images. -/
def SafeOracle.toBwd (o : SafeOracle σ τ O) (c : BCert σ τ) (h : o.checkB c = true) :
    BackObsSim Nat τ O where
  concrete := c.graph o
  abstract := o.abstract
  R := fun n a => n < c.size ∧ a ∈ c.imgs n
  obs_c := fun n => o.obs_c (c.st n)
  obs_a := o.obs_a
  cinv := fun n => n < c.size
  cinv_init := fun n hn => hn.1
  cinv_next := fun n n' _ ⟨_, k, s', ht, he⟩ => by
    subst he
    simp only [SafeOracle.checkBTrans, Bool.and_eq_true, decide_eq_true_eq] at ht
    exact ht.1.1
  init_back := fun n a hi hr => by
    have := hi.2
    simp only [List.all_eq_true] at this
    exact o.initB_sound _ (this a hr.2)
  R_obs := fun n a ⟨hn, ha⟩ => by
    have := o.checkB_node h hn
    simp only [SafeOracle.checkBNode, Bool.and_eq_true, List.all_eq_true,
      decide_eq_true_eq] at this
    exact this.1.2 a ha
  step_back := fun n n' a' hn hr ⟨_, k, s', ht, he⟩ => by
    subst he
    simp only [SafeOracle.checkBTrans, Bool.and_eq_true, decide_eq_true_eq] at ht
    obtain ⟨j, hj⟩ := allIdx_mem ht.2 a' hr.2
    simp only [SafeOracle.checkBack, Bool.and_eq_true, decide_eq_true_eq] at hj
    exact ⟨_, _, _, ⟨hn, hj.1⟩,
      segCheck_sound o.nextB_sound (fun a b h => by simpa using h) (fun a b => by simp) hj.2⟩
  total := fun n hn => by
    have := o.checkB_node h hn
    simp only [SafeOracle.checkBNode, Bool.and_eq_true, Bool.not_eq_true',
      List.isEmpty_eq_false_iff] at this
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ this.1.1
    exact ⟨a, hn, ha⟩

theorem SafeOracle.toBwd_fin (h : o.checkB c = true) : (o.toBwd c h).ImageFinite :=
  fun n _ => ⟨c.imgs n, fun _ hr => hr.2⟩

end

/-- **Certificate soundness** for TLA behaviors (`Init ∧ □[Next]_vars`): a passing check
    makes every concrete behavior's observations, up to stuttering, those of an abstract
    behavior, related by the certificate at the matched points. -/
theorem SafeOracle.refinesB (o : SafeOracle σ τ O) (c : BCert σ τ) (h : o.checkB c = true)
    (e : exec σ) (he : o.concrete.safety_stutter e) :
    ∃ ea, o.abstract.safety_stutter ea ∧
      ∃ f, StutterExpands f (fun n => o.obs_a (ea n)) (fun k => o.obs_c (e k)) ∧
        ∀ k, c.R (e k) (ea (f k)) := by
  obtain ⟨ea, hs, f, hx, hR⟩ := refines_fwd_bwd (o.toFwd c h) (o.toBwd c h)
    (fun _ h => h) (fun _ _ h => h) (fun _ => rfl) (o.toBwd_fin h) e he
  refine ⟨ea, hs, f, hx, fun k => ?_⟩
  obtain ⟨n, ⟨hn, hst⟩, -, ha⟩ := hR k
  exact ⟨n, hn, hst, ha⟩

/-! ### Example 1: prophecy

The concrete spec outputs a bit only when it acts (`none → some b`); the abstract spec
commits to the bit at initialization (`(false, b) → (true, b)`). Observations: the output
so far. No forward simulation with these observations exists (`prophecy_no_forward`): the
abstract initial state must already fix `b`. The certificate relates `none` to both
undecided abstract states. -/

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

/-! ### Example 2: history and prophecy together

The concrete spec repeats Example 1: `none → some b → none → …`. The abstract spec commits
to each bit one round ahead, and its first undecided state differs from the later ones:
tag 0 (`I b`, initial, undecided), tag 1 (`O b`, output `b`), tag 2 (`J b`, undecided,
not initial), with `I b → O b`, `O b → J b'` for any `b'`, `J b → O b`. A forward
simulation fails as in Example 1. One node per concrete state fails too: the images of
`none` would have to be initial, and no step enters an initial state. The certificate
keeps two nodes for `none`: the first (images `I _`) and the later one (images `J _`). -/

def rcSpec : Spec (Option Bool) where
  init := fun s => s = none
  next := fun s s' => (s = none ∧ s' ≠ none) ∨ (s ≠ none ∧ s' = none)

def raSpec : Spec (Nat × Bool) where
  init := fun a => a.1 = 0
  next := fun a a' => (a.1 = 0 ∧ a' = (1, a.2)) ∨ (a.1 = 1 ∧ a'.1 = 2) ∨
    (a.1 = 2 ∧ a' = (1, a.2))

def raObs (a : Nat × Bool) : Option Bool := if a.1 = 1 then some a.2 else none

def rOracle : SafeOracle (Option Bool) (Nat × Bool) (Option Bool) where
  concrete := rcSpec
  abstract := raSpec
  obs_c := id
  obs_a := raObs
  inits := [none]
  inits_complete := fun s hs => by subst hs; simp
  succ := fun s => if s = none then [some false, some true] else [none]
  succ_complete := fun s s' hx => by
    rcases hx with ⟨rfl, hs'⟩ | ⟨hs, rfl⟩
    · match s' with
      | none => exact absurd rfl hs'
      | some b => cases b <;> simp
    · simp [hs]
  initB := fun a => decide (a.1 = 0)
  initB_sound := fun a h => by simpa [raSpec] using h
  nextB := fun a a' => decide ((a.1 = 0 ∧ a' = (1, a.2)) ∨ (a.1 = 1 ∧ a'.1 = 2) ∨
    (a.1 = 2 ∧ a' = (1, a.2)))
  nextB_sound := fun a a' h => by simpa [raSpec] using h

/-- Node 0: first `none` (`I false`, `I true`); 1, 2: `some false`, `some true`; 3: later
    `none` (`J false`, `J true`). -/
def rCert : BCert (Option Bool) (Nat × Bool) where
  size := 4
  st := fun n => if n = 1 then some false else if n = 2 then some true else none
  imgs := fun n => if n = 0 then [(0, false), (0, true)] else if n = 1 then [(1, false)]
    else if n = 2 then [(1, true)] else [(2, false), (2, true)]
  ini := fun _ => 0
  tgt := fun n k => if n = 1 ∨ n = 2 then 3 else k + 1
  back := fun n k j =>
    if n = 0 then [(0, k == 1), (1, k == 1)]
    else if n = 1 then [(1, false), (2, j == 1)]
    else if n = 2 then [(1, true), (2, j == 1)]
    else [(2, k == 1), (1, k == 1)]

theorem r_check : rOracle.checkB rCert = true := by decide

/-- The same graph with one node per state (node 3 merged into node 0) is rejected. -/
theorem r_reject_one_node_per_state :
    rOracle.checkB { rCert with
      size := 3
      tgt := fun n k => if n = 1 ∨ n = 2 then 0 else k + 1
      back := fun n k j =>
        if n = 0 then [(0, k == 1), (1, k == 1)]
        else if n = 1 then [(1, false), (0, j == 1)]
        else [(1, true), (0, j == 1)] } = false := by decide

theorem r_refines (e : exec (Option Bool)) (he : rcSpec.safety_stutter e) :
    ∃ ea, raSpec.safety_stutter ea ∧
      ∃ f, StutterExpands f (fun n => raObs (ea n)) (fun k => e k) :=
  let ⟨ea, hs, f, hx, _⟩ := rOracle.refinesB rCert r_check e he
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
