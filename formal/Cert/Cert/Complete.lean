import Cert.Backward
/-
Completeness of forward + backward simulation for finite abstract specs. Std only, Lean 4.36.

Setting: a concrete spec `C` with observation `oc`, an abstract spec `A` with observation
`oa`. `FinTraceIncl` says every finite concrete execution has an abstract chain with the
same observations, each concrete step matched by a `VPath` (internal abstract steps around
at most one visible step), the step shape of every simulation in this library.

- `fwd_bwd_complete`: under `FinTraceIncl`, a forward `ObsSim` from `C` into an
  intermediate spec and a backward `BackObsSim` from it into `A` exist. The intermediate
  state is `(o, S)`: the current observation and the set of abstract states that some
  abstract chain matching the concrete history can be in (`A` determinized along `C`'s
  histories). The backward half is image-finite when `A` has finitely many reachable
  states, so `refines_fwd_bwd` applies.
- `fin_trace_refines`: for such `A`, finite trace inclusion implies refinement of TLA
  behaviors; `fin_trace_of_refines` is the converse (any `A`); `refines_iff_fin_trace`
  combines them.

This follows the forward-backward completeness result of Lynch and Vaandrager (1995), over
states with observations and stuttering instead of action labels, and under a stronger
finiteness hypothesis (finitely many reachable abstract states, where they need finite
invisible nondeterminism). `prophecy_no_forward` (Backward.lean) shows the forward half
alone is incomplete; `rCert`'s example, that one node per state (backward alone) is too.
When `C` also has finitely many reachable states, the reachable part of the intermediate
is finite, and pairs (concrete state, set) can serve as the nodes of a `BCert`; generating
that certificate is not implemented.
-/

namespace LeslieSim

universe u v w

variable {σ : Type u} {τ : Type v} {O : Type w}

/-- Every finite concrete execution `c 0 … c N` has an abstract chain `a 0 … a N` starting
    initial, with the same observations, consecutive states joined by a `VPath`. -/
def FinTraceIncl (C : Spec σ) (A : Spec τ) (oc : σ → O) (oa : τ → O) : Prop :=
  ∀ (N : Nat) (c : Nat → σ), C.init (c 0) → (∀ j, j < N → C.next (c j) (c (j + 1))) →
    ∃ a : Nat → τ, A.init (a 0) ∧ (∀ j, j ≤ N → oa (a j) = oc (c j)) ∧
      (∀ j, j < N → VPath A.next oa (a j) (a (j + 1)))

/-- Reachable abstract states. -/
def Spec.Reach (A : Spec τ) (a : τ) : Prop := ∃ a0, A.init a0 ∧ Star A.next a0 a

theorem Star.of_istar {next : action τ} {obs : τ → O} {a c : τ}
    (h : Star (IStep next obs) a c) : Star next a c := by
  induction h with
  | refl => exact Star.refl
  | step hab _ ih => exact Star.step hab.1 ih

theorem VPath.star {next : action τ} {obs : τ → O} {a c : τ} (h : VPath next obs a c) :
    Star next a c := by
  rcases h with h | ⟨b, b', h1, hv, h2⟩
  · exact Star.of_istar h
  · exact Star.trans (Star.of_istar h1) (Star.step hv (Star.of_istar h2))

/-! ### The subset construction -/

section
variable (A : Spec τ) (oa : τ → O)

/-- Abstract initial states showing `o`. -/
def initSet (o : O) : τ → Prop := fun a => A.init a ∧ oa a = o

/-- States showing `o'` reached by a `VPath` from `S`. -/
def postSet (S : τ → Prop) (o' : O) : τ → Prop :=
  fun a' => ∃ a, S a ∧ VPath A.next oa a a' ∧ oa a' = o'

/-- The intermediate spec: a state is an observation and a nonempty set of abstract
    states; a step moves the set along `VPath`s and keeps it nonempty. -/
def subsetSpec : Spec (O × (τ → Prop)) where
  init := fun x => x.2 = initSet A oa x.1 ∧ ∃ a, x.2 a
  next := fun x x' => x'.2 = postSet A oa x.2 x'.1 ∧ ∃ a, x'.2 a

/-- The set reached along the first `N` steps of a concrete history `p`. -/
def histSet (oc : σ → O) (p : Nat → σ) : Nat → τ → Prop
  | 0 => initSet A oa (oc (p 0))
  | N + 1 => postSet A oa (histSet oc p N) (oc (p (N + 1)))

end

section
variable {A : Spec τ} {oa : τ → O} {oc : σ → O}

theorem histSet_congr {p q : Nat → σ} :
    ∀ N, (∀ j, j ≤ N → p j = q j) → histSet A oa oc p N = histSet A oa oc q N
  | 0, h => by simp only [histSet, h 0 (Nat.le_refl 0)]
  | N + 1, h => by
    simp only [histSet, h (N + 1) (Nat.le_refl _),
      histSet_congr N (fun j hj => h j (by omega))]

theorem histSet_zero {p : Nat → σ} : histSet A oa oc p 0 = initSet A oa (oc (p 0)) := by
  simp [histSet]

theorem histSet_succ {p : Nat → σ} {N : Nat} :
    histSet A oa oc p (N + 1) = postSet A oa (histSet A oa oc p N) (oc (p (N + 1))) := by
  simp [histSet]

/-- An abstract chain matching history `p` stays inside the history sets. -/
theorem chain_mem {p : Nat → σ} {a : Nat → τ} (N : Nat) (h0 : A.init (a 0))
    (ho : ∀ j, j ≤ N → oa (a j) = oc (p j))
    (hv : ∀ j, j < N → VPath A.next oa (a j) (a (j + 1))) :
    ∀ j, j ≤ N → histSet A oa oc p j (a j)
  | 0, _ => by rw [histSet_zero]; exact ⟨h0, ho 0 (Nat.zero_le _)⟩
  | j + 1, hj => by
    rw [histSet_succ]
    exact ⟨a j, chain_mem N h0 ho hv j (by omega), hv j (by omega), ho (j + 1) hj⟩

end

/-- A finite concrete execution `p 0 … p N`. -/
def Spec.Hist (C : Spec σ) (p : Nat → σ) (N : Nat) : Prop :=
  C.init (p 0) ∧ ∀ j, j < N → C.next (p j) (p (j + 1))

/-- Extend history `p 0 … p N` by `s'`. -/
def snoc (p : Nat → σ) (N : Nat) (s' : σ) : Nat → σ := fun j => if j ≤ N then p j else s'

section
variable {C : Spec σ} {A : Spec τ} {oc : σ → O} {oa : τ → O}

theorem Spec.Hist.snoc {p : Nat → σ} {N : Nat} {s' : σ} (h : C.Hist p N)
    (hx : C.next (p N) s') : C.Hist (snoc p N s') (N + 1) := by
  refine ⟨by simpa [LeslieSim.snoc] using h.1, fun j hj => ?_⟩
  by_cases hjN : j < N
  · simpa [LeslieSim.snoc, show j ≤ N by omega, show j + 1 ≤ N by omega] using h.2 j hjN
  · have : j = N := by omega
    subst this
    simpa [LeslieSim.snoc, Nat.not_succ_le_self] using hx

/-- Under trace inclusion every history set is nonempty. -/
theorem histSet_nonempty (hincl : FinTraceIncl C A oc oa) {p : Nat → σ} {N : Nat}
    (h : C.Hist p N) : ∃ a, histSet A oa oc p N a := by
  obtain ⟨a, h0, ho, hv⟩ := hincl N p h.1 h.2
  exact ⟨a N, chain_mem N h0 ho hv N (Nat.le_refl _)⟩

/-- The forward half: a concrete state is related to `(its observation, the set of some
    history ending in it)`. -/
def fwdSim (hincl : FinTraceIncl C A oc oa) : ObsSim σ (O × (τ → Prop)) O where
  concrete := C
  abstract := subsetSpec A oa
  R := fun s x => ∃ p N, C.Hist p N ∧ p N = s ∧ x = (oc s, histSet A oa oc p N)
  obs_c := oc
  obs_a := Prod.fst
  init_sim := fun s hs => by
    have hh : C.Hist (fun _ => s) 0 := ⟨hs, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    exact ⟨(oc s, histSet A oa oc (fun _ => s) 0), ⟨rfl, histSet_nonempty hincl hh⟩,
      fun _ => s, 0, hh, rfl, rfl⟩
  R_obs := fun s x hr => by
    obtain ⟨_, _, _, _, rfl⟩ := hr; rfl
  step_sim := fun s s' x hr hx => by
    obtain ⟨p, N, hh, rfl, rfl⟩ := hr
    let q := snoc p N s'
    have hq : C.Hist q (N + 1) := hh.snoc hx
    have hqN : histSet A oa oc q N = histSet A oa oc p N :=
      histSet_congr N (fun j hj => by simp [q, LeslieSim.snoc, hj])
    have hq1 : q (N + 1) = s' := by simp [q, LeslieSim.snoc, Nat.not_succ_le_self]
    have hset : histSet A oa oc q (N + 1) = postSet A oa (histSet A oa oc p N) (oc s') := by
      rw [histSet_succ, hqN, hq1]
    refine ⟨(oc s', histSet A oa oc q (N + 1)), Or.inr ⟨_, _, Star.refl, ⟨hset, ?_⟩, Star.refl⟩,
      q, N + 1, hq, hq1, rfl⟩
    exact histSet_nonempty hincl hq

/-- The backward half: an intermediate state is related to each member of its set. -/
def bwdSim : BackObsSim (O × (τ → Prop)) τ O where
  concrete := subsetSpec A oa
  abstract := A
  R := fun x a => x.2 a ∧ oa a = x.1
  obs_c := Prod.fst
  obs_a := oa
  cinv := fun x => (∃ a, x.2 a) ∧ ∀ a, x.2 a → oa a = x.1 ∧ A.Reach a
  cinv_init := fun x ⟨hS, hne⟩ => ⟨hne, fun a ha => by
    rw [hS] at ha; exact ⟨ha.2, a, ha.1, Star.refl⟩⟩
  cinv_next := fun x x' ⟨_, hinv⟩ ⟨hS, hne⟩ => ⟨hne, fun a' ha' => by
    rw [hS] at ha'
    obtain ⟨a, ha, hv, ho⟩ := ha'
    obtain ⟨a0, hi, hs⟩ := (hinv a ha).2
    exact ⟨ho, a0, hi, Star.trans hs hv.star⟩⟩
  init_back := fun x a ⟨hS, _⟩ hr => by
    have := hr.1; rw [hS] at this; exact this.1
  R_obs := fun x a hr => hr.2.symm
  step_back := fun x x' a' ⟨_, hinv⟩ hr ⟨hS, _⟩ => by
    have h := hr.1; rw [hS] at h
    obtain ⟨a, ha, hv, _⟩ := h
    obtain ⟨m, g, hs⟩ := hv.toSeg
    exact ⟨a, m, g, ⟨ha, (hinv a ha).1⟩, hs⟩
  total := fun x ⟨⟨a, ha⟩, hinv⟩ => ⟨a, ha, (hinv a ha).1⟩

/-- With finitely many reachable abstract states the backward half is image-finite. -/
theorem bwdSim_fin (hfin : ∃ all : List τ, ∀ a, A.Reach a → a ∈ all) :
    (bwdSim (A := A) (oa := oa)).ImageFinite := by
  obtain ⟨all, hall⟩ := hfin
  exact fun x hc => ⟨all, fun a hr => hall a (hc.2 a hr.1).2⟩

/-- **Completeness of forward + backward simulation.** Finite trace inclusion yields a
    forward simulation from `C` into an intermediate spec and a backward simulation from
    it into `A`, composable by `refines_fwd_bwd`; the backward one is image-finite when
    `A` has finitely many reachable states. -/
theorem fwd_bwd_complete (hincl : FinTraceIncl C A oc oa) :
    ∃ (M : Spec (O × (τ → Prop))) (fw : ObsSim σ (O × (τ → Prop)) O)
      (bw : BackObsSim (O × (τ → Prop)) τ O),
      fw.concrete = C ∧ fw.obs_c = oc ∧ fw.abstract = M ∧
      bw.concrete = M ∧ bw.abstract = A ∧ bw.obs_a = oa ∧
      (∀ x, bw.obs_c x = fw.obs_a x) ∧
      ((∃ all : List τ, ∀ a, A.Reach a → a ∈ all) → bw.ImageFinite) :=
  ⟨subsetSpec A oa, fwdSim hincl, bwdSim, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl,
    bwdSim_fin⟩

/-- For a finite abstract spec, finite trace inclusion is refinement: every concrete
    behavior's observations are, up to stuttering, those of an abstract behavior. -/
theorem fin_trace_refines (hincl : FinTraceIncl C A oc oa)
    (hfin : ∃ all : List τ, ∀ a, A.Reach a → a ∈ all) (e : exec σ) (he : C.safety_stutter e) :
    ∃ ea, A.safety_stutter ea ∧
      ∃ f, StutterExpands f (fun n => oa (ea n)) (fun k => oc (e k)) := by
  obtain ⟨ea, hs, f, hx, _⟩ :=
    refines_fwd_bwd (fwdSim hincl) bwdSim (fun _ h => h) (fun _ _ h => h) (fun _ => rfl)
      (bwdSim_fin hfin) e he
  exact ⟨ea, hs, f, hx⟩


/-! ### The converse -/

/-- Refinement of TLA behaviors with observations, up to stuttering. -/
def Refines (C : Spec σ) (A : Spec τ) (oc : σ → O) (oa : τ → O) : Prop :=
  ∀ e, C.safety_stutter e → ∃ ea, A.safety_stutter ea ∧
    ∃ f, StutterExpands f (fun n => oa (ea n)) (fun k => oc (e k))

theorem Star.snoc {α : Type u} {r : α → α → Prop} {a b c : α} (h : Star r a b) (hbc : r b c) :
    Star r a c := Star.trans h (Star.step hbc Star.refl)

/-- A stretch `lo … hi` of a stuttering behavior whose observations read `xa … xa xb … xb`
    is a `VPath`. -/
theorem vpath_of_block {next : action τ} {obs : τ → O} (ea : Nat → τ)
    (hs : ∀ n, next (ea n) (ea (n + 1)) ∨ ea n = ea (n + 1)) {lo hi : Nat} {xa xb : O}
    (hlo : obs (ea lo) = xa) (hhi : obs (ea hi) = xb)
    (hb : ∀ n, lo ≤ n → n < hi →
      (obs (ea n) = xa ∨ obs (ea n) = xb) ∧ (obs (ea n) = xb → obs (ea (n + 1)) = xb)) :
    lo ≤ hi → VPath next obs (ea lo) (ea hi) := by
  intro hle
  have key : ∀ d, lo + d ≤ hi →
      (obs (ea (lo + d)) = xa ∧ Star (IStep next obs) (ea lo) (ea (lo + d))) ∨
      (obs (ea (lo + d)) = xb ∧ ∃ b b', Star (IStep next obs) (ea lo) b ∧ next b b' ∧
        Star (IStep next obs) b' (ea (lo + d))) := by
    intro d
    induction d with
    | zero => intro _; exact Or.inl ⟨hlo, Star.refl⟩
    | succ d ih =>
      intro hd
      have hn : lo + d < hi := by omega
      have e1 : lo + (d + 1) = lo + d + 1 := by omega
      rw [e1]
      have hnext_obs : obs (ea (lo + d + 1)) = xa ∨ obs (ea (lo + d + 1)) = xb := by
        by_cases h : lo + d + 1 < hi
        · exact (hb _ (by omega) h).1
        · rw [show lo + d + 1 = hi by omega]; exact Or.inr hhi
      rcases hs (lo + d) with hx | heq
      · rcases ih (by omega) with ⟨ho, hst⟩ | ⟨ho, b, b', h1, hv, h2⟩
        · by_cases hsame : obs (ea (lo + d)) = obs (ea (lo + d + 1))
          · exact Or.inl ⟨by rw [← hsame, ho], Star.snoc hst ⟨hx, hsame⟩⟩
          · have : obs (ea (lo + d + 1)) = xb := by
              rcases hnext_obs with h | h
              · exact absurd (by rw [ho, h]) hsame
              · exact h
            exact Or.inr ⟨this, _, _, hst, hx, Star.refl⟩
        · have ho' := (hb _ (by omega) hn).2 ho
          exact Or.inr ⟨ho', b, b', h1, hv, Star.snoc h2 ⟨hx, by rw [ho, ho']⟩⟩
      · rw [← heq]; exact ih (by omega)
  have := key (hi - lo) (by omega)
  rw [show lo + (hi - lo) = hi by omega] at this
  rcases this with ⟨_, h⟩ | ⟨_, b, b', h1, hv, h2⟩
  · exact Or.inl h
  · exact Or.inr ⟨b, b', h1, hv, h2⟩

/-- Refinement implies finite trace inclusion: pad a finite execution by stuttering, cut
    the abstract behavior at the matched points. -/
theorem fin_trace_of_refines (h : Refines C A oc oa) : FinTraceIncl C A oc oa := by
  intro N p h0 hst
  let e : exec σ := fun k => p (min k N)
  have he : C.safety_stutter e := by
    refine ⟨show C.init (p (min 0 N)) by simpa using h0, always_action_iff.mpr fun k => ?_⟩
    by_cases hk : k < N
    · left
      simpa [e, Nat.min_eq_left (Nat.le_of_lt hk), Nat.min_eq_left (Nat.succ_le_of_lt hk)]
        using hst k hk
    · right; simp [e, Nat.min_eq_right (Nat.le_of_not_lt hk),
        Nat.min_eq_right (show N ≤ k + 1 by omega)]
  obtain ⟨ea, ⟨hi, hs⟩, f, f0, fs, fx, fb⟩ := h e he
  have hs' := always_action_iff.mp hs
  refine ⟨fun j => ea (f j), by have hi' : A.init (ea 0) := hi; simpa [f0] using hi', fun j hj => ?_, fun j hj => ?_⟩
  · have := fx j; simp only at this; rw [this]; simp [e, Nat.min_eq_left hj]
  · exact vpath_of_block ea hs' (fx j) (fx (j + 1)) (fun n h1 h2 => fb j n h1 h2)
      (Nat.le_of_lt (fs j))

/-- **Refinement is finite trace inclusion** for an abstract spec with finitely many
    reachable states; with `fwd_bwd_complete`, it holds iff a forward-backward pair
    exists. -/
theorem refines_iff_fin_trace (hfin : ∃ all : List τ, ∀ a, A.Reach a → a ∈ all) :
    Refines C A oc oa ↔ FinTraceIncl C A oc oa :=
  ⟨fin_trace_of_refines, fun hincl e he => fin_trace_refines hincl hfin e he⟩

end

end LeslieSim
