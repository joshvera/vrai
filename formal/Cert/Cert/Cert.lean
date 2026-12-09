import Cert.Comp
/-
Whole-certificate checker: a model checker emits its reachability graph (numbered nodes,
each with a concrete state and an abstract representative) and one abstract segment per
edge; a Boolean check plus one soundness theorem yields the refinement. Std only, Lean 4.36.
-/

namespace LeslieSim

universe u v w x

/-- `p k x` holds for every element `x` of the list, `k` its position (counted from the
    second argument). -/
def allIdx {α : Type u} (p : Nat → α → Bool) : List α → Nat → Bool
  | [], _ => true
  | x :: xs, k => p k x && allIdx p xs (k + 1)

theorem allIdx_mem {α : Type u} {p : Nat → α → Bool} :
    ∀ {L : List α} {k : Nat}, allIdx p L k = true → ∀ x, x ∈ L → ∃ j, p j x = true
  | [], _, _, _, hx => nomatch hx
  | y :: ys, k, h, x, hx => by
    simp only [allIdx, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨k, h.1⟩
    · exact allIdx_mem h.2 x hx

/-! Facts about lists and arrays that the checks of several files use. -/

theorem all_fin {α : Type u} {a : Array α} {p : α → Bool} :
    a.all p = true ↔ ∀ k : Fin a.size, p a[k] = true := by
  rw [Array.all_eq_true]
  exact ⟨fun h k => h k.1 k.2, fun h i hi => h ⟨i, hi⟩⟩

theorem mem_getD {α : Type u} {A : Array (List α)} {p : α → Prop}
    (h : ∀ i (hi : i < A.size), ∀ x ∈ A[i], p x) {j : Nat} {a : α} (ha : a ∈ A.getD j []) :
    p a := by
  unfold Array.getD at ha
  split at ha
  · exact h j _ a ha
  · cases ha

theorem le_foldl_max : ∀ (l : List Nat) (a x : Nat), (x ≤ a ∨ x ∈ l) → x ≤ l.foldl max a
  | [], a, x, h => by
    rcases h with h | h
    · exact h
    · cases h
  | b :: l, a, x, h => by
    refine le_foldl_max l (max a b) x ?_
    rcases h with h | h
    · exact Or.inl (Nat.le_trans h (Nat.le_max_left ..))
    · rcases List.mem_cons.1 h with rfl | h
      · exact Or.inl (Nat.le_max_right ..)
      · exact Or.inr h

/-- Executable side of a pair of specs, written once per spec language (for Spock, by its
    evaluator): finite enumerations and Boolean tests, each with the soundness or
    completeness fact the checker relies on. Every field is proved, not assumed; what
    remains trusted is that `concrete`/`abstract` (and `C`, `A`, `Q`, `obs_*`) faithfully
    render the source specs. Note `concrete.next` is the next-state relation *without*
    stuttering; `refines_stutter` adds `[next]_vars` stuttering. -/
structure CertOracle (σ : Type u) (τ : Type v) (O : Type w) (ι : Type x) where
  concrete : Spec σ
  abstract : Spec τ
  obs_c : σ → O
  obs_a : τ → O
  C : ι → action σ
  A : ι → action τ
  Q : ι → σ → Prop
  /-- All concrete initial states. -/
  inits : List σ
  inits_complete : ∀ s, concrete.init s → s ∈ inits
  /-- All concrete successors. -/
  succ : σ → List σ
  succ_complete : ∀ s s', concrete.next s s' → s' ∈ succ s
  initB : τ → Bool
  initB_sound : ∀ a, initB a = true → abstract.init a
  nextB : τ → τ → Bool
  nextB_sound : ∀ a b, nextB a b = true → abstract.next a b
  /-- All fairness indices. -/
  idx : List ι
  idx_complete : ∀ i, i ∈ idx
  CB : ι → σ → σ → Bool
  CB_complete : ∀ i s s', C i s s' → CB i s s' = true
  AB : ι → τ → τ → Bool
  AB_sound : ∀ i a b, AB i a b = true → A i a b
  enB : ι → τ → Bool
  enB_complete : ∀ i a, enabled (A i) a → enB i a = true
  QB : ι → σ → Bool
  QB_sound : ∀ i s, QB i s = true → Q i s

/-- What the model checker emits: its reachability graph with nodes `0 … size-1`.
    Node `n` carries the concrete state `st n` and the abstract representative `rep n`.
    Several nodes may carry the same concrete state with different representatives, so the
    induced relation `Cert.R` is a forward simulation with history, not only a refinement
    mapping. Edges are addressed by position: `ini k` is the node of the `k`-th state of
    `inits`; `tgt n k` is the node of the `k`-th state of `succ (st n)`, `seg n k` the
    abstract segment `[rep n, …, rep (tgt n k)]` for that edge, and `wit i n k` the index
    of its `A i` step when the edge is a `C i` step. No state lookup is ever needed. -/
structure Cert (σ : Type u) (τ : Type v) (ι : Type x) where
  size : Nat
  st : Nat → σ
  rep : Nat → τ
  ini : Nat → Nat
  tgt : Nat → Nat → Nat
  seg : Nat → Nat → List τ
  wit : ι → Nat → Nat → Nat

variable {σ : Type u} {τ : Type v} {O : Type w} {ι : Type x}
  [DecidableEq σ] [DecidableEq τ] [DecidableEq O]

/-- The simulation relation a certificate denotes. -/
def Cert.R (c : Cert σ τ ι) (s : σ) (a : τ) : Prop :=
  ∃ n, n < c.size ∧ c.st n = s ∧ c.rep n = a

def Cert.g (c : Cert σ τ ι) (n k j : Nat) : τ := (c.seg n k).getD j (c.rep n)
def Cert.m (c : Cert σ τ ι) (n k : Nat) : Nat := (c.seg n k).length - 1

/-- Per pair: a `C i` edge shows its `A i` step, and the in-segment clause of
    `FairObsSim.step_seg` holds. This checker asks the clause of every pair (`SF := True`
    in `toSim`), which only strong fairness needs; `LiveOracle.checkEdge` (NodeCert.lean)
    asks it of the pairs marked `strong` only and accepts more certificates for weak pairs. -/
def CertOracle.segFair (o : CertOracle σ τ O ι) (c : Cert σ τ ι) (n k : Nat) (s' : σ)
    (i : ι) : Bool :=
  (!o.CB i (c.st n) s' ||
    (decide (c.wit i n k < c.m n k) &&
      o.AB i (c.g n k (c.wit i n k)) (c.g n k (c.wit i n k + 1)))) &&
  (List.range (c.m n k)).all (fun j =>
    !o.enB i (c.g n k j) || o.QB i (c.st n) || o.QB i s' ||
      (List.range (c.m n k)).any (fun j' =>
        decide (j < j') && o.AB i (c.g n k j') (c.g n k (j' + 1))))

/-- Edge check: `s'` is the `k`-th successor of `st n`. -/
def CertOracle.checkTrans (o : CertOracle σ τ O ι) (c : Cert σ τ ι) (n k : Nat) (s' : σ) :
    Bool :=
  decide (c.tgt n k < c.size) && decide (c.st (c.tgt n k) = s') &&
  segCheck o.nextB (fun a b => decide (a = b)) (fun a b => decide (o.obs_a a = o.obs_a b))
    (c.rep n) (c.rep (c.tgt n k)) (c.seg n k) &&
  o.idx.all (o.segFair c n k s')

def CertOracle.checkNode (o : CertOracle σ τ O ι) (c : Cert σ τ ι) (n : Nat) : Bool :=
  decide (o.obs_c (c.st n) = o.obs_a (c.rep n)) &&
  o.idx.all (fun i => !o.enB i (c.rep n) || o.QB i (c.st n)) &&
  allIdx (o.checkTrans c n) (o.succ (c.st n)) 0

/-- Initial-state check: `s` is the `k`-th initial state. -/
def CertOracle.checkInit (o : CertOracle σ τ O ι) (c : Cert σ τ ι) (k : Nat) (s : σ) : Bool :=
  decide (c.ini k < c.size) && decide (c.st (c.ini k) = s) && o.initB (c.rep (c.ini k))

def CertOracle.check (o : CertOracle σ τ O ι) (c : Cert σ τ ι) : Bool :=
  allIdx (o.checkInit c) o.inits 0 && (List.range c.size).all (o.checkNode c)

/-- No fair concrete action is a self-loop at a certified state; needed (only) when the
    concrete behavior may stutter. -/
def CertOracle.checkIrrefl (o : CertOracle σ τ O ι) (c : Cert σ τ ι) : Bool :=
  (List.range c.size).all (fun n => o.idx.all (fun i => !o.CB i (c.st n) (c.st n)))

/-- Nodes `lo … lo+len-1` pass; lets a large certificate be checked in independent chunks
    (separate theorems or files) and assembled with `check_intro`. -/
def CertOracle.checkRange (o : CertOracle σ τ O ι) (c : Cert σ τ ι) (lo len : Nat) : Bool :=
  (List.range len).all (fun d => o.checkNode c (lo + d))

section
variable {o : CertOracle σ τ O ι} {c : Cert σ τ ι}

theorem CertOracle.checkRange_sound {lo len : Nat} (h : o.checkRange c lo len = true)
    {n : Nat} (h1 : lo ≤ n) (h2 : n < lo + len) : o.checkNode c n = true := by
  simp only [CertOracle.checkRange, List.all_eq_true, List.mem_range] at h
  have := h (n - lo) (by omega)
  rwa [show lo + (n - lo) = n by omega] at this

theorem CertOracle.check_intro (hi : allIdx (o.checkInit c) o.inits 0 = true)
    (hn : ∀ n, n < c.size → o.checkNode c n = true) : o.check c = true := by
  simp only [CertOracle.check, Bool.and_eq_true, List.all_eq_true, List.mem_range]
  exact ⟨hi, hn⟩

theorem CertOracle.check_init (h : o.check c = true) {s : σ} (hs : o.concrete.init s) :
    ∃ n, n < c.size ∧ c.st n = s ∧ o.initB (c.rep n) = true := by
  simp only [CertOracle.check, Bool.and_eq_true] at h
  obtain ⟨k, hk⟩ := allIdx_mem h.1 s (o.inits_complete s hs)
  simp only [CertOracle.checkInit, Bool.and_eq_true, decide_eq_true_eq] at hk
  exact ⟨c.ini k, hk.1.1, hk.1.2, hk.2⟩

theorem CertOracle.check_node (h : o.check c = true) {n : Nat} (hn : n < c.size) :
    o.checkNode c n = true := by
  simp only [CertOracle.check, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  exact h.2 n hn

theorem CertOracle.check_trans (h : o.check c = true) {n : Nat} {s' : σ} (hn : n < c.size)
    (hx : o.concrete.next (c.st n) s') : ∃ k, o.checkTrans c n k s' = true := by
  have := o.check_node h hn
  simp only [CertOracle.checkNode, Bool.and_eq_true] at this
  exact allIdx_mem this.2 s' (o.succ_complete _ s' hx)

/-- A passing check is a `FairObsSim` with `R := c.R`. -/
def CertOracle.toSim (o : CertOracle σ τ O ι) (c : Cert σ τ ι) (h : o.check c = true) :
    FairObsSim σ τ O ι where
  concrete := o.concrete
  abstract := o.abstract
  R := c.R
  obs_c := o.obs_c
  obs_a := o.obs_a
  C := o.C
  A := o.A
  Q := o.Q
  init_sim := fun s hs => by
    obtain ⟨n, hn, hst, hi⟩ := o.check_init h hs
    exact ⟨c.rep n, o.initB_sound _ hi, n, hn, hst, rfl⟩
  R_obs := fun s a hr => by
    obtain ⟨n, hn, rfl, rfl⟩ := hr
    have := o.check_node h hn
    simp only [CertOracle.checkNode, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.1.1
  step_seg := fun s s' a hr hx => by
    obtain ⟨n, hn, rfl, rfl⟩ := hr
    obtain ⟨k, ht⟩ := o.check_trans h hn hx
    simp only [CertOracle.checkTrans, Bool.and_eq_true, List.all_eq_true,
      decide_eq_true_eq] at ht
    obtain ⟨⟨⟨hlt, hst⟩, hseg⟩, hfair⟩ := ht
    refine ⟨c.rep (c.tgt n k), c.m n k, c.g n k, ⟨c.tgt n k, hlt, hst, rfl⟩,
      segCheck_sound o.nextB_sound (fun a b h => by simpa using h)
        (fun a b => by simp) hseg, fun i hc => ?_, fun i j hj hen _ => ?_⟩
    · have hf := hfair i (o.idx_complete i)
      simp only [CertOracle.segFair, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_true_eq] at hf
      rcases hf.1 with hcb | ⟨hw, hab⟩
      · rw [o.CB_complete i _ s' hc] at hcb; exact absurd hcb (by decide)
      · exact ⟨_, hw, o.AB_sound _ _ _ hab⟩
    · have hf := hfair i (o.idx_complete i)
      simp only [CertOracle.segFair, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        List.all_eq_true, List.any_eq_true, List.mem_range, decide_eq_true_eq] at hf
      rcases hf.2 j hj with ((hen' | hq) | hq') | ⟨j', hj', hjj, hab⟩
      · rw [o.enB_complete i _ hen] at hen'; exact absurd hen' (by decide)
      · exact Or.inl (o.QB_sound _ _ hq)
      · exact Or.inr (Or.inl (o.QB_sound _ _ hq'))
      · exact Or.inr (Or.inr ⟨j', hjj, hj', o.AB_sound _ _ _ hab⟩)
  wf_reflect := fun i s a hr hen => by
    obtain ⟨n, hn, rfl, rfl⟩ := hr
    have := o.check_node h hn
    simp only [CertOracle.checkNode, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
      Bool.not_eq_true'] at this
    rcases this.1.2 i (o.idx_complete i) with hb | hq
    · rw [o.enB_complete i _ hen] at hb; exact absurd hb (by decide)
    · exact o.QB_sound _ _ hq

end

/-- **Certificate soundness**, for concrete behaviors that take a `next` step at every
    position (no stuttering, hence no deadlock). Prefer `refines_stutter`. -/
theorem CertOracle.refines (o : CertOracle σ τ O ι) (c : Cert σ τ ι) (h : o.check c = true)
    (e : exec σ) (he : o.concrete.safety e) :
    ∃ ea, o.abstract.safety_stutter ea ∧
      ∃ f, StutterExpands f (fun n => o.obs_a (ea n)) (fun k => o.obs_c (e k)) ∧
        (∀ k, c.R (e k) (ea (f k))) ∧
        (∀ i, Progress (o.Q i) (o.C i) e → weak_fairness (o.A i) ea) ∧
        (∀ i, SProgress (o.Q i) (o.C i) e → strong_fairness (o.A i) ea) := by
  obtain ⟨ea, hs, f, hx, hR, hw, hsf⟩ := (o.toSim c h).refines e he
  exact ⟨ea, hs, f, hx, hR, hw, fun i => hsf i trivial⟩

/-- **Certificate soundness for TLA behaviors** (`Init ∧ □[Next]_vars`): the concrete
    behavior may stutter, so deadlocked and terminating models are covered. -/
theorem CertOracle.refines_stutter (o : CertOracle σ τ O ι) (c : Cert σ τ ι)
    (h : o.check c = true) (hi : o.checkIrrefl c = true)
    (e : exec σ) (he : o.concrete.safety_stutter e) :
    ∃ ea, o.abstract.safety_stutter ea ∧
      ∃ f, StutterExpands f (fun n => o.obs_a (ea n)) (fun k => o.obs_c (e k)) ∧
        (∀ k, c.R (e k) (ea (f k))) ∧
        (∀ i, Progress (o.Q i) (o.C i) e → weak_fairness (o.A i) ea) ∧
        (∀ i, SProgress (o.Q i) (o.C i) e → strong_fairness (o.A i) ea) := by
  obtain ⟨ea, hs, f, hx, hR, hw, hsf⟩ := (o.toSim c h).refines_stutter_on (fun i s a hr hc => by
    obtain ⟨n, hn, rfl, -⟩ := (hr : c.R s a)
    simp only [CertOracle.checkIrrefl, List.all_eq_true, List.mem_range,
      Bool.not_eq_true'] at hi
    have hb := hi n hn i (o.idx_complete i)
    rw [o.CB_complete i _ _ hc] at hb
    exact absurd hb (by decide)) e he
  exact ⟨ea, hs, f, hx, hR, hw, fun i => hsf i trivial⟩

/-- Fairness stated on the concrete spec itself: when each `Q i` implies `C i` enabled
    (e.g. `Q i := enabled (C i)`), concrete WF/SF of `C i` give abstract WF/SF of `A i`,
    with no `Progress` premise left over. When `Q i` is weaker (Lamport's WF2 with a
    helpful-action argument), `Progress` is discharged by a ranking certificate:
    `refines_progress` (Progress.lean) or `refines_live` (ProgressLex.lean). -/
theorem CertOracle.refines_fair (o : CertOracle σ τ O ι) (c : Cert σ τ ι)
    (h : o.check c = true) (hi : o.checkIrrefl c = true)
    (hQ : ∀ i s, o.Q i s → enabled (o.C i) s)
    (e : exec σ) (he : o.concrete.safety_stutter e) :
    ∃ ea, o.abstract.safety_stutter ea ∧
      ∃ f, StutterExpands f (fun n => o.obs_a (ea n)) (fun k => o.obs_c (e k)) ∧
        (∀ k, c.R (e k) (ea (f k))) ∧
        (∀ i, weak_fairness (o.C i) e → weak_fairness (o.A i) ea) ∧
        (∀ i, strong_fairness (o.C i) e → strong_fairness (o.A i) ea) := by
  obtain ⟨ea, hs, f, hx, hR, hw, hsf⟩ := o.refines_stutter c h hi e he
  refine ⟨ea, hs, f, hx, hR, fun i hwf => hw i fun n hq => ?_, fun i hf => hsf i fun n hq => ?_⟩
  · exact progress_of_wf hwf n (fun m => hQ i _ (hq m))
  · exact sprogress_of_sf hf n (fun m => by
      obtain ⟨t, ht⟩ := hq m; exact ⟨t, hQ i _ ht⟩)

/-! ### Example: a mod-3 two-phase counter, checked by evaluation -/

def tp3 : Spec (Nat × Bool) where
  init := fun s => s = (0, false)
  next := fun s s' => (s.2 = false ∧ s' = (s.1, true)) ∨ (s.2 = true ∧ s' = ((s.1 + 1) % 3, false))

def tick3 : Spec Nat where
  init := fun a => a = 0
  next := fun a a' => a' = (a + 1) % 3

def incr3 : action (Nat × Bool) := fun s s' => s.2 = true ∧ s' = ((s.1 + 1) % 3, false)

def tp3Oracle : CertOracle (Nat × Bool) Nat Nat Unit where
  concrete := tp3
  abstract := tick3
  obs_c := fun s => s.1
  obs_a := fun a => a
  C := fun _ => incr3
  A := fun _ => angle tick3.next id
  Q := fun _ _ => True
  inits := [(0, false)]
  inits_complete := fun s h => by simp [tp3] at h; simp [h]
  succ := fun s => if s.2 then [((s.1 + 1) % 3, false)] else [(s.1, true)]
  succ_complete := fun s s' h => by
    rcases h with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> simp [h1]
  initB := fun a => a == 0
  initB_sound := fun a h => by simpa [tick3] using h
  nextB := fun a b => b == (a + 1) % 3
  nextB_sound := fun a b h => by simpa [tick3] using h
  idx := [()]
  idx_complete := fun i => by simp
  CB := fun _ s s' => s.2 && s' == ((s.1 + 1) % 3, false)
  CB_complete := fun _ s s' h => by obtain ⟨h1, rfl⟩ := h; simp [h1]
  AB := fun _ a b => b == (a + 1) % 3 && b != a
  AB_sound := fun _ a b h => by
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
    exact ⟨h.1, h.2⟩
  enB := fun _ _ => true
  enB_complete := fun _ _ _ => rfl
  QB := fun _ _ => true
  QB_sound := fun _ _ _ => trivial

/-- Node `n` is the state `(n / 2, n odd)`; the graph is the 6-cycle. -/
def tp3Cert : Cert (Nat × Bool) Nat Unit where
  size := 6
  st := fun n => (n / 2, n % 2 == 1)
  rep := fun n => n / 2
  ini := fun _ => 0
  tgt := fun n _ => (n + 1) % 6
  seg := fun n _ => [n / 2, (n + 1) % 6 / 2]
  wit := fun _ _ _ => 0

theorem tp3_check : tp3Oracle.check tp3Cert = true := by decide

theorem tp3_irrefl : tp3Oracle.checkIrrefl tp3Cert = true := by decide

/-- The concrete run may stutter, so progress of `incr3` is a premise (`Q := True`: WF2
    with a liveness argument the certificate does not cover). -/
theorem tp3_refines (e : exec (Nat × Bool)) (he : tp3.safety_stutter e)
    (hp : Progress (fun _ => True) incr3 e) :
    ∃ ea, tick3.safety_stutter ea ∧ weak_fairness (angle tick3.next id) ea := by
  obtain ⟨ea, hs, _, _, _, hw, _⟩ :=
    tp3Oracle.refines_stutter tp3Cert tp3_check tp3_irrefl e he
  exact ⟨ea, hs, hw () hp⟩

/-! ### Example: fairness with no `Progress` premise, stuttering allowed, then `comp` -/

/-- `tick3` against itself, with `Q := enabled C`. -/
def tick3Oracle : CertOracle Nat Nat Nat Unit where
  concrete := tick3
  abstract := tick3
  obs_c := fun s => s
  obs_a := fun a => a
  C := fun _ => angle tick3.next id
  A := fun _ => angle tick3.next id
  Q := fun _ => enabled (angle tick3.next id)
  inits := [0]
  inits_complete := fun s h => by simp [tick3] at h; simp [h]
  succ := fun s => [(s + 1) % 3]
  succ_complete := fun s s' h => by simp [tick3] at h; simp [h]
  initB := fun a => a == 0
  initB_sound := fun a h => by simpa [tick3] using h
  nextB := fun a b => b == (a + 1) % 3
  nextB_sound := fun a b h => by simpa [tick3] using h
  idx := [()]
  idx_complete := fun i => by simp
  CB := fun _ a b => b == (a + 1) % 3 && b != a
  CB_complete := fun _ a b h => by
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
    exact ⟨h.1, h.2⟩
  AB := fun _ a b => b == (a + 1) % 3 && b != a
  AB_sound := fun _ a b h => by
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
    exact ⟨h.1, h.2⟩
  enB := fun _ _ => true
  enB_complete := fun _ _ _ => rfl
  QB := fun _ _ => true
  QB_sound := fun _ s _ => ⟨(s + 1) % 3, rfl, by show (s + 1) % 3 ≠ s; omega⟩

def tick3Cert : Cert Nat Nat Unit where
  size := 3
  st := fun n => n
  rep := fun n => n
  ini := fun _ => 0
  tgt := fun n _ => (n + 1) % 3
  seg := fun n _ => [n, (n + 1) % 3]
  wit := fun _ _ _ => 0

theorem tick3_check : tick3Oracle.check tick3Cert = true := by decide
theorem tick3_irrefl : tick3Oracle.checkIrrefl tick3Cert = true := by decide

/-- Concrete `WF` in, abstract `WF` out, on stuttering behaviors. -/
theorem tick3_fair (e : exec Nat) (he : tick3.safety_stutter e)
    (hwf : weak_fairness (angle tick3.next id) e) :
    ∃ ea, tick3.safety_stutter ea ∧ weak_fairness (angle tick3.next id) ea := by
  obtain ⟨ea, hs, _, _, _, hw, _⟩ :=
    tick3Oracle.refines_fair tick3Cert tick3_check tick3_irrefl (fun _ _ h => h) e he
  exact ⟨ea, hs, hw () hwf⟩

/-- Two checked certificates stacked with `FairObsSim.comp`. -/
def tp3Comp : FairObsSim (Nat × Bool) Nat Nat Unit :=
  FairObsSim.comp (tp3Oracle.toSim tp3Cert tp3_check) (tick3Oracle.toSim tick3Cert tick3_check)
    (fun _ h => h) (fun _ _ h => h) (fun _ => rfl) (fun _ _ _ h => h) (fun _ _ h => h)
    (fun _ _ h => h.2 rfl)

end LeslieSim
