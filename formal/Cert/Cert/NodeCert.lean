import Cert.Live
/-
Certificates with fairness conditions on the certificate graph: `Q i` is a bit per node
and the `C i` steps are the edges whose abstract segment shows an `A i` step. Liveness is
checked by the graph rule of `Live.lean` (sound and complete there). One check yields
refinement of fair specs with weak and strong fairness lists. Std only, Lean 4.36.
-/

namespace LeslieSim

universe u v w x y

/-- A spec with weak (`fair`) and strong (`sfair`) fairness lists. Fairness is on raw
    actions: for TLA's `WF_vars(A)` list `angle A vars`, on both sides, or an action with
    self-loops can be satisfied by stuttering. -/
structure FairSpec (σ : Type u) extends Spec σ where
  sfair : List (action σ) := []

/-- `Init ∧ □[Next]_vars ∧ ∀ a ∈ fair, WF(a) ∧ ∀ a ∈ sfair, SF(a)`. -/
def FairSpec.behaviors {σ : Type u} (S : FairSpec σ) : pred σ := fun e =>
  S.toSpec.safety_stutter e ∧ (∀ a, a ∈ S.fair → weak_fairness a e) ∧
    (∀ a, a ∈ S.sfair → strong_fairness a e)

theorem allIdx_get {α : Type u} {p : Nat → α → Bool} :
    ∀ {L : List α} {k : Nat}, allIdx p L k = true → ∀ j (h : j < L.length), p (k + j) L[j] = true
  | [], _, _, _, h => absurd h (by simp)
  | y :: ys, k, h, j, hj => by
    simp only [allIdx, Bool.and_eq_true] at h
    cases j with
    | zero => simpa using h.1
    | succ j =>
      have := allIdx_get h.2 j (by simpa using hj)
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using this

theorem allIdx_of_get {α : Type u} {p : Nat → α → Bool} :
    ∀ {L : List α} {k : Nat}, (∀ j (h : j < L.length), p (k + j) L[j] = true) → allIdx p L k = true
  | [], _, _ => rfl
  | a :: L, k, h => by
    simp only [allIdx, Bool.and_eq_true]
    refine ⟨by have := h 0 (by simp); rwa [Nat.add_zero, List.getElem_cons_zero] at this,
      allIdx_of_get fun j hj => ?_⟩
    have := h (j + 1) (by simpa using hj)
    simpa [Nat.add_assoc, Nat.add_comm 1 j] using this

/-- Executable side of a pair of fair specs. Directions: enumerations complete, abstract
    tests sound, `A`-enabledness complete, helper steps complete, helper enabledness sound. -/
structure LiveOracle (σ : Type u) (τ : Type v) (O : Type w) (ι : Type x) (κ : Type y) where
  concrete : FairSpec σ
  abstract : FairSpec τ
  obs_c : σ → O
  obs_a : τ → O
  A : ι → action τ
  inits : List σ
  inits_complete : ∀ s, concrete.init s → s ∈ inits
  succ : σ → List σ
  succ_complete : ∀ s s', concrete.next s s' → s' ∈ succ s
  initB : τ → Bool
  initB_sound : ∀ a, initB a = true → abstract.init a
  nextB : τ → τ → Bool
  nextB_sound : ∀ a b, nextB a b = true → abstract.next a b
  idx : List ι
  idx_complete : ∀ i, i ∈ idx
  AB : ι → τ → τ → Bool
  AB_sound : ∀ i a b, AB i a b = true → A i a b
  enB : ι → τ → Bool
  enB_complete : ∀ i a, enabled (A i) a → enB i a = true
  /-- Helpful actions of the concrete spec, and which of them are strongly fair. -/
  H : κ → action σ
  sf : κ → Bool
  HB : κ → σ → σ → Bool
  HB_complete : ∀ k s s', H k s s' → HB k s s' = true
  HenB : κ → σ → Bool
  HenB_sound : ∀ k s, HenB k s = true → enabled (H k) s

/-- What the model checker emits. The fields of `Cert`, plus per fairness pair `i`: the
    bit `q i n` (the condition `Q` at node `n`), whether `i` needs strong fairness, and the
    lexicographic ranking `lv i n` with a bound `depth` on its length. `strong i` selects
    both the strong graph rule and the in-segment clause `segFair`; mark a pair strong only
    if its abstract action is in `sfair`, since a weak pair is checked against less. -/
structure LCert (σ : Type u) (τ : Type v) (ι : Type x) (κ : Type y) where
  size : Nat
  st : Nat → σ
  rep : Nat → τ
  ini : Nat → Nat
  tgt : Nat → Nat → Nat
  seg : Nat → Nat → List τ
  wit : ι → Nat → Nat → Nat
  q : ι → Nat → Bool
  strong : ι → Bool
  depth : Nat
  lv : ι → Nat → List (Level κ)

variable {σ : Type u} {τ : Type v} {O : Type w} {ι : Type x} {κ : Type y}
  [DecidableEq σ] [DecidableEq τ] [DecidableEq O] [DecidableEq κ]

def LCert.g (c : LCert σ τ ι κ) (n j l : Nat) : τ := (c.seg n j).getD l (c.rep n)
def LCert.m (c : LCert σ τ ι κ) (n j : Nat) : Nat := (c.seg n j).length - 1

namespace LiveOracle
variable (o : LiveOracle σ τ O ι κ) (c : LCert σ τ ι κ)

/-- Edge `j` of node `n` is a `C i` step: its segment shows an `A i` step at `wit`. -/
def flag (i : ι) (n j : Nat) : Bool :=
  decide (c.wit i n j < c.m n j) && o.AB i (c.g n j (c.wit i n j)) (c.g n j (c.wit i n j + 1))

/-- Inside the segment, wherever `A i` is enabled, `Q i` holds at an end node or a later
    `A i` step occurs. Required only for pairs marked `strong`: weak fairness needs `Q` only
    at matched states (`checkNode`). -/
def segFair (i : ι) (n j : Nat) : Bool :=
  (List.range (c.m n j)).all fun l =>
    !o.enB i (c.g n j l) || c.q i n || c.q i (c.tgt n j) ||
      (List.range (c.m n j)).any fun l' => decide (l < l') && o.AB i (c.g n j l') (c.g n j (l' + 1))

def checkEdge (n j : Nat) (s' : σ) : Bool :=
  decide (c.tgt n j < c.size) && decide (c.st (c.tgt n j) = s') &&
  segCheck o.nextB (fun a b => decide (a = b)) (fun a b => decide (o.obs_a a = o.obs_a b))
    (c.rep n) (c.rep (c.tgt n j)) (c.seg n j) &&
  o.idx.all (fun i => !c.strong i || o.segFair c i n j)

def checkNode (n : Nat) : Bool :=
  decide (o.obs_c (c.st n) = o.obs_a (c.rep n)) &&
  o.idx.all (fun i => !o.enB i (c.rep n) || c.q i n) &&
  allIdx (o.checkEdge c n) (o.succ (c.st n)) 0

def checkInit (k : Nat) (s : σ) : Bool :=
  decide (c.ini k < c.size) && decide (c.st (c.ini k) = s) && o.initB (c.rep (c.ini k))

/-- The certificate graph with the helpers' enabledness and steps, and no fairness pair:
    what the machine-closure test reads (ClosureTest.lean). -/
def fgraph : LGraph κ where
  size := c.size
  deg := fun n => (o.succ (c.st n)).length
  tgt := c.tgt
  q := fun _ => false
  flag := fun _ _ => false
  en := fun k n => o.HenB k (c.st n)
  hb := fun k n j => o.HB k (c.st n) (c.st (c.tgt n j))
  hs := fun k n => o.HB k (c.st n) (c.st n)

/-- The labelled graph of fairness pair `i`. -/
def graph (i : ι) : LGraph κ :=
  { o.fgraph c with q := c.q i, flag := o.flag c i }

def check : Bool :=
  allIdx (o.checkInit c) o.inits 0 && (List.range c.size).all (o.checkNode c) &&
  o.idx.all (fun i => (o.graph c i).check o.sf (c.strong i) (c.lv i) c.depth)

/-- Lifted concrete state: the concrete state, its certificate node, the edge taken into
    it, and a clock counting real steps (so the lifted `C` steps are irreflexive). -/
structure LSt (σ : Type u) where
  s : σ
  node : Nat
  edge : Nat
  clock : Nat

/-- The concrete spec lifted to certificate nodes. -/
def lspec : Spec (LSt σ) where
  init := fun x => o.concrete.init x.s ∧ x.node < c.size ∧ c.st x.node = x.s ∧
    o.initB (c.rep x.node) = true
  next := fun x y => y.clock = x.clock + 1 ∧ y.edge < (o.succ (c.st x.node)).length ∧
    o.checkEdge c x.node y.edge y.s = true ∧ y.node = c.tgt x.node y.edge

/-- The forward simulation a passing check denotes, on lifted states. -/
def toSim (h : o.check c = true) : FairObsSim (LSt σ) τ O ι where
  concrete := o.lspec c
  abstract := o.abstract.toSpec
  R := fun x a => x.node < c.size ∧ c.st x.node = x.s ∧ c.rep x.node = a
  obs_c := fun x => o.obs_c x.s
  obs_a := o.obs_a
  C := fun i x y => (o.lspec c).next x y ∧ o.flag c i x.node y.edge = true
  A := o.A
  Q := fun i x => c.q i x.node = true
  SF := fun i => c.strong i = true
  init_sim := fun x hx => ⟨c.rep x.node, o.initB_sound _ hx.2.2.2, hx.2.1, hx.2.2.1, rfl⟩
  R_obs := fun x a hr => by
    obtain ⟨hn, hs, rfl⟩ := hr
    simp only [check, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
    have := h.1.2 _ hn
    simp only [checkNode, Bool.and_eq_true, decide_eq_true_eq] at this
    rw [← hs]; exact this.1.1
  step_seg := fun x y a hr hx => by
    obtain ⟨hn, hs, rfl⟩ := hr
    obtain ⟨-, -, he, hy⟩ := hx
    simp only [checkEdge, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at he
    obtain ⟨⟨⟨hlt, hst⟩, hseg⟩, hfair⟩ := he
    refine ⟨c.rep (c.tgt x.node y.edge), c.m x.node y.edge, c.g x.node y.edge,
      ⟨hy ▸ hlt, by rw [hy]; exact hst, by rw [hy]⟩,
      segCheck_sound o.nextB_sound (fun a b h => by simpa using h) (fun a b => by simp) hseg,
      fun i hc => ?_, fun i l hl hen hst => ?_⟩
    · have hf := hc.2
      simp only [flag, Bool.and_eq_true, decide_eq_true_eq] at hf
      exact ⟨_, hf.1, o.AB_sound _ _ _ hf.2⟩
    · have hf := hfair i (o.idx_complete i)
      simp only [hst, Bool.not_true, Bool.false_or] at hf
      simp only [segFair, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
        List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hf
      rcases hf l hl with ((hb | hq) | hq') | ⟨l', hl', hll, hab⟩
      · rw [o.enB_complete i _ hen] at hb; cases hb
      · exact Or.inl hq
      · exact Or.inr (Or.inl (by show c.q i y.node = true; rw [hy]; exact hq'))
      · exact Or.inr (Or.inr ⟨l', hll, hl', o.AB_sound _ _ _ hab⟩)
  wf_reflect := fun i x a hr hen => by
    obtain ⟨hn, -, rfl⟩ := hr
    simp only [check, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
    have := h.1.2 _ hn
    simp only [checkNode, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
      Bool.not_eq_true'] at this
    rcases this.1.2 i (o.idx_complete i) with hb | hq
    · rw [o.enB_complete i _ hen] at hb; cases hb
    · exact hq

theorem graph_closed (h : o.check c = true) (i : ι) : (o.graph c i).Closed := by
  intro n hn j hj
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  have := h.1.2 n hn
  simp only [checkNode, Bool.and_eq_true] at this
  have := allIdx_get this.2 j hj
  simp only [checkEdge, Bool.and_eq_true, decide_eq_true_eq] at this
  simpa [graph, fgraph] using this.1.1.1

/-- **Soundness of node-level certificates.** Every concrete behavior in which the helpful
    actions are fair (weakly or strongly, per `sf`) has an abstract behavior with the same
    observations up to stuttering, weakly fair in every `A i`, and strongly fair in every
    `A i` that the certificate marks `strong`. -/
theorem refines (h : o.check c = true) (e : exec σ)
    (he : o.concrete.toSpec.safety_stutter e) (hfair : ∀ k, fairness (o.sf k) (o.H k) e) :
    ∃ ea, o.abstract.toSpec.safety_stutter ea ∧
      (∃ f, StutterExpands f (fun n => o.obs_a (ea n)) (fun k => o.obs_c (e k))) ∧
      ∀ i, weak_fairness (o.A i) ea ∧ (c.strong i = true → strong_fairness (o.A i) ea) := by
  classical
  have h' := h
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h'
  obtain ⟨⟨hini, hnodes⟩, hlive⟩ := h'
  obtain ⟨hinit, hstep⟩ := he
  have hstep := always_action_iff.mp hstep
  -- Lift `e` to certificate nodes.
  obtain ⟨e', hP, hQ⟩ := dep_choice
    (P := fun t (x : LSt σ) => x.s = e t ∧ x.node < c.size ∧ c.st x.node = e t ∧
      (t = 0 → o.initB (c.rep x.node) = true))
    (Q := fun _ x y => (o.lspec c).next x y ∨ y = x)
    (by
      obtain ⟨k, hk, hkx⟩ := List.getElem_of_mem (o.inits_complete _ hinit)
      have := allIdx_get hini k hk
      rw [hkx] at this
      simp only [checkInit, Bool.and_eq_true, decide_eq_true_eq, Nat.zero_add] at this
      exact ⟨⟨_, c.ini k, 0, 0⟩, rfl, this.1.1, this.1.2, fun _ => this.2⟩)
    (fun t x ⟨hxs, hxn, hxst, _⟩ => by
      rcases hstep t with hx | heq
      · rw [← hxst] at hx
        obtain ⟨j, hj, hjx⟩ := List.getElem_of_mem (o.succ_complete _ _ hx)
        have hn := hnodes _ hxn
        simp only [checkNode, Bool.and_eq_true] at hn
        have hce := allIdx_get hn.2 j hj
        rw [Nat.zero_add, hjx] at hce
        have hce' := hce
        simp only [checkEdge, Bool.and_eq_true, decide_eq_true_eq] at hce'
        exact ⟨⟨e (t + 1), c.tgt x.node j, j, x.clock + 1⟩,
          Or.inl ⟨rfl, hj, hce, rfl⟩, rfl, hce'.1.1.1, hce'.1.1.2, fun h => absurd h (by omega)⟩
      · exact ⟨x, Or.inr rfl, hxs.trans heq, hxn, hxst.trans heq, fun h => absurd h (by omega)⟩)
  have hs : ∀ t, (e' t).s = e t := fun t => (hP t).1
  have hls : (o.lspec c).safety_stutter e' := by
    refine ⟨?_, always_action_iff.mpr fun t => ?_⟩
    · show (o.lspec c).init (e' 0)
      exact ⟨by rw [hs]; exact hinit, (hP 0).2.1, by rw [(hP 0).2.2.1, hs], (hP 0).2.2.2 rfl⟩
    · rcases hQ t with h1 | h1
      · exact Or.inl h1
      · exact Or.inr h1.symm
  let sim := o.toSim c h
  obtain ⟨ea, hea, f, hx, -, hw, hsf⟩ := sim.refines_stutter
    (fun i x hc => by have := hc.1.1; omega) e' hls
  refine ⟨ea, hea, ⟨f, by simpa [sim, toSim, hs] using hx⟩, fun i => ?_⟩
  -- Progress of the lifted `C i`, from the graph of pair `i`.
  let G := o.graph c i
  let P : G.Path := {
    ν := fun t => (e' t).node
    ε := fun t => if (o.lspec c).next (e' t) (e' (t + 1)) then some (e' (t + 1)).edge else none
    start := (hP 0).2.1
    step := fun t => by
      show G.Step _ _ _
      split
      · rename_i hn
        exact ⟨hn.2.1, hn.2.2.2⟩
      · rename_i hn
        rcases hQ t with h1 | h1
        · exact absurd h1 hn
        · show (e' (t + 1)).node = (e' t).node; rw [h1] }
  have hstP : ∀ t, c.st (P.ν t) = e t := fun t => (hP t).2.2.1
  have hfP : P.Fair o.sf := by
    intro k
    -- A concrete `H k` step is a graph `k` step.
    have took : ∀ t, o.H k (e t) (e (t + 1)) → G.isH k (P.ν t) (P.ε t) = true := by
      intro t hk
      show G.isH k (e' t).node (if (o.lspec c).next (e' t) (e' (t + 1)) then
        some (e' (t + 1)).edge else none) = true
      split
      · rename_i hn
        show o.HB k (c.st (e' t).node) (c.st (c.tgt (e' t).node (e' (t + 1)).edge)) = true
        rw [← hn.2.2.2, (hP t).2.2.1, (hP (t + 1)).2.2.1]
        exact o.HB_complete _ _ _ hk
      · rename_i hn
        rcases hQ t with h1 | h1
        · exact absurd h1 hn
        · show o.HB k (c.st (e' t).node) (c.st (e' t).node) = true
          have : e (t + 1) = e t := by rw [← hs, ← hs, h1]
          rw [(hP t).2.2.1]
          rw [this] at hk
          exact o.HB_complete _ _ _ hk
    have ena : ∀ t, G.en k (P.ν t) = true → enabled (o.H k) (e t) := fun t hb => by
      have := o.HenB_sound _ _ hb
      rwa [hstP t] at this
    have hf := hfair k
    cases hsf : o.sf k with
    | true =>
      rw [hsf] at hf
      intro N hen
      obtain ⟨t, ht⟩ := sf_iff.mp hf N fun m => by
        obtain ⟨t, ht⟩ := hen m; exact ⟨t, ena _ ht⟩
      exact ⟨t, took _ ht⟩
    | false =>
      rw [hsf] at hf
      intro N hen
      obtain ⟨t, ht⟩ := wf_iff.mp hf N fun m => ena _ (hen m)
      exact ⟨t, took _ ht⟩
  have hC : ∀ N, (¬ ∃ t, sim.C i (e' (N + t)) (e' (N + t + 1))) →
      ∀ t, G.isC (P.ν (N + t)) (P.ε (N + t)) = false := by
    intro N hno t
    show G.isC (e' (N + t)).node (if (o.lspec c).next (e' (N + t)) (e' (N + t + 1)) then
        some (e' (N + t + 1)).edge else none) = false
    split
    · rename_i hn
      cases hb : o.flag c i (e' (N + t)).node (e' (N + t + 1)).edge
      · exact hb
      · exact absurd ⟨t, hn, hb⟩ hno
    · rfl
  have hchk := hlive i (o.idx_complete i)
  have hcl := o.graph_closed c h i
  refine ⟨hw i fun N hq => Classical.byContradiction fun hno => ?_, fun hst => hsf i hst ?_⟩
  · exact LGraph.sound hcl hchk P hfP N (hC N hno) (fun t => Or.inr (hq t))
      (fun m => ⟨0, hq (m + 0)⟩)
  · intro N hq
    refine Classical.byContradiction fun hno => ?_
    rw [hst] at hchk
    exact LGraph.sound hcl hchk P hfP N (hC N hno) (fun _ => Or.inl rfl) hq

/-- **Refinement of fair specs.** The helpful actions are fair actions of the concrete spec
    (strongly fair ones in `sfair`), each weakly fair abstract action is some `A i`, and each
    strongly fair one is some `A i` marked `strong`. -/
theorem refines_spec (h : o.check c = true)
    (hH : ∀ k, (o.sf k = false → o.H k ∈ o.concrete.fair ∨ o.H k ∈ o.concrete.sfair) ∧
      (o.sf k = true → o.H k ∈ o.concrete.sfair))
    (hA : ∀ a, a ∈ o.abstract.fair → ∃ i, o.A i = a)
    (hAs : ∀ a, a ∈ o.abstract.sfair → ∃ i, o.A i = a ∧ c.strong i = true)
    (e : exec σ) (he : o.concrete.behaviors e) :
    ∃ ea, o.abstract.behaviors ea ∧
      ∃ f, StutterExpands f (fun n => o.obs_a (ea n)) (fun k => o.obs_c (e k)) := by
  obtain ⟨hs, hwf, hsf⟩ := he
  obtain ⟨ea, hea, hx, hA'⟩ := o.refines c h e hs fun k => by
    cases hk : o.sf k with
    | true => exact hsf _ ((hH k).2 hk)
    | false =>
      show weak_fairness _ e
      rcases (hH k).1 hk with h1 | h1
      · exact hwf _ h1
      · exact wf_of_sf (hsf _ h1)
  refine ⟨ea, ⟨hea, fun a ha => ?_, fun a ha => ?_⟩, hx⟩
  · obtain ⟨i, rfl⟩ := hA a ha; exact (hA' i).1
  · obtain ⟨i, rfl, hi⟩ := hAs a ha; exact (hA' i).2 hi

end LiveOracle

/-! ### Examples, checked by `decide` -/

/-- `tp3` with `WF(flip3) ∧ WF(incr3)` against `tick3` with `WF(⟨tick⟩_id)`. -/
def tp3F : FairSpec (Nat × Bool) := { tp3 with fair := [flip3, incr3] }
def tick3F : FairSpec Nat := { tick3 with fair := [angle tick3.next id] }

def tp3Live : LiveOracle (Nat × Bool) Nat Nat Unit Bool where
  concrete := tp3F
  abstract := tick3F
  obs_c := fun s => s.1
  obs_a := fun a => a
  A := fun _ => angle tick3.next id
  inits := [(0, false)]
  inits_complete := fun s h => by simp [tp3F, tp3] at h; simp [h]
  succ := fun s => if s.2 then [((s.1 + 1) % 3, false)] else [(s.1, true)]
  succ_complete := fun s s' h => by
    rcases h with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> simp [h1]
  initB := fun a => a == 0
  initB_sound := fun a h => by simpa [tick3F, tick3] using h
  nextB := fun a b => b == (a + 1) % 3
  nextB_sound := fun a b h => by simpa [tick3F, tick3] using h
  idx := [()]
  idx_complete := fun i => by simp
  AB := fun _ a b => b == (a + 1) % 3 && b != a
  AB_sound := fun _ a b h => by
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
    exact ⟨h.1, h.2⟩
  enB := fun _ _ => true
  enB_complete := fun _ _ _ => rfl
  H := fun b => if b then incr3 else flip3
  sf := fun _ => false
  HB := fun b s s' => if b then s.2 && s' == ((s.1 + 1) % 3, false)
    else !s.2 && s' == (s.1, true)
  HB_complete := fun b s s' h => by
    cases b
    · obtain ⟨h1, rfl⟩ := h; simp [h1]
    · obtain ⟨h1, rfl⟩ := h; simp [h1]
  HenB := fun b s => if b then s.2 else !s.2
  HenB_sound := fun b s h => by
    cases b
    · exact ⟨(s.1, true), by simpa using h, rfl⟩
    · exact ⟨((s.1 + 1) % 3, false), by simpa using h, rfl⟩

/-- Node `n` is `(n / 2, n odd)`. `Q` holds everywhere; the `C` edges are the increments,
    found from the segments. Rank 1 before the flip (helper `flip3`), 0 after (`incr3`). -/
def tp3LCert : LCert (Nat × Bool) Nat Unit Bool where
  size := 6
  st := fun n => (n / 2, n % 2 == 1)
  rep := fun n => n / 2
  ini := fun _ => 0
  tgt := fun n _ => (n + 1) % 6
  seg := fun n _ => [n / 2, (n + 1) % 6 / 2]
  wit := fun _ _ _ => 0
  q := fun _ _ => true
  strong := fun _ => false
  depth := 1
  lv := fun _ n => [(if n % 2 == 1 then 0 else 1, some (n % 2 == 1))]

theorem tp3Live_check : tp3Live.check tp3LCert = true := by decide

theorem tp3_live_spec (e : exec (Nat × Bool)) (he : tp3F.behaviors e) :
    ∃ ea, tick3F.behaviors ea ∧ ∃ f, StutterExpands f (fun n => ea n) (fun k => (e k).1) :=
  tp3Live.refines_spec tp3LCert tp3Live_check
    (fun k => ⟨fun _ => Or.inl (by cases k <;> simp [tp3Live, tp3F]), fun h => by cases h⟩)
    (fun a ha => ⟨(), by
      have : a = angle tick3.next id := by simpa [tp3Live, tick3F] using ha
      exact this.symm⟩)
    (fun a ha => by simp [tp3Live, tick3F] at ha) e he

/-- Toggle/finish: `WF(toggle) ∧ SF(finish)` against an abstract spec with `SF` of its
    action. `Q` (not done) is a node bit; the `C` edge is the one into the done node. -/
def sfcF : FairSpec (Bool × Bool) := { sfc with fair := [toggle], sfair := [finish] }
def sfaF : FairSpec Bool := { sfa with sfair := [sfa.next] }

def sfLive : LiveOracle (Bool × Bool) Bool Bool Unit Bool where
  concrete := sfcF
  abstract := sfaF
  obs_c := fun s => s.2
  obs_a := fun a => a
  A := fun _ => sfa.next
  inits := [(false, false)]
  inits_complete := fun s h => by simp [sfcF, sfc] at h; simp [h]
  succ := fun s => if s.2 then [] else if s.1 then [(false, false), (true, true)]
    else [(true, false)]
  succ_complete := fun s s' h => by
    obtain ⟨b, d⟩ := s
    rcases h with ⟨h1, rfl⟩ | ⟨h1, h2, rfl⟩
    · simp only at h1; subst h1; cases b <;> simp
    · simp only at h1 h2; subst h1; subst h2; simp
  initB := fun a => !a
  initB_sound := fun a h => by simpa [sfaF, sfa] using h
  nextB := fun a b => !a && b
  nextB_sound := fun a b h => by simpa [sfaF, sfa] using h
  idx := [()]
  idx_complete := fun i => by simp
  AB := fun _ a b => !a && b
  AB_sound := fun _ a b h => by simpa [sfa] using h
  enB := fun _ a => !a
  enB_complete := fun _ a h => by obtain ⟨_, h1, _⟩ := h; simp [h1]
  H := fun k => if k then finish else toggle
  sf := fun k => k
  HB := fun k s s' => if k then s.1 && !s.2 && s' == (true, true)
    else !s.2 && s' == (!s.1, false)
  HB_complete := fun k s s' h => by
    cases k
    · obtain ⟨h1, rfl⟩ := h; simp [h1]
    · obtain ⟨h1, h2, rfl⟩ := h; simp [h1, h2]
  HenB := fun k s => if k then s.1 && !s.2 else !s.2
  HenB_sound := fun k s h => by
    cases k
    · exact ⟨(!s.1, false), by simpa using h, rfl⟩
    · simp only [ite_true, Bool.and_eq_true, Bool.not_eq_true'] at h
      exact ⟨(true, true), h.1, h.2, rfl⟩

/-- Nodes `0 = (false, false)`, `1 = (true, false)`, `2 = (true, true)`. -/
def sfLCert : LCert (Bool × Bool) Bool Unit Bool where
  size := 3
  st := fun n => match n with
    | 0 => (false, false)
    | 1 => (true, false)
    | _ => (true, true)
  rep := fun n => match n with
    | 0 => false
    | 1 => false
    | _ => true
  ini := fun _ => 0
  tgt := fun n k => match n, k with
    | 0, _ => 1
    | 1, 0 => 0
    | _, _ => 2
  seg := fun n k => match n, k with
    | 1, 1 => [false, true]
    | 2, _ => [true, true]
    | _, _ => [false, false]
  wit := fun _ _ _ => 0
  q := fun _ n => n != 2
  strong := fun _ => true
  depth := 2
  lv := fun _ n => match n with
    | 0 => [(0, some true), (0, some false)]
    | 1 => [(0, some true)]
    | _ => [(0, none)]

theorem sfLive_check : sfLive.check sfLCert = true := by decide

/-- Not vacuous: with `finish` only weakly fair, the same certificate is rejected. -/
theorem sfLive_needs_strong : ({ sfLive with sf := fun _ => false } : LiveOracle _ _ _ _ _).check
    sfLCert = false := by decide

theorem sf_live_spec (e : exec (Bool × Bool)) (he : sfcF.behaviors e) :
    ∃ ea, sfaF.behaviors ea ∧ ∃ f, StutterExpands f (fun n => ea n) (fun k => (e k).2) :=
  sfLive.refines_spec sfLCert sfLive_check
    (fun k => by cases k <;> simp [sfLive, sfcF])
    (fun a ha => by simp [sfLive, sfaF, sfa] at ha)
    (fun a ha => ⟨(), by
      have : a = sfa.next := by simpa [sfLive, sfaF] using ha
      exact this.symm, rfl⟩) e he

/-! ### Weak pairs need no in-segment clause, strong pairs do

The concrete spec toggles a bit, which is the observation. The abstract spec cycles
`0 → 1 → 2 → 0`, where `0` and `1` show the bit clear and `2` shows it set, and
`A := 1 → 3` leaves the cycle for a state with a third observation. The concrete step
`false → true` is matched by the segment `[0, 1, 2]`: `A` is enabled inside it and at no
matched state.

- `WF(A)` holds on the abstract side, since `A` is never continuously enabled. The
  certificate with `Q` false at both nodes passes as a weak pair (`gapLive_check`,
  `gap_live_spec`).
- `SF(A)` does not: every abstract behavior that shows the toggling passes `1` infinitely
  often and never takes `A` (`gap_no_sf`). So the conclusion of `FairObsSim.refines` for
  strong fairness needs `SF i`, and a checker without the in-segment clause for strong
  pairs would be unsound. The same certificate marked `strong` is rejected
  (`gapLive_strong_rejected`), and by that clause alone: the graph check passes
  (`gapLive_strong_graph`). -/

def gapC : FairSpec Bool where
  init := fun s => s = false
  next := fun s s' => s' = !s
  fair := [fun s s' => s' = !s]
def gapBump : action Nat := fun a b => a = 1 ∧ b = 3
def gapA : FairSpec Nat where
  init := fun a => a = 0
  next := fun a b => (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨ gapBump a b
  fair := [gapBump]
def gapObsC (s : Bool) : Nat := if s then 1 else 0
def gapObsA (a : Nat) : Nat := if a = 2 then 1 else if a ≤ 1 then 0 else 2

def gapLive : LiveOracle Bool Nat Nat Unit Unit where
  concrete := gapC
  abstract := gapA
  obs_c := gapObsC
  obs_a := gapObsA
  A := fun _ => gapBump
  inits := [false]
  inits_complete := fun s h => by simp [gapC] at h; simp [h]
  succ := fun s => [!s]
  succ_complete := fun s s' h => by simp [gapC] at h; simp [h]
  initB := fun a => a == 0
  initB_sound := fun a h => by simpa [gapA] using h
  nextB := fun a b => (a == 0 && b == 1) || (a == 1 && b == 2) || (a == 2 && b == 0)
  nextB_sound := fun a b h => by
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    show (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨ gapBump a b
    rcases h with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  idx := [()]
  idx_complete := fun i => by simp
  AB := fun _ a b => a == 1 && b == 3
  AB_sound := fun _ a b h => by simpa [gapBump] using h
  enB := fun _ a => a == 1
  enB_complete := fun _ a h => by obtain ⟨_, h1, _⟩ := h; simp [h1]
  H := fun _ s s' => s' = !s
  sf := fun _ => false
  HB := fun _ s s' => s' == !s
  HB_complete := fun _ s s' h => by simp [h]
  HenB := fun _ _ => true
  HenB_sound := fun _ s _ => ⟨!s, rfl⟩

/-- Node `0` is `false` at abstract `0`; node `1` is `true` at abstract `2`. -/
def gapCert : LCert Bool Nat Unit Unit where
  size := 2
  st := fun n => n == 1
  rep := fun n => if n = 1 then 2 else 0
  ini := fun _ => 0
  tgt := fun n _ => if n = 0 then 1 else 0
  seg := fun n _ => if n = 0 then [0, 1, 2] else [2, 0]
  wit := fun _ _ _ => 0
  q := fun _ _ => false
  strong := fun _ => false
  depth := 1
  lv := fun _ _ => [(0, none)]

theorem gapLive_check : gapLive.check gapCert = true := by decide

theorem gapLive_strong_rejected :
    gapLive.check { gapCert with strong := fun _ => true } = false := by decide

/-- Marked strong, the certificate fails only the in-segment clause. -/
theorem gapLive_strong_graph :
    (gapLive.graph gapCert ()).check gapLive.sf true (gapCert.lv ()) gapCert.depth = true := by
  decide

theorem gap_live_spec (e : exec Bool) (he : gapC.behaviors e) :
    ∃ ea, gapA.behaviors ea ∧
      ∃ f, StutterExpands f (fun n => gapObsA (ea n)) (fun k => gapObsC (e k)) :=
  gapLive.refines_spec gapCert gapLive_check
    (fun _ => ⟨fun _ => Or.inl List.mem_cons_self, fun h => by cases h⟩)
    (fun a ha => ⟨(), by
      have : a = gapBump := by simpa [gapLive, gapA] using ha
      exact this.symm⟩)
    (fun a ha => by simp [gapLive, gapA] at ha) e he

/-- On the way from a state other than `2` to `2`, the abstract spec passes `1`. -/
theorem gap_pass {ea : exec Nat}
    (hstep : ∀ n, gapA.next (ea n) (ea (n + 1)) ∨ ea n = ea (n + 1)) (a : Nat) :
    ∀ d, ea a ≠ 2 → ea (a + d) = 2 → ∃ t, t < d ∧ ea (a + t) = 1
  | 0, h0, h2 => absurd h2 h0
  | d + 1, h0, h2 => by
    by_cases hd : ea (a + d) = 2
    · obtain ⟨t, ht, h1⟩ := gap_pass hstep a d h0 hd
      exact ⟨t, by omega, h1⟩
    · refine ⟨d, by omega, ?_⟩
      have hs := hstep (a + d)
      rw [show a + d + 1 = a + (d + 1) by omega, h2] at hs
      rcases hs with (⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩) | h
      · cases h
      · exact h
      · cases h
      · cases h
      · exact absurd h hd

/-- **Strong fairness does not transfer here.** The toggling behavior is a fair behavior
    of `gapC`, and no abstract behavior that shows it is strongly fair in `gapBump`. -/
theorem gap_no_sf : ∃ e, gapC.behaviors e ∧ ∀ ea f, gapA.toSpec.safety_stutter ea →
    StutterExpands f (fun n => gapObsA (ea n)) (fun k => gapObsC (e k)) →
    ¬ strong_fairness gapBump ea := by
  refine ⟨fun t => t % 2 == 1, ⟨⟨rfl, always_action_iff.mpr fun t => Or.inl ?_⟩,
    fun a ha => ?_, fun a ha => by cases ha⟩, fun ea f ⟨_, hstep⟩ ⟨hf0, hf, hfx, hblk⟩ hsf => ?_⟩
  · show ((t + 1) % 2 == 1) = !(t % 2 == 1)
    rcases Nat.mod_two_eq_zero_or_one t with h | h <;> simp [Nat.add_mod, h]
  · have : a = fun s s' => s' = !s := List.mem_singleton.mp ha
    subst this
    refine wf_iff.mpr fun n _ => ⟨0, ?_⟩
    show ((n + 0 + 1) % 2 == 1) = !((n + 0) % 2 == 1)
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [Nat.add_mod, h]
  · have hstep := always_action_iff.mp hstep
    have hfx : ∀ k, gapObsA (ea (f k)) = gapObsC (k % 2 == 1) := hfx
    have hblk : ∀ k n, f k ≤ n → n < f (k + 1) →
        gapObsA (ea n) = gapObsC (k % 2 == 1) ∨ gapObsA (ea n) = gapObsC ((k + 1) % 2 == 1) :=
      fun k n h1 h2 => (hblk k n h1 h2).1
    -- Observations are `0` or `1`, so the abstract behavior stays in `{0, 1, 2}`.
    have hle : ∀ n, ea n ≤ 2 := by
      intro n
      obtain ⟨k, h1, h2⟩ := block_of hf0 hf n
      have hobs : gapObsA (ea n) ≤ 1 := by
        rcases hblk k n h1 h2 with h | h <;> rw [h] <;> simp only [gapObsC] <;> split <;> omega
      simp only [gapObsA] at hobs
      split at hobs
      · omega
      · split at hobs <;> omega
    have hge : ∀ k, k ≤ f k := by
      intro k
      induction k with
      | zero => omega
      | succ k ih => have := hf k; omega
    obtain ⟨t, h1, h3⟩ := sf_iff.mp hsf 0 fun m => by
      -- Between the matched points of steps `2m` and `2m + 1` the behavior passes `1`.
      have ha : ea (f (2 * m)) ≠ 2 := fun h => by
        have := hfx (2 * m)
        simp [gapObsA, gapObsC, h] at this
      have hb : ea (f (2 * m + 1)) = 2 := by
        have := hfx (2 * m + 1)
        simp only [gapObsA, gapObsC, show (2 * m + 1) % 2 = 1 by omega, beq_self_eq_true,
          ↓reduceIte] at this
        split at this
        · assumption
        · split at this <;> omega
      have hlt := hf (2 * m)
      obtain ⟨t, _, ht⟩ := gap_pass hstep (f (2 * m)) (f (2 * m + 1) - f (2 * m)) ha
        (by rwa [show f (2 * m) + (f (2 * m + 1) - f (2 * m)) = f (2 * m + 1) by omega])
      have := hge (2 * m)
      refine ⟨f (2 * m) + t - m, ?_⟩
      rw [show 0 + (m + (f (2 * m) + t - m)) = f (2 * m) + t by omega, ht]
      exact ⟨3, rfl, rfl⟩
    have := hle (0 + t + 1)
    omega

end LeslieSim
