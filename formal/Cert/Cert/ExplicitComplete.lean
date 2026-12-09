/-
Completeness of the explicit-graph certificate checker (`Explicit.lean`): a `World` has a
certificate that `certify` accepts exactly when its refinement holds (`certify_iff_refines`).

The refinement of a `World` is `World.Refines`, stated on the dumped graphs with no
certificate in sight: initial nodes map to initial nodes, every step from a reachable node
maps to a step or a stutter, there is an initial node, and along every fair path of the
concrete graph the image under the mapping is fair (weakly, or strongly where declared) in
every abstract fairness instance. `certify_complete` builds the certificate the emitter
builds (`tlc/emit.py`): one node per reachable concrete node with its image as representative,
one-step segments `[f s, f t]`, witness `0`, `Q` the enabledness of the instance at the
image, and the rankings that `LiveOracle.live_complete` yields, chosen classically. No
well-formedness of the dump is assumed: nodes are the reachable ones, whatever their
indices. Std only, Lean 4.36.
-/
import Cert.Explicit
import Cert.Sym

namespace TlcCert

open LeslieSim

/-! ### Generic lemmas -/

/-- **Fairness of an irreflexive action is insensitive to stuttering.** If `y` is `x` with
    stutters inserted (`StutterExpands`), fairness of `A` on `y` gives it on `x`. -/
theorem fairness_of_stutterExpands {τ : Type} {A : action τ} (hirr : ∀ a, ¬ A a a)
    {y x : exec τ} {g : Nat → Nat} (h : StutterExpands g y x) (strong : Bool)
    (hy : fairness strong A y) : fairness strong A x := by
  obtain ⟨g0, gs, gx, gb⟩ := h
  have gmono : ∀ a b, g a + b ≤ g (a + b) := by
    intro a b
    induction b with
    | zero => exact Nat.le_refl _
    | succ b ih =>
      have := gs (a + b)
      show g a + (b + 1) ≤ g (a + b + 1)
      omega
  have blk : ∀ N n, g N ≤ n → ∃ k, N ≤ k ∧ g k ≤ n ∧ n < g (k + 1) := by
    intro N n hn
    obtain ⟨k, h1, h2⟩ := block_of g0 gs n
    refine ⟨k, Classical.byContradiction fun hk => ?_, h1, h2⟩
    have := gmono (k + 1) (N - (k + 1))
    rw [show k + 1 + (N - (k + 1)) = N by omega] at this
    omega
  have stepA : ∀ k n, g k ≤ n → n < g (k + 1) → A (y n) (y (n + 1)) → A (x k) (x (k + 1)) := by
    intro k n h1 h2 hA
    obtain ⟨hor, hkeep⟩ := gb k n h1 h2
    have hyn : y n = x k := by
      rcases hor with h | h
      · exact h
      · rw [hkeep h, ← h] at hA
        exact absurd hA (hirr _)
    have hyn1 : y (n + 1) = x (k + 1) := by
      by_cases h3 : n + 1 < g (k + 1)
      · rcases (gb k (n + 1) (by omega) h3).1 with h | h
        · rw [h, hyn] at hA
          exact absurd hA (hirr _)
        · exact h
      · have : n + 1 = g (k + 1) := by omega
        rw [this]
        exact gx (k + 1)
    rw [hyn, hyn1] at hA
    exact hA
  have enab : ∀ k n, g k ≤ n → n < g (k + 1) → enabled A (x k) → enabled A (x (k + 1)) →
      enabled A (y n) := by
    intro k n h1 h2 e1 e2
    rcases (gb k n h1 h2).1 with h | h <;> rw [h] <;> assumption
  have fin : ∀ N t, A (y (g N + t)) (y (g N + t + 1)) → ∃ t, A (x (N + t)) (x (N + t + 1)) := by
    intro N t ht
    obtain ⟨k, hk, h1, h2⟩ := blk N (g N + t) (by omega)
    refine ⟨k - N, ?_⟩
    rw [show N + (k - N) = k by omega]
    exact stepA k _ h1 h2 ht
  cases strong with
  | false =>
    have hy : weak_fairness A y := hy
    show weak_fairness A x
    refine wf_iff.mpr fun N hen => ?_
    obtain ⟨t, ht⟩ := wf_iff.mp hy (g N) fun m => by
      obtain ⟨k, hk, h1, h2⟩ := blk N (g N + m) (by omega)
      have e1 := hen (k - N)
      rw [show N + (k - N) = k by omega] at e1
      have e2 := hen (k + 1 - N)
      rw [show N + (k + 1 - N) = k + 1 by omega] at e2
      exact enab k _ h1 h2 e1 e2
    exact fin N t ht
  | true =>
    have hy : strong_fairness A y := hy
    show strong_fairness A x
    refine sf_iff.mpr fun N hen => ?_
    obtain ⟨t, ht⟩ := sf_iff.mp hy (g N) fun m => by
      obtain ⟨t, ht⟩ := hen m
      have := gmono N (m + t)
      refine ⟨g (N + (m + t)) - g N - m, ?_⟩
      rw [show g N + (m + (g (N + (m + t)) - g N - m)) = g (N + (m + t)) by omega, gx]
      exact ht
    exact fin N t ht

/-- A one-step segment passes `segCheck`. -/
theorem segCheck_pair {τ O : Type} [DecidableEq τ] [DecidableEq O] (nextB : τ → τ → Bool)
    (obs : τ → O) (a b : τ) (h : nextB a b = true ∨ a = b) :
    segCheck nextB (fun a b => decide (a = b)) (fun a b => decide (obs a = obs b)) a b [a, b]
      = true := by
  rcases h with h | h
  · simp [segCheck, List.range_succ, h]
  · subst h
    simp [segCheck, List.range_succ]

/-- With the identity observation, a segment from `a` to `c` is one step or none. -/
theorem seg_step {τ : Type} {next : action τ} {obs : τ → τ} (hobs : ∀ x, obs x = x)
    {a c : τ} {m : Nat} {g : Nat → τ} (h : Seg next obs a c m g) : next a c ∨ c = a := by
  obtain ⟨-, h0, hm, hst, ho, hkeep⟩ := h
  simp only [hobs] at ho hkeep
  have key : ∀ j, j ≤ m → g j = a ∨ (g j = c ∧ next a c) := by
    intro j
    induction j with
    | zero => exact fun _ => Or.inl h0
    | succ j ih =>
      intro hj
      rcases ih (by omega) with h1 | ⟨h1, h2⟩
      · rcases ho (j + 1) hj with h3 | h3
        · exact Or.inl h3
        · rcases hst j (by omega) with h4 | h4
          · rw [h1, h3] at h4
            exact Or.inr ⟨h3, h4⟩
          · exact Or.inl (h4 ▸ h1)
      · exact Or.inr ⟨hkeep j (by omega) h1, h2⟩
  rcases key m (Nat.le_refl _) with h1 | ⟨-, h2⟩
  · exact Or.inr (hm ▸ h1)
  · exact Or.inl h2

/-- The graph check reads the ranking only at the nodes of the graph. -/
theorem check_congr {κ : Type} [DecidableEq κ] {G : LGraph κ} (hG : G.Closed) {sf : κ → Bool}
    {strong : Bool} {lv lv' : Nat → List (Level κ)} {depth : Nat}
    (h : ∀ n, n < G.size → lv n = lv' n) (hc : G.check sf strong lv' depth = true) :
    G.check sf strong lv depth = true := by
  simp only [LGraph.check, List.all_eq_true, List.mem_range, Bool.and_eq_true] at hc ⊢
  intro n hn
  obtain ⟨h1, h2⟩ := hc n hn
  refine ⟨?_, fun j hj => ?_⟩
  · unfold LGraph.nodeOK at h1 ⊢
    rw [h n hn]
    exact h1
  · have h3 := h2 j hj
    unfold LGraph.edgeOK at h3 ⊢
    rw [h n hn, h _ (hG n hn j hj)]
    exact h3

theorem le_foldr_max {l : List Nat} {s : Nat} (h : s ∈ l) : s ≤ l.foldr max 0 := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

/-! ### The refinement of a `World` -/

namespace EGraph

theorem next_lt {g : EGraph} {s t : Nat} (h : t ∈ g.next s) : s < g.succ.size :=
  Classical.byContradiction fun hs => by
    have : g.succ.getD s #[] = #[] := by simp [Array.getD, hs]
    simp [next, out, this] at h

/-- A bound on every node that is initial or the target of an edge. -/
def bound (g : EGraph) : Nat :=
  (g.init.toList ++ (List.range g.succ.size).flatMap g.next).foldr max 0 + 1

end EGraph

namespace World

variable (w : World)

/-- The nodes of the concrete graph that its paths visit. -/
inductive Reachable : Nat → Prop
  | init {s : Nat} : w.concrete.init s → Reachable s
  | step {s t : Nat} : Reachable s → w.concrete.next s t → Reachable t

/-- **The refinement that a certificate certifies**, on the dumped graphs alone.
    - `init`: the image of an initial concrete node is an initial abstract node;
    - `step`: a step from a reachable concrete node maps to an abstract step or a stutter;
    - `nonempty`: the concrete graph has an initial node;
    - `live`: along every path of the concrete graph (`Init ∧ □[Next]`) in which each
      concrete fairness instance holds, weakly or strongly as declared, the image path is
      fair in every abstract fairness instance: `WF`, and `SF` where declared strong. The
      abstract instances are `<A>` actions, so stutters of the image do not count. -/
structure Refines : Prop where
  init : ∀ s, w.concrete.init s → w.abstract.init (w.f s)
  step : ∀ s t, w.Reachable s → w.concrete.next s t →
    w.abstract.next (w.f s) (w.f t) ∨ w.f t = w.f s
  nonempty : w.c.init.size ≠ 0
  live : ∀ e : exec Nat, w.concrete.toSpec.safety_stutter e →
    (∀ k, fairness (w.sf k) (w.H k) e) →
    ∀ i : w.I, fairness w.spec[i].strong (w.A i) (fun t => w.f (e t))

theorem A_irrefl (i : w.I) (a : Nat) : ¬ w.A i a a := by
  simp [World.A, EGraph.angleB]

theorem Reachable.lt {w : World} {s : Nat} (h : w.Reachable s) : s < w.c.bound := by
  have hm : s ∈ w.c.init.toList ++ (List.range w.c.succ.size).flatMap w.c.next := by
    cases h with
    | init h => exact List.mem_append_left _ h
    | @step p _ _ h =>
      exact List.mem_append_right _
        (List.mem_flatMap.2 ⟨p, List.mem_range.2 (EGraph.next_lt h), h⟩)
  exact Nat.lt_succ_of_le (le_foldr_max hm)

/-! ### The canonical certificate -/

/-- The reachable concrete nodes, in increasing order: the nodes of the certificate. -/
noncomputable def nodes : List Nat :=
  (List.range w.c.bound).filter fun s => @decide (w.Reachable s) (Classical.propDecidable _)

/-- The concrete node of certificate node `n`. -/
noncomputable def nd (n : Nat) : Nat := w.nodes.toArray.getD n 0

/-- The certificate node of a concrete node. -/
noncomputable def ix (s : Nat) : Nat := w.nodes.idxOf s

variable {w}

theorem mem_nodes {s : Nat} : s ∈ w.nodes ↔ w.Reachable s := by
  simp only [nodes, List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨h.lt, h⟩⟩

theorem nd_eq {n : Nat} (hn : n < w.nodes.length) : w.nd n = w.nodes[n] := by
  simp [nd, hn]

theorem nd_reach {n : Nat} (hn : n < w.nodes.length) : w.Reachable (w.nd n) := by
  rw [nd_eq hn]
  exact mem_nodes.1 (List.getElem_mem _)

theorem ix_lt {s : Nat} (h : w.Reachable s) : w.ix s < w.nodes.length :=
  List.idxOf_lt_length_of_mem (mem_nodes.2 h)

theorem nd_ix {s : Nat} (h : w.Reachable s) : w.nd (w.ix s) = s := by
  rw [nd_eq (ix_lt h)]
  exact List.getElem_idxOf _

theorem ix_nd {n : Nat} (hn : n < w.nodes.length) : w.ix (w.nd n) = n := by
  rw [nd_eq hn]
  exact List.Nodup.idxOf_getElem
    (List.Pairwise.filter _ List.nodup_range) n hn

variable (w)

/-- **The certificate of the emitter**, with the rankings `lv`: a node per reachable
    concrete node, its image as representative, one-step segments, witness `0`, and `Q` the
    enabledness of the abstract instance at the image. -/
noncomputable def canon (lv : w.I → Nat → List (Level w.K)) : File where
  st := w.nodes.toArray
  rep := (w.nodes.map w.f).toArray
  ini := (w.c.init.toList.map w.ix).toArray
  tgt := (w.nodes.map fun s => ((w.c.next s).map w.ix).toArray).toArray
  seg := (w.nodes.map fun s => ((w.c.next s).map fun t => [w.f s, w.f t]).toArray).toArray
  wit := #[]
  q := ((List.finRange w.spec.size).map fun i =>
    (w.nodes.map fun s => w.a.enabledB w.spec[i].labels (w.f s)).toArray).toArray
  levels := ((List.finRange w.spec.size).map fun i =>
    ((List.range w.nodes.length).map fun n =>
      (lv i n).map fun (r, h) => (r, h.map Fin.val)).toArray).toArray
  depth := w.nodes.length + 1

/-- The canonical certificate as the checker reads it. -/
noncomputable abbrev cc (lv : w.I → Nat → List (Level w.K)) : LCert Nat Nat w.I w.K :=
  (w.canon lv).lcert w

variable (lv : w.I → Nat → List (Level w.K))

theorem c_size : (w.cc lv).size = w.nodes.length := by
  simp [cc, File.lcert, canon]

theorem c_st (n : Nat) : (w.cc lv).st n = w.nd n := rfl

theorem c_rep {n : Nat} (hn : n < w.nodes.length) : (w.cc lv).rep n = w.f (w.nd n) := by
  rw [nd_eq hn]
  simp [cc, File.lcert, canon, hn]

theorem c_ini {k : Nat} (hk : k < w.c.init.toList.length) :
    (w.cc lv).ini k = w.ix w.c.init.toList[k] := by
  have hk' : k < w.c.init.size := by simpa using hk
  simp [cc, File.lcert, canon, hk']

theorem c_tgt {n : Nat} (hn : n < w.nodes.length) (s : Nat) (hs : w.nd n = s) {j : Nat}
    (hj : j < (w.c.next s).length) : (w.cc lv).tgt n j = w.ix (w.c.next s)[j] := by
  subst hs
  have e := nd_eq hn
  generalize w.nd n = s at hj e
  subst e
  simp [cc, File.lcert, canon, hn, hj]

theorem c_seg {n : Nat} (hn : n < w.nodes.length) (s : Nat) (hs : w.nd n = s) {j : Nat}
    (hj : j < (w.c.next s).length) :
    (w.cc lv).seg n j = [w.f s, w.f (w.c.next s)[j]] := by
  subst hs
  have e := nd_eq hn
  generalize w.nd n = s at hj e
  subst e
  simp [cc, File.lcert, canon, hn, hj]

theorem c_wit (i : w.I) (n j : Nat) : (w.cc lv).wit i n j = 0 := by
  simp [cc, File.lcert, canon]

theorem c_q (i : w.I) {n : Nat} (hn : n < w.nodes.length) :
    (w.cc lv).q i n = w.a.enabledB w.spec[i].labels (w.f (w.nd n)) := by
  rw [nd_eq hn]
  simp [cc, File.lcert, canon, hn]

theorem c_lv (i : w.I) {n : Nat} (hn : n < w.nodes.length) : (w.cc lv).lv i n = lv i n := by
  have : ∀ l : List (Level w.K),
      (l.map fun (x : Nat × Option w.K) => (x.1, x.2.map Fin.val)).map (fun (x : Nat × Option Nat) =>
        (x.1, x.2.bind fun h => if hh : h < w.helpers.size then some (⟨h, hh⟩ : w.K) else none))
      = l := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      obtain ⟨r, h⟩ := a
      cases h with
      | none => simpa using ih
      | some k => simpa using ih
  simpa [cc, File.lcert, canon, hn] using this (lv i n)

theorem c_m {n : Nat} (hn : n < w.nodes.length) {j : Nat}
    (hj : j < (w.c.next (w.nd n)).length) : (w.cc lv).m n j = 1 := by
  simp [LCert.m, c_seg w lv hn _ rfl hj]

theorem c_g0 {n : Nat} (hn : n < w.nodes.length) {j : Nat}
    (hj : j < (w.c.next (w.nd n)).length) : (w.cc lv).g n j 0 = w.f (w.nd n) := by
  simp [LCert.g, c_seg w lv hn _ rfl hj]

theorem c_g1 {n : Nat} (hn : n < w.nodes.length) {j : Nat}
    (hj : j < (w.c.next (w.nd n)).length) :
    (w.cc lv).g n j 1 = w.f (w.c.next (w.nd n))[j] := by
  simp [LCert.g, c_seg w lv hn _ rfl hj]

/-- The safety part of the check passes on the canonical certificate, by `init` and `step`
    of the refinement. -/
theorem canon_safe (hinit : ∀ s, w.concrete.init s → w.abstract.init (w.f s))
    (hstep : ∀ s t, w.Reachable s → w.concrete.next s t →
      w.abstract.next (w.f s) (w.f t) ∨ w.f t = w.f s) :
    w.oracle.safeOK (w.cc lv) = true := by
  simp only [LiveOracle.safeOK, Bool.and_eq_true, List.all_eq_true, List.mem_range]
  refine ⟨LiveSymOn.allIdx_of_get fun k hk => ?_, fun n hn => ?_⟩
  · have hk' : k < w.c.init.toList.length := hk
    have hm : w.c.init.toList[k] ∈ w.c.init.toList := List.getElem_mem _
    have hs : w.Reachable w.c.init.toList[k] := .init hm
    simp only [LiveOracle.checkInit, Bool.and_eq_true, decide_eq_true_eq, Nat.zero_add]
    rw [c_ini w lv hk', c_size, c_st, c_rep w lv (ix_lt hs), nd_ix hs]
    exact ⟨⟨ix_lt hs, rfl⟩, List.elem_iff.2 (hinit _ hm)⟩
  · rw [c_size] at hn
    have hr := nd_reach hn
    simp only [LiveOracle.checkNode, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨?_, fun i _ => ?_⟩, LiveSymOn.allIdx_of_get fun j hj => ?_⟩
    · show w.f ((w.cc lv).st n) = (w.cc lv).rep n
      rw [c_st, c_rep w lv hn]
    · rw [c_q w lv i hn, c_rep w lv hn]
      show (!w.a.enabledB _ _ || w.a.enabledB _ _) = true
      cases w.a.enabledB w.spec[i].labels (w.f (w.nd n)) <;> rfl
    · have hj : j < (w.c.next (w.nd n)).length := hj
      have hm : (w.c.next (w.nd n))[j] ∈ w.c.next (w.nd n) := List.getElem_mem _
      have ht : w.Reachable (w.c.next (w.nd n))[j] := .step hr hm
      have e1 := c_tgt w lv hn _ rfl hj
      rw [Nat.zero_add]
      show w.oracle.checkEdge (w.cc lv) n j (w.c.next (w.nd n))[j] = true
      simp only [LiveOracle.checkEdge, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, fun i _ => ?_⟩
      · rw [e1, c_size]
        exact ix_lt ht
      · rw [e1, c_st, nd_ix ht]
      · rw [e1, c_seg w lv hn _ rfl hj, c_rep w lv hn, c_rep w lv (ix_lt ht), nd_ix ht]
        refine segCheck_pair _ _ _ _ ?_
        rcases hstep _ _ hr hm with h | h
        · exact Or.inl (List.elem_iff.2 h)
        · exact Or.inr h.symm
      · have : w.oracle.segFair (w.cc lv) i n j = true := by
          simp only [LiveOracle.segFair, List.all_eq_true, List.mem_range, c_m w lv hn hj]
          intro l hl
          have : l = 0 := by omega
          subst this
          rw [c_g0 w lv hn hj, c_q w lv i hn]
          show (!w.a.enabledB _ _ || w.a.enabledB _ _ || _ || _) = true
          cases w.a.enabledB w.spec[i].labels (w.f (w.nd n)) <;> rfl
        rw [this]
        exact Bool.or_true _

/-- Every node of the canonical certificate is reachable from an initial node. -/
theorem canon_reach (i : w.I) : ∀ n, n < (w.cc lv).size →
    (w.oracle.graph (w.cc lv) i).Reach
      (fun n => ∃ k, k < w.oracle.inits.length ∧ n = (w.cc lv).ini k) n := by
  have key : ∀ s, w.Reachable s → (w.oracle.graph (w.cc lv) i).Reach
      (fun n => ∃ k, k < w.oracle.inits.length ∧ n = (w.cc lv).ini k) (w.ix s) := by
    intro s hs
    induction hs with
    | init h =>
      obtain ⟨k, hk, hks⟩ := List.getElem_of_mem h
      refine .init ⟨k, hk, ?_⟩ ?_
      · rw [c_ini w lv hk, hks]
      · show w.ix _ < (w.cc lv).size
        rw [c_size]
        exact ix_lt (.init h)
    | @step s t hs hst ih =>
      obtain ⟨j, hj, hjt⟩ := List.getElem_of_mem hst
      have hd : j < (w.oracle.graph (w.cc lv) i).deg (w.ix s) := by
        show j < (w.c.next (w.nd (w.ix s))).length
        rw [nd_ix hs]
        exact hj
      have := LGraph.Reach.step ih hd
      have e : (w.oracle.graph (w.cc lv) i).tgt (w.ix s) j = w.ix t := by
        show (w.cc lv).tgt (w.ix s) j = w.ix t
        rw [c_tgt w lv (ix_lt hs) s (nd_ix hs) hj, hjt]
      rwa [e] at this
  intro n hn
  rw [c_size] at hn
  have := key _ (nd_reach hn)
  rwa [ix_nd hn] at this

/-- On the canonical certificate, fairness of the image in instance `i` is the lifted
    progress property of `i`. -/
theorem canon_prog (hs : w.oracle.safeOK (w.cc lv) = true) (i : w.I) (b : Bool)
    (e' : exec (LiveOracle.LSt Nat)) (he : (w.oracle.lspec (w.cc lv)).safety_stutter e')
    (hl : fairness b (w.A i) (fun t => w.f (e' t).s)) :
    w.oracle.LProp (w.cc lv) b i e' := by
  have hinv := LiveOracle.lspec_inv he
  have hstep := always_action_iff.mp he.2
  have hlt : ∀ t, (e' t).node < w.nodes.length := fun t => c_size w lv ▸ (hinv t).1
  have hst : ∀ t, w.nd (e' t).node = (e' t).s := fun t => (hinv t).2
  have hQ : ∀ t, LiveOracle.LQ (w.cc lv) i (e' t) → enabled (w.A i) (w.f (e' t).s) := by
    intro t hq
    have hq : (w.cc lv).q i (e' t).node = true := hq
    rw [c_q w lv i (hlt t), hst t] at hq
    exact (w.a.enabledB_iff _ _).1 hq
  have hC : ∀ t, w.A i (w.f (e' t).s) (w.f (e' (t + 1)).s) →
      w.oracle.LC (w.cc lv) i (e' t) (e' (t + 1)) := by
    intro t hA
    rcases hstep t with hn | heq
    · refine ⟨hn, ?_⟩
      obtain ⟨-, hj, -, hy⟩ := hn
      have hj' : (e' (t + 1)).edge < (w.c.next (w.nd (e' t).node)).length := hj
      have h3 : (w.c.next (w.nd (e' t).node))[(e' (t + 1)).edge] = (e' (t + 1)).s := by
        have := (LiveOracle.safe_edge hs (hinv t).1 hj).2.2
        rw [← hy] at this
        exact this.symm.trans (hinv (t + 1)).2
      simp only [LiveOracle.flag, c_wit, c_m w lv (hlt t) hj', Bool.and_eq_true,
        decide_eq_true_eq, Nat.zero_add]
      refine ⟨Nat.one_pos, ?_⟩
      rw [c_g0 w lv (hlt t) hj', c_g1 w lv (hlt t) hj', h3, hst t]
      exact hA
    · rw [← heq] at hA
      exact absurd hA (w.A_irrefl i _)
  cases b with
  | false =>
    have hl : weak_fairness (w.A i) (fun t => w.f (e' t).s) := hl
    show Progress _ _ _
    intro N hq
    obtain ⟨t, ht⟩ := wf_iff.mp hl N fun m => hQ _ (hq m)
    exact ⟨t, hC _ ht⟩
  | true =>
    have hl : strong_fairness (w.A i) (fun t => w.f (e' t).s) := hl
    show SProgress _ _ _
    intro N hq
    obtain ⟨t, ht⟩ := sf_iff.mp hl N fun m => by
      obtain ⟨t, ht⟩ := hq m
      exact ⟨t, hQ _ ht⟩
    exact ⟨t, hC _ ht⟩

end World

/-! ### Completeness -/

/-- **Completeness of `certify`.** If the refinement of the `World` holds (`World.Refines`),
    some certificate passes: the canonical one (`World.canon`), with rankings from
    `LiveOracle.live_complete`. No well-formedness of the dump is assumed. -/
theorem certify_complete (w : World) (R : w.Refines) : ∃ F : File, certify w F = true := by
  let lv0 : w.I → Nat → List (Level w.K) := fun _ _ => []
  have hs0 := w.canon_safe lv0 R.init R.step
  have hlv : ∀ i : w.I, ∃ lv : Nat → List (Level w.K),
      (w.oracle.graph (w.cc lv0) i).check w.oracle.sf w.spec[i].strong lv
        ((w.cc lv0).size + 1) = true := fun i =>
    LiveOracle.live_complete hs0 w.exact i _ (w.canon_reach lv0 i) fun e' he hc hf =>
      w.canon_prog lv0 hs0 i _ e' he (R.live _ hc hf i)
  let lv : w.I → Nat → List (Level w.K) := fun i => Classical.choose (hlv i)
  refine ⟨w.canon lv, (certify_iff w _).2 ⟨?_, R.nonempty⟩⟩
  have hs := w.canon_safe lv R.init R.step
  have hs' := hs
  simp only [LiveOracle.safeOK, Bool.and_eq_true] at hs'
  simp only [LiveOracle.check, Bool.and_eq_true]
  refine ⟨hs', List.all_eq_true.2 fun i _ => ?_⟩
  have h := Classical.choose_spec (hlv i)
  exact check_congr (LiveOracle.safe_closed hs i)
    (fun n hn => w.c_lv lv i ((w.c_size lv) ▸ hn)) h

/-- **The converse: a pass gives the refinement.** `init` and `step` from the safety part
    of the check, `nonempty` from the non-vacuity check, `live` from `certify_sound`. -/
theorem refines_of_certify (w : World) (F : File) (h : certify w F = true) : w.Refines := by
  have hs := LiveOracle.safeOK_of_check _ _ (certify_check h)
  have hobs : ∀ n, n < (F.lcert w).size → w.f ((F.lcert w).st n) = (F.lcert w).rep n := by
    intro n hn
    have := LiveOracle.safe_node hs hn
    simp only [LiveOracle.checkNode, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.1.1
  have hnode : ∀ s, w.Reachable s → ∃ n, n < (F.lcert w).size ∧ (F.lcert w).st n = s := by
    intro s hr
    induction hr with
    | init h0 =>
      obtain ⟨k, hk, hks⟩ := List.getElem_of_mem (w.oracle.inits_complete _ h0)
      obtain ⟨hlt, hst, -⟩ := LiveOracle.safe_init hs hk
      exact ⟨_, hlt, hst.trans hks⟩
    | step _ hst ih =>
      obtain ⟨n, hn, rfl⟩ := ih
      obtain ⟨j, hj, hjt⟩ := List.getElem_of_mem (w.oracle.succ_complete _ _ hst)
      obtain ⟨-, hlt, h3⟩ := LiveOracle.safe_edge hs hn hj
      exact ⟨_, hlt, h3.trans hjt⟩
  refine ⟨fun s h0 => ?_, fun s t hr hst => ?_, certify_init w F h, fun e he hf i => ?_⟩
  · obtain ⟨k, hk, hks⟩ := List.getElem_of_mem (w.oracle.inits_complete _ h0)
    obtain ⟨hlt, hst, hB⟩ := LiveOracle.safe_init hs hk
    rw [← hobs _ hlt, hst, hks] at hB
    exact w.oracle.initB_sound _ hB
  · obtain ⟨n, hn, rfl⟩ := hnode s hr
    obtain ⟨j, hj, hjt⟩ := List.getElem_of_mem (w.oracle.succ_complete _ _ hst)
    obtain ⟨hce, hlt, h3⟩ := LiveOracle.safe_edge hs hn hj
    simp only [LiveOracle.checkEdge, Bool.and_eq_true, decide_eq_true_eq] at hce
    have hseg := seg_step (obs := w.oracle.obs_a) (fun _ => rfl)
      (segCheck_sound w.oracle.nextB_sound (fun a b h => by simpa using h)
        (fun a b => by simp) hce.1.2)
    rw [← hobs _ hn, ← hobs _ hlt, h3, hjt] at hseg
    exact hseg
  · obtain ⟨ea, -, ⟨g, hg⟩, hfair⟩ := certify_sound w F h e he hf
    refine fairness_of_stutterExpands (w.A_irrefl i) hg _ ?_
    have := hfair i
    generalize w.spec[i].strong = b at this
    cases b with
    | false => exact this.1
    | true => exact this.2 rfl

/-- **`certify` is sound and complete for the refinement of the dump.** A certificate that
    passes exists exactly when the `World`'s refinement holds. -/
theorem certify_iff_refines (w : World) : (∃ F : File, certify w F = true) ↔ w.Refines :=
  ⟨fun ⟨F, h⟩ => refines_of_certify w F h, certify_complete w⟩

end TlcCert
