/-
Machine closure of the concrete spec's fairness, from the certificate.

`LiveOracle.refines` concludes about the concrete behaviors in which every helpful action is
fair. `LiveOracle.nonvacuous` adds the check that makes this a statement about behaviors
that exist: the concrete spec has an initial state, and the certificate graph is machine
closed (`LGraph.mcB`, ClosureTest.lean; exact, `LGraph.mcB_iff`). With the safety part of
the check and exact tests:

- a pass gives machine closure of the concrete spec: every finite prefix of a behavior of
  `Init ∧ □[Next]` extends to a fair behavior (`fair_extension`), and a fair behavior exists
  (`refines_nonvacuous`);
- when every certificate node is reachable from an initial node, the test passes exactly
  when the concrete spec is machine closed (`fair_extension_iff`), so a failure is never an
  artefact of the graph. Reachability is itself tested (`LiveOracle.reachable`, forward
  passes, exact: `reachable_iff`), and on a pass of that test the hypothesis is discharged
  (`fair_extension_iff_reachable`). So the two tests together fail exactly on a model that
  is not machine closed, when every node is reachable (`not_closed_iff`).

Std only, Lean 4.36.
-/
import Cert.ClosureTest

namespace LeslieSim

universe u v w x y

set_option linter.unusedSectionVars false

variable {σ : Type u} {τ : Type v} {O : Type w} {ι : Type x} {κ : Type y}
  [DecidableEq σ] [DecidableEq τ] [DecidableEq O] [DecidableEq κ]

namespace LiveOracle
variable (o : LiveOracle σ τ O ι κ) (c : LCert σ τ ι κ)

/-- **The non-vacuity check**, for a list `ks` of all helpers: the concrete spec has an
    initial state, and its fairness is machine closed on the certificate graph. With `check`
    it makes `refines` a statement about at least one behavior (`refines_nonvacuous`), and
    about an extension of every finite run (`fair_extension`). -/
def nonvacuous (ks : List κ) : Bool := !o.inits.isEmpty && (o.fgraph c).mcB o.sf ks

variable {o c}

/-- Every state of a concrete behavior is the state of a certificate node. -/
theorem run_node (hs : o.safeOK c = true) {e : exec σ}
    (he : o.concrete.toSpec.safety_stutter e) : ∀ t, ∃ n, n < c.size ∧ c.st n = e t := by
  obtain ⟨hinit, hstep⟩ := he
  have hstep := always_action_iff.mp hstep
  intro t
  induction t with
  | zero =>
    obtain ⟨k, hk, hkx⟩ := List.getElem_of_mem (o.inits_complete _ hinit)
    obtain ⟨hlt, hst, -⟩ := safe_init hs hk
    exact ⟨_, hlt, hst.trans hkx⟩
  | succ t ih =>
    obtain ⟨n, hn, hst⟩ := ih
    rcases hstep t with hx | heq
    · rw [← hst] at hx
      obtain ⟨j, hj, hjx⟩ := List.getElem_of_mem (o.succ_complete _ _ hx)
      obtain ⟨-, hlt, h3⟩ := safe_edge hs hn hj
      exact ⟨_, hlt, h3.trans hjx⟩
    · exact ⟨n, hn, hst.trans heq⟩

/-- The states of a path of the certificate graph, after any finite run that ends at the
    path's first state, are a behavior; it is fair if the path is. -/
theorem path_extension (hs : o.safeOK c = true) (hx : o.Exact) (P : (o.fgraph c).Path)
    (hfair : P.Fair o.sf) (e₀ : exec σ) (he₀ : o.concrete.toSpec.safety_stutter e₀) (N : Nat)
    (h0 : c.st (P.ν 0) = e₀ N) :
    ∃ e, (∀ t, t ≤ N → e t = e₀ t) ∧ o.concrete.toSpec.safety_stutter e ∧
      ∀ k, fairness (o.sf k) (o.H k) e := by
  let e : exec σ := fun t => if t ≤ N then e₀ t else c.st (P.ν (t - N))
  have hpre : ∀ t, t ≤ N → e t = e₀ t := fun t ht => by simp only [e, ht, ↓reduceIte]
  have htail : ∀ d, e (N + d) = c.st (P.ν d) := by
    intro d
    by_cases hd : d = 0
    · subst hd; rw [h0]; exact hpre N (Nat.le_refl N)
    · simp only [e, show ¬ N + d ≤ N by omega, ↓reduceIte, Nat.add_sub_cancel_left]
  have hstep₀ := always_action_iff.mp he₀.2
  refine ⟨e, hpre, ⟨?_, always_action_iff.mpr fun t => ?_⟩, fun k => ?_⟩
  · show o.concrete.init (e 0)
    rw [hpre 0 (Nat.zero_le N)]; exact he₀.1
  · by_cases ht : t < N
    · rw [hpre t (by omega), hpre (t + 1) (by omega)]; exact hstep₀ t
    · obtain ⟨d, rfl⟩ : ∃ d, t = N + d := ⟨t - N, by omega⟩
      rw [htail d, show N + d + 1 = N + (d + 1) by omega, htail (d + 1)]
      exact path_step hs hx P d
  · refine fairness_iff_fairT.mpr (FairT.shift N (fun t => ?_) (fun t => ?_)
      (fairness_iff_fairT.mp (path_fair hx P hfair k)))
    · show enabled (o.H k) (e (N + t)) ↔ _
      rw [htail t]
    · show o.H k (e (N + t)) (e (N + t + 1)) ↔ _
      rw [htail t, show N + t + 1 = N + (t + 1) by omega, htail (t + 1)]

/-- **Machine closure of the concrete spec.** On a certificate whose safety part passes and
    whose graph passes the machine-closure test, with exact tests: every finite prefix of
    every behavior of `Init ∧ □[Next]` extends to a behavior in which each helpful action is
    fair, weakly or strongly as `sf` says. This is the fairness hypothesis of `refines`. -/
theorem fair_extension (hs : o.safeOK c = true) (hx : o.Exact) {ks : List κ}
    (hks : ∀ k, k ∈ ks) (hmc : (o.fgraph c).mcB o.sf ks = true) (e₀ : exec σ)
    (he₀ : o.concrete.toSpec.safety_stutter e₀) (N : Nat) :
    ∃ e, (∀ t, t ≤ N → e t = e₀ t) ∧ o.concrete.toSpec.safety_stutter e ∧
      ∀ k, fairness (o.sf k) (o.H k) e := by
  obtain ⟨n, hn, hst⟩ := run_node hs he₀ N
  obtain ⟨P, hP0, hfair⟩ := LGraph.mcB_sound (fgraph_closed hs) hks hmc n hn
  exact path_extension hs hx P hfair e₀ he₀ N (by rw [hP0]; exact hst)

/-- The concrete spec has a behavior in which every helpful action is fair. -/
theorem exists_fair (hs : o.safeOK c = true) (hx : o.Exact) {ks : List κ}
    (hks : ∀ k, k ∈ ks) (h : o.nonvacuous c ks = true) :
    ∃ e, o.concrete.toSpec.safety_stutter e ∧ ∀ k, fairness (o.sf k) (o.H k) e := by
  simp only [nonvacuous, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
  obtain ⟨s, hsm⟩ := List.exists_mem_of_ne_nil _ h.1
  obtain ⟨e, -, he, hf⟩ := fair_extension hs hx hks h.2 (fun _ => s)
    ⟨hx.inits_sound s hsm, always_action_iff.mpr fun _ => Or.inr rfl⟩ 0
  exact ⟨e, he, hf⟩

/-- **A passing certificate is not vacuous.** With `check` and `nonvacuous`, some behavior of
    the concrete spec satisfies the fairness hypothesis of `refines`, and so has the abstract
    behavior `refines` promises. -/
theorem refines_nonvacuous (h : o.check c = true) (hx : o.Exact) {ks : List κ}
    (hks : ∀ k, k ∈ ks) (hnv : o.nonvacuous c ks = true) :
    ∃ e, o.concrete.toSpec.safety_stutter e ∧ (∀ k, fairness (o.sf k) (o.H k) e) ∧
      ∃ ea, o.abstract.toSpec.safety_stutter ea ∧
        (∃ f, StutterExpands f (fun n => o.obs_a (ea n)) (fun k => o.obs_c (e k))) ∧
        ∀ i, weak_fairness (o.A i) ea ∧ (c.strong i = true → strong_fairness (o.A i) ea) := by
  obtain ⟨e, he, hf⟩ := exists_fair (safeOK_of_check o c h) hx hks hnv
  exact ⟨e, he, hf, o.refines c h e he hf⟩

/-! ### The converse: a failure of the test is a failure of the concrete spec -/

/-- A sequence of concrete steps from the state of node `n` follows a path of the
    certificate graph from `n`, on which every step of a helper is labelled one. -/
theorem behavior_path (hs : o.safeOK c = true) {e : exec σ}
    (hstep : ∀ t, o.concrete.next (e t) (e (t + 1)) ∨ e t = e (t + 1)) {n : Nat}
    (hn : n < c.size) (h0 : c.st n = e 0) :
    ∃ P : (o.fgraph c).Path, P.ν 0 = n ∧ (∀ t, c.st (P.ν t) = e t) ∧
      ∀ k t, o.H k (e t) (e (t + 1)) → (o.fgraph c).isH k (P.ν t) (P.ε t) = true := by
  -- From a node with the state `e i`, a step of the graph to a node with the state `e (i+1)`.
  have pick : ∀ i m, m < c.size → c.st m = e i → ∃ s : Option Nat, ∃ m',
      (o.fgraph c).Step m s m' ∧ m' < c.size ∧ c.st m' = e (i + 1) ∧
      ∀ k, o.H k (e i) (e (i + 1)) → (o.fgraph c).isH k m s = true := by
    intro i m hm hst
    rcases hstep i with hx | heq
    · rw [← hst] at hx
      obtain ⟨j, hj, hjx⟩ := List.getElem_of_mem (o.succ_complete _ _ hx)
      obtain ⟨-, hlt, h3⟩ := safe_edge hs hm hj
      refine ⟨some j, c.tgt m j, ⟨hj, rfl⟩, hlt, h3.trans hjx, fun k hH => ?_⟩
      show o.HB k (c.st m) (c.st (c.tgt m j)) = true
      rw [h3, hjx, hst]; exact o.HB_complete _ _ _ hH
    · refine ⟨none, m, rfl, hm, hst.trans heq, fun k hH => ?_⟩
      show o.HB k (c.st m) (c.st m) = true
      rw [hst]
      rw [← heq] at hH
      exact o.HB_complete _ _ _ hH
  obtain ⟨r, hP, hQ⟩ := dep_choice
    (P := fun i (x : Nat × Option Nat) => x.1 < c.size ∧ c.st x.1 = e i ∧
      (i = 0 → x.1 = n) ∧
      ∃ m', (o.fgraph c).Step x.1 x.2 m' ∧ m' < c.size ∧ c.st m' = e (i + 1) ∧
        ∀ k, o.H k (e i) (e (i + 1)) → (o.fgraph c).isH k x.1 x.2 = true)
    (Q := fun _ x y => (o.fgraph c).Step x.1 x.2 y.1)
    (by
      obtain ⟨s, h⟩ := pick 0 n hn h0
      exact ⟨(n, s), hn, h0, fun _ => rfl, h⟩)
    (fun i x ⟨_, _, _, m', hs', hm', hst', _⟩ => by
      obtain ⟨s, h⟩ := pick (i + 1) m' hm' hst'
      exact ⟨(m', s), hs', hm', hst', fun h => absurd h (by omega), h⟩)
  refine ⟨⟨fun t => (r t).1, fun t => (r t).2, (hP 0).1, hQ⟩, (hP 0).2.2.1 rfl,
    fun t => (hP t).2.1, fun k t hH => ?_⟩
  obtain ⟨-, -, -, -, -, -, -, h⟩ := hP t
  exact h k hH

/-- **If the concrete spec is machine closed, so is the certificate graph**, when every node
    is reachable from an initial node: a run to the node extends to a fair behavior, and the
    extension follows a fair path from the node. -/
theorem machineClosed_of_fair_extension (hs : o.safeOK c = true) (hx : o.Exact)
    (hreach : ∀ n, n < c.size →
      (o.fgraph c).Reach (fun n => ∃ k, k < o.inits.length ∧ n = c.ini k) n)
    (hext : ∀ e₀, o.concrete.toSpec.safety_stutter e₀ → ∀ N,
      ∃ e, (∀ t, t ≤ N → e t = e₀ t) ∧ o.concrete.toSpec.safety_stutter e ∧
        ∀ k, fairness (o.sf k) (o.H k) e) :
    (o.fgraph c).MachineClosed o.sf := by
  intro n hn
  have hcl := fgraph_closed hs
  -- A run to `n`: a path from an initial node that reaches `n` and stutters there.
  obtain ⟨P', d, ⟨k, hk, hini⟩, hP'⟩ := ((hreach n hn).extend hcl).2
    ⟨fun _ => n, fun _ => none, hn, fun _ => rfl⟩ rfl
  obtain ⟨e, hpre, he, hf⟩ := hext (fun t => c.st (P'.ν t))
    ⟨by
      show o.concrete.init (c.st (P'.ν 0))
      rw [hini, (safe_init hs hk).2.1]; exact hx.inits_sound _ (List.getElem_mem _),
     always_action_iff.mpr fun t => path_step hs hx P' t⟩ d
  have hd : c.st n = e (d + 0) := by
    have h1 : P'.ν d = n := (hP' 0).1
    have h2 : e d = c.st (P'.ν d) := hpre d (Nat.le_refl d)
    rw [h1] at h2
    exact h2.symm
  obtain ⟨P, hP0, hst, hH⟩ := behavior_path (e := fun t => e (d + t)) hs
    (fun t => always_action_iff.mp he.2 (d + t)) hn hd
  refine ⟨P, hP0, fun k => ?_⟩
  refine FairT.mono (fun t h => ?_) (fun t h => hH k t h)
    (FairT.drop d (fairness_iff_fairT.mp (hf k)))
  have h : o.HenB k (c.st (P.ν t)) = true := h
  rw [hst t] at h
  exact o.HenB_sound _ _ h

/-- **The test decides machine closure of the concrete spec.** With the safety part of the
    check, exact tests and every node reachable from an initial node: the machine-closure
    test passes iff every finite prefix of every behavior of `Init ∧ □[Next]` extends to a
    behavior in which each helpful action is fair. -/
theorem fair_extension_iff (hs : o.safeOK c = true) (hx : o.Exact) {ks : List κ}
    (hks : ∀ k, k ∈ ks)
    (hreach : ∀ n, n < c.size →
      (o.fgraph c).Reach (fun n => ∃ k, k < o.inits.length ∧ n = c.ini k) n) :
    (o.fgraph c).mcB o.sf ks = true ↔
      ∀ e₀, o.concrete.toSpec.safety_stutter e₀ → ∀ N,
        ∃ e, (∀ t, t ≤ N → e t = e₀ t) ∧ o.concrete.toSpec.safety_stutter e ∧
          ∀ k, fairness (o.sf k) (o.H k) e :=
  ⟨fun h e₀ he₀ N => fair_extension hs hx hks h e₀ he₀ N,
   fun h => (LGraph.mcB_iff (fgraph_closed hs) hks).mpr
     (machineClosed_of_fair_extension hs hx hreach h)⟩

/-- **The reachability test** on the certificate graph: forward passes from the certificate's
    initial nodes mark every node (`LGraph.reachB`). -/
def reachable (o : LiveOracle σ τ O ι κ) (c : LCert σ τ ι κ) : Bool :=
  (o.fgraph c).reachB ((List.range o.inits.length).map c.ini)

/-- On a pass of the reachability test, every certificate node is reachable from an initial
    node: the hypothesis of `fair_extension_iff` and of `live_complete`. -/
theorem reach_of_reachable (h : o.reachable c = true) : ∀ n, n < c.size →
    (o.fgraph c).Reach (fun n => ∃ k, k < o.inits.length ∧ n = c.ini k) n :=
  LGraph.reachB_sound (fun n hn => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hn
    exact ⟨k, List.mem_range.mp hk, rfl⟩) h

/-- **The test decides machine closure of the concrete spec, on a certificate that passes the
    reachability test.** No hypothesis about the graph is left: the safety part of the check,
    exact tests, and `reachable` are computed or proved of the oracle. -/
theorem fair_extension_iff_reachable (hs : o.safeOK c = true) (hx : o.Exact) {ks : List κ}
    (hks : ∀ k, k ∈ ks) (hr : o.reachable c = true) :
    (o.fgraph c).mcB o.sf ks = true ↔
      ∀ e₀, o.concrete.toSpec.safety_stutter e₀ → ∀ N,
        ∃ e, (∀ t, t ≤ N → e t = e₀ t) ∧ o.concrete.toSpec.safety_stutter e ∧
          ∀ k, fairness (o.sf k) (o.H k) e :=
  fair_extension_iff hs hx hks (reach_of_reachable hr)

/-- **The reachability test is exact**, on a certificate whose safety part passes: it passes
    iff every certificate node is reachable from an initial node (`LGraph.reachB_iff`). -/
theorem reachable_iff (hs : o.safeOK c = true) : o.reachable c = true ↔ ∀ n, n < c.size →
    (o.fgraph c).Reach (fun n => ∃ k, k < o.inits.length ∧ n = c.ini k) n :=
  ⟨reach_of_reachable, LGraph.reachB_complete (fgraph_closed hs) fun _ _ ⟨k, hk, hn⟩ =>
    List.mem_map.mpr ⟨k, List.mem_range.mpr hk, hn.symm⟩⟩

/-- **The verdict "not machine closed", as an equivalence: a corollary.** This is
    `fair_extension_iff`, negated, with `reachable_iff`: under `hreach` (every certificate
    node is reachable from an initial node) the reachability test passes, so the verdict's
    condition is "the machine-closure test fails", which `fair_extension_iff` already
    characterises. It adds no content beyond those two; it is stated so that the verdict's
    condition, as the CLI computes it, appears in a theorem. Without `hreach` the forward
    direction still holds (`fair_extension_iff_reachable`), and a failed reachability test
    means a node is unreachable (`reachable_iff`). -/
theorem not_closed_iff (hs : o.safeOK c = true) (hx : o.Exact) {ks : List κ}
    (hks : ∀ k, k ∈ ks)
    (hreach : ∀ n, n < c.size →
      (o.fgraph c).Reach (fun n => ∃ k, k < o.inits.length ∧ n = c.ini k) n) :
    (o.reachable c && !(o.fgraph c).mcB o.sf ks) = true ↔
      ¬ ∀ e₀, o.concrete.toSpec.safety_stutter e₀ → ∀ N,
        ∃ e, (∀ t, t ≤ N → e t = e₀ t) ∧ o.concrete.toSpec.safety_stutter e ∧
          ∀ k, fairness (o.sf k) (o.H k) e := by
  rw [← fair_extension_iff hs hx hks hreach, Bool.and_eq_true, (reachable_iff hs).mpr hreach]
  simp

end LiveOracle

end LeslieSim
