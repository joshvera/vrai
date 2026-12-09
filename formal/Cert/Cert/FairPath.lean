/-
Fair paths of the certificate graph, and machine closure.

`LiveOracle.refines` concludes about the concrete behaviors in which every helpful action is
fair. If no behavior is, the theorem says nothing: a model that never steps and declares
fairness of an action outside its `next` passes every other check. The property that rules
this out is machine closure (Abadi and Lamport): every finite run of the safety part extends
to a behavior that satisfies the fairness part. On the certificate graph: from every node
there is an infinite path, stuttering allowed, that is fair for every helper
(`LGraph.MachineClosed`).

This file has the definition and one way to build a fair path: inside a set of nodes closed
under edges, if every node reaches, for each helper, a step that discharges it, then the
path that discharges the helpers in turn, forever, is fair (`LGraph.fairFrom_of_discharges`).
FairCore.lean characterizes machine closure with it. Std only, Lean 4.36.
-/
import Cert.LiveComplete

namespace LeslieSim

universe y

variable {κ : Type y} {G : LGraph κ}

/-! ### Machine closure -/

/-- Some path from `n` is fair for every helper. -/
def LGraph.FairFrom (G : LGraph κ) (sf : κ → Bool) (n : Nat) : Prop :=
  ∃ P : G.Path, P.ν 0 = n ∧ P.Fair sf

/-- **Machine closure on the graph**: a fair path from every node. -/
def LGraph.MachineClosed (G : LGraph κ) (sf : κ → Bool) : Prop :=
  ∀ n, n < G.size → G.FairFrom sf n

/-! ### Reachability from a node (`LGraph.Reach`, LiveComplete.lean) -/

/-- `n` reaches a node of `T`. -/
def LGraph.Reaches (G : LGraph κ) (T : Nat → Prop) (n : Nat) : Prop :=
  ∃ m, G.Reach (fun x => x = n) m ∧ T m

theorem LGraph.Reach.lt (hG : G.Closed) {I : Nat → Prop} {n : Nat} (h : G.Reach I n) :
    n < G.size := by
  induction h with
  | init _ hn => exact hn
  | step _ hj ih => exact hG _ ih _ hj

theorem LGraph.Reach.trans {I : Nat → Prop} {a b : Nat} (h1 : G.Reach I a)
    (h2 : G.Reach (fun x => x = a) b) : G.Reach I b := by
  induction h2 with
  | init h _ => subst h; exact h1
  | step _ hj ih => exact .step ih hj

/-- The node set `S` is closed under the edges of the graph. -/
def LGraph.Inv (G : LGraph κ) (S : Nat → Prop) : Prop :=
  ∀ n, S n → ∀ j, j < G.deg n → S (G.tgt n j)

/-- A set closed under edges holds every node reachable from one of its nodes. -/
theorem LGraph.Reach.inv {S : Nat → Prop} (hstep : G.Inv S) {n m : Nat} (hn : S n) (h : G.Reach (fun x => x = n) m) : S m := by
  induction h with
  | init h _ => subst h; exact hn
  | step _ hj ih => exact hstep _ ih _ hj

theorem LGraph.Reach.walk {n m : Nat} (h : G.Reach (fun x => x = n) m) :
    ∃ w, G.IsWalk n w m := by
  induction h with
  | init h _ => subst h; exact ⟨[], rfl⟩
  | @step m j _ hj ih =>
    obtain ⟨w, hw⟩ := ih
    exact ⟨w ++ [(m, some j)], hw.append ⟨rfl, _, ⟨hj, rfl⟩, rfl⟩⟩

/-- A node reaches what a successor of it reaches. -/
theorem LGraph.Reaches.step {T : Nat → Prop} {n j : Nat} (hn : n < G.size) (hj : j < G.deg n)
    (h : G.Reaches T (G.tgt n j)) : G.Reaches T n :=
  let ⟨m, hr, hT⟩ := h
  ⟨m, LGraph.Reach.trans (.step (.init rfl hn) hj) hr, hT⟩

theorem LGraph.Reaches.trans {T : Nat → Prop} {n m : Nat} (hr : G.Reach (fun x => x = n) m)
    (h : G.Reaches T m) : G.Reaches T n :=
  let ⟨m', hr', hT⟩ := h
  ⟨m', LGraph.Reach.trans hr hr', hT⟩

theorem LGraph.Step.inv {S : Nat → Prop} (hstep : G.Inv S) {n n' : Nat} {o : Option Nat} (hn : S n) (h : G.Step n o n') : S n' := by
  cases o with
  | none => rw [show n' = n from h]; exact hn
  | some j => rw [h.2]; exact hstep n hn j h.1

/-- Every later node of a path is reachable from an earlier one. -/
theorem LGraph.Path.reach (hG : G.Closed) (P : G.Path) (t : Nat) :
    ∀ d, G.Reach (fun x => x = P.ν t) (P.ν (t + d))
  | 0 => .init rfl (P.lt hG t)
  | d + 1 => by
    have ih := LGraph.Path.reach hG P t d
    have hs := P.step (t + d)
    revert hs
    cases P.ε (t + d) with
    | none =>
      intro hs
      rw [show t + (d + 1) = t + d + 1 by omega, show P.ν (t + d + 1) = P.ν (t + d) from hs]
      exact ih
    | some j =>
      intro hs
      rw [show t + (d + 1) = t + d + 1 by omega, hs.2]
      exact .step ih hs.1

/-- The path from position `T` on. -/
def LGraph.Path.drop (hG : G.Closed) (P : G.Path) (T : Nat) : G.Path where
  ν := fun t => P.ν (T + t)
  ε := fun t => P.ε (T + t)
  start := P.lt hG T
  step := fun t => P.step (T + t)

/-- A fair path from a node gives one from every node that reaches it. -/
theorem LGraph.FairFrom.of_reach (hG : G.Closed) {sf : κ → Bool} {n m : Nat}
    (hr : G.Reach (fun x => x = n) m) (h : G.FairFrom sf m) : G.FairFrom sf n := by
  obtain ⟨P, hP, hf⟩ := h
  obtain ⟨P', d, hI, hP'⟩ := (hr.extend hG).2 P hP
  exact ⟨P', hI, LGraph.Path.fair_of_tail hP' hf⟩

/-! ### Discharging every helper in turn -/

/-- No node with `k` enabled is reachable from `n`. -/
def LGraph.Quiet (G : LGraph κ) (k : κ) (n : Nat) : Prop :=
  ∀ m, G.Reach (fun x => x = n) m → G.en k m = false

/-- `k` is discharged at the step `x = (node, step)`: the step is a step of `k`, or the node
    is one where a weakly fair `k` is disabled, or one from which a strongly fair `k` is never
    enabled again. -/
def LGraph.Ev (G : LGraph κ) (sf : κ → Bool) (k : κ) (x : Nat × Option Nat) : Prop :=
  G.isH k x.1 x.2 = true ∨ (sf k = false ∧ G.en k x.1 = false) ∨
    (sf k = true ∧ G.Quiet k x.1)

/-- `k` can be discharged at node `m`, by some step from it. -/
def LGraph.Tk (G : LGraph κ) (sf : κ → Bool) (k : κ) (m : Nat) : Prop :=
  ∃ o m', G.Step m o m' ∧ G.Ev sf k (m, o)

/-- A walk from `n` that discharges `k`, inside a set `S` closed under edges. -/
theorem LGraph.walk_of_reaches {S : Nat → Prop} (hstep : G.Inv S)
    {sf : κ → Bool} {k : κ} {n : Nat}
    (hn : S n) (h : G.Reaches (G.Tk sf k) n) :
    ∃ w m, G.IsWalk n w m ∧ S m ∧ ∃ x, x ∈ w ∧ G.Ev sf k x := by
  obtain ⟨m, hr, o, m', hs, hev⟩ := h
  obtain ⟨w, hw⟩ := hr.walk
  exact ⟨w ++ [(m, o)], m', hw.append ⟨rfl, m', hs, rfl⟩, hs.inv hstep (hr.inv hstep hn),
    (m, o), by simp, hev⟩

/-- A non-empty walk from `n` that discharges every helper of the list `l`. -/
theorem LGraph.walk_of_discharges {S : Nat → Prop} (hstep : G.Inv S)
    {sf : κ → Bool} {ks : List κ}
    (hD : ∀ n, S n → ∀ k, k ∈ ks → G.Reaches (G.Tk sf k) n) :
    ∀ (l : List κ), (∀ k, k ∈ l → k ∈ ks) → ∀ n, S n →
      ∃ w m, G.IsWalk n w m ∧ S m ∧ 0 < w.length ∧
        ∀ k, k ∈ l → ∃ x, x ∈ w ∧ G.Ev sf k x
  | [], _, n, hn => ⟨[(n, none)], n, ⟨rfl, n, rfl, rfl⟩, hn, by simp, fun _ h => nomatch h⟩
  | k :: l, hl, n, hn => by
    obtain ⟨w, m, hw, hm, x, hx, hev⟩ := G.walk_of_reaches hstep hn (hD n hn k (hl k (by simp)))
    obtain ⟨w', m', hw', hm', hpos, hall⟩ :=
      LGraph.walk_of_discharges hstep hD l (fun k' h => hl k' (by simp [h])) m hm
    refine ⟨w ++ w', m', hw.append hw', hm', by simp; omega, fun k' hk' => ?_⟩
    rcases List.mem_cons.mp hk' with rfl | hk'
    · exact ⟨x, by simp [hx], hev⟩
    · obtain ⟨y, hy, hev'⟩ := hall k' hk'
      exact ⟨y, by simp [hy], hev'⟩

/-- A path on which every helper is discharged again and again is fair. -/
theorem LGraph.Path.fair_of_ev (hG : G.Closed) (P : G.Path) {sf : κ → Bool}
    (hev : ∀ k N, ∃ t, G.Ev sf k (P.ν (N + t), P.ε (N + t))) : P.Fair sf := by
  intro k
  show FairT (sf k) _ _
  cases hsf : sf k with
  | false =>
    intro N hen
    obtain ⟨t, h | ⟨-, h⟩ | ⟨h, -⟩⟩ := hev k N
    · exact ⟨t, h⟩
    · have : G.en k (P.ν (N + t)) = true := hen t
      simp only at h; rw [h] at this; cases this
    · rw [hsf] at h; cases h
  | true =>
    intro N hen
    obtain ⟨t, h | ⟨h, -⟩ | ⟨-, h⟩⟩ := hev k N
    · exact ⟨t, h⟩
    · rw [hsf] at h; cases h
    · obtain ⟨t', ht'⟩ := hen t
      have ht' : G.en k (P.ν (N + (t + t'))) = true := ht'
      rw [← Nat.add_assoc, h _ (P.reach hG (N + t) t')] at ht'; cases ht'

/-- **Discharging the helpers in turn is fair.** `S` is a set of nodes closed under edges,
    and each of its nodes reaches, for each helper, a step that discharges the helper. Then
    every node of `S` starts a fair path: the path follows, round after round, a walk that
    discharges every helper. -/
theorem LGraph.fairFrom_of_discharges (hG : G.Closed) {sf : κ → Bool} {ks : List κ}
    (hks : ∀ k, k ∈ ks) {S : Nat → Prop} (hS : ∀ n, S n → n < G.size)
    (hstep : G.Inv S)
    (hD : ∀ n, S n → ∀ k, k ∈ ks → G.Reaches (G.Tk sf k) n) {n : Nat} (hn : S n) :
    G.FairFrom sf n := by
  -- Rounds: a node and a walk from it to the next round's node.
  obtain ⟨r, hP, hQ⟩ := dep_choice
    (P := fun i (x : Nat × List (Nat × Option Nat)) => S x.1 ∧ (i = 0 → x.1 = n) ∧
      0 < x.2.length ∧ (∃ m, S m ∧ G.IsWalk x.1 x.2 m) ∧
      ∀ k, ∃ y, y ∈ x.2 ∧ G.Ev sf k y)
    (Q := fun _ x y => G.IsWalk x.1 x.2 y.1)
    (by
      obtain ⟨w, m, hw, hm, hpos, hall⟩ := G.walk_of_discharges hstep hD ks (fun _ h => h) n hn
      exact ⟨(n, w), hn, fun _ => rfl, hpos, ⟨m, hm, hw⟩, fun k => hall k (hks k)⟩)
    (fun i x ⟨_, _, _, ⟨m, hm, hw⟩, _⟩ => by
      obtain ⟨w', m', hw', hm', hpos, hall⟩ :=
        G.walk_of_discharges hstep hD ks (fun _ h => h) m hm
      exact ⟨(m, w'), hw, hm, fun h => absurd h (by omega), hpos, ⟨m', hm', hw'⟩,
        fun k => hall k (hks k)⟩)
  let len : Nat → Nat := fun i => (r i).2.length
  have hlen : ∀ i, 0 < len i := fun i => (hP i).2.2.1
  have hlt : ∀ t, (pos len t).2 < (r (pos len t).1).2.length := pos_lt hlen
  let P : G.Path := {
    ν := fun t => ((r (pos len t).1).2[(pos len t).2]'(hlt t)).1
    ε := fun t => ((r (pos len t).1).2[(pos len t).2]'(hlt t)).2
    start := by
      show ((r 0).2[0]'(hlen 0)).1 < G.size
      rw [(hQ 0).head (hlen 0)]; exact hS _ (hP 0).1
    step := fun t => by
      have hs := (hQ (pos len t).1).step (pos len t).2 (hlt t)
      have hp : pos len (t + 1) = if (pos len t).2 + 1 < len (pos len t).1
          then ((pos len t).1, (pos len t).2 + 1) else ((pos len t).1 + 1, 0) := rfl
      by_cases hc : (pos len t).2 + 1 < len (pos len t).1
      · have hc' : (pos len t).2 + 1 < (r (pos len t).1).2.length := hc
        simp only [hc', ↓reduceDIte] at hs
        simp only [hp, hc, ↓reduceIte]
        exact hs
      · have hc' : ¬ (pos len t).2 + 1 < (r (pos len t).1).2.length := hc
        simp only [hc', ↓reduceDIte] at hs
        simp only [hp, hc, ↓reduceIte]
        rw [(hQ ((pos len t).1 + 1)).head (hlen _)]
        exact hs }
  refine ⟨P, ?_, P.fair_of_ev hG fun k N => ?_⟩
  · show ((r 0).2[0]'(hlen 0)).1 = n
    rw [(hQ 0).head (hlen 0)]; exact (hP 0).2.1 rfl
  · -- Round `N` starts at time `cum len N ≥ N` and holds a step that discharges `k`.
    obtain ⟨y, hy, hev⟩ := (hP N).2.2.2.2 k
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    have hpos : pos len (cum len N + i) = (N, i) := pos_from N (pos_cum hlen N) i hi
    have hge : N ≤ cum len N := cum_ge hlen N
    refine ⟨cum len N + i - N, ?_⟩
    rw [show N + (cum len N + i - N) = cum len N + i by omega]
    show G.Ev sf k (((r (pos len (cum len N + i)).1).2[(pos len (cum len N + i)).2]'(hlt _)).1,
      ((r (pos len (cum len N + i)).1).2[(pos len (cum len N + i)).2]'(hlt _)).2)
    have : ∀ (p : Nat × Nat) (h : p.2 < (r p.1).2.length), p = (N, i) →
        G.Ev sf k (((r p.1).2[p.2]'h).1, ((r p.1).2[p.2]'h).2) := by
      rintro _ h rfl; exact hev
    exact this _ _ hpos

end LeslieSim
