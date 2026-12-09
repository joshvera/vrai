/-
Machine closure of the concrete spec's fairness, on the certificate graph.

`LiveOracle.refines` concludes about the concrete behaviors in which every helpful action is
fair. If no behavior is, the theorem says nothing: a model that never steps and declares
fairness of an action outside its `next` passes every other check. The property that rules
this out is machine closure (Abadi and Lamport): every finite run of the safety part extends
to a behavior that satisfies the fairness part. On the certificate graph: from every node
there is an infinite path, stuttering allowed, that is fair for every helper.

`LGraph.mcB` is a Boolean test of that, computed from the graph alone (no witness in the
certificate). Per helper `k` it asks that every node reaches a place where `k` is discharged:

- `k` weakly fair: a node where `k` is disabled, or a step of `k`;
- `k` strongly fair: a step of `k`, or a node from which no node with `k` enabled is reachable.

A path that discharges the helpers in turn, forever, is fair (`LGraph.fairFrom_of_to`), so the
test is sound (`LGraph.mcB_sound`). It is exact for weakly fair helpers (`LGraph.mcB_iff_weak`).
For a strongly fair helper it is sufficient, not necessary: it rejects a graph in which some
node reaches neither a step of `k` nor a region closed under steps where `k` is never enabled,
although a fair path may still hide in a region that is not closed (`mcGap`). Such a helper is
enabled at states where none of its steps is a step of the spec. Std only, Lean 4.36.
-/
import Cert.LiveComplete

namespace LeslieSim

universe u v w x y

set_option linter.unusedSectionVars false

/-- Fairness transfers along implications of the enabledness and step predicates. -/
theorem FairT.mono {strong : Bool} {ena took ena' took' : Nat → Prop}
    (he : ∀ t, ena' t → ena t) (ht : ∀ t, took t → took' t) (h : FairT strong ena took) :
    FairT strong ena' took' := by
  cases strong with
  | false =>
    intro N hen
    obtain ⟨t, h1⟩ := h N fun m => he _ (hen m)
    exact ⟨t, ht _ h1⟩
  | true =>
    intro N hen
    obtain ⟨t, h1⟩ := h N fun m => by
      obtain ⟨t, h2⟩ := hen m
      exact ⟨t, he _ h2⟩
    exact ⟨t, ht _ h1⟩

/-- `fairness` on a behavior is `FairT` of its enabledness and steps. -/
theorem fairness_iff_fairT {σ : Type u} {strong : Bool} {a : action σ} {e : exec σ} :
    fairness strong a e ↔
      FairT strong (fun t => enabled a (e t)) (fun t => a (e t) (e (t + 1))) := by
  cases strong with
  | false => exact wf_iff
  | true => exact sf_iff

section Graph
variable {κ : Type y} {G : LGraph κ}

/-! ### Machine closure, and the reachability condition that implies it -/

/-- Some path from `n` is fair for every helper. -/
def LGraph.FairFrom (G : LGraph κ) (sf : κ → Bool) (n : Nat) : Prop :=
  ∃ P : G.Path, P.ν 0 = n ∧ P.Fair sf

/-- **Machine closure on the graph**: a fair path from every node. -/
def LGraph.MachineClosed (G : LGraph κ) (sf : κ → Bool) : Prop :=
  ∀ n, n < G.size → G.FairFrom sf n

/-- `n` reaches a node in `T` along edges. -/
inductive LGraph.To (G : LGraph κ) (T : Nat → Prop) : Nat → Prop
  | here {n : Nat} : n < G.size → T n → LGraph.To G T n
  | step {n j : Nat} : n < G.size → j < G.deg n → LGraph.To G T (G.tgt n j) → LGraph.To G T n

/-- No node with `k` enabled is reachable from `n`. -/
def LGraph.Quiet (G : LGraph κ) (k : κ) (n : Nat) : Prop :=
  ∀ m, G.Reach (fun x => x = n) m → G.en k m = false

/-- `k` is discharged at the step `x = (node, step)`: the step is a step of `k`, or the node
    is one where a weakly fair `k` is disabled, or one from which a strongly fair `k` is never
    enabled again. -/
def LGraph.Ev (G : LGraph κ) (sf : κ → Bool) (k : κ) (x : Nat × Option Nat) : Prop :=
  G.isH k x.1 x.2 = true ∨ (sf k = false ∧ G.en k x.1 = false) ∨ (sf k = true ∧ G.Quiet k x.1)

/-- `k` can be discharged at node `m`, by some step from it. -/
def LGraph.Tk (G : LGraph κ) (sf : κ → Bool) (k : κ) (m : Nat) : Prop :=
  ∃ o m', G.Step m o m' ∧ G.Ev sf k (m, o)

/-- **Discharge condition**: every node reaches, for each helper in `ks`, a node where the
    helper can be discharged. -/
def LGraph.Discharges (G : LGraph κ) (sf : κ → Bool) (ks : List κ) : Prop :=
  ∀ n, n < G.size → ∀ k, k ∈ ks → G.To (G.Tk sf k) n

theorem LGraph.To.walk {T : Nat → Prop} {n : Nat} (h : G.To T n) :
    ∃ w m, G.IsWalk n w m ∧ m < G.size ∧ T m := by
  induction h with
  | here hn hT => exact ⟨[], _, rfl, hn, hT⟩
  | @step n j _ hj _ ih =>
    obtain ⟨w, m, hw, hm, hT⟩ := ih
    exact ⟨(n, some j) :: w, m, ⟨rfl, _, ⟨hj, rfl⟩, hw⟩, hm, hT⟩

theorem LGraph.Step.lt (hG : G.Closed) {n n' : Nat} {o : Option Nat} (hn : n < G.size)
    (h : G.Step n o n') : n' < G.size := by
  cases o with
  | none => rw [show n' = n from h]; exact hn
  | some j => rw [h.2]; exact hG n hn j h.1

/-- A walk from `n` that discharges `k`. -/
theorem LGraph.walk_of_to (hG : G.Closed) {sf : κ → Bool} {k : κ} {n : Nat}
    (h : G.To (G.Tk sf k) n) :
    ∃ w m, G.IsWalk n w m ∧ m < G.size ∧ ∃ x, x ∈ w ∧ G.Ev sf k x := by
  obtain ⟨w, m, hw, hm, o, m', hs, hev⟩ := h.walk
  exact ⟨w ++ [(m, o)], m', hw.append ⟨rfl, m', hs, rfl⟩, hs.lt hG hm, (m, o), by simp, hev⟩

/-- A non-empty walk from `n` that discharges every helper of the list. -/
theorem LGraph.walk_of_discharges (hG : G.Closed) {sf : κ → Bool} {ks : List κ}
    (hD : G.Discharges sf ks) : ∀ (l : List κ), (∀ k, k ∈ l → k ∈ ks) → ∀ n, n < G.size →
      ∃ w m, G.IsWalk n w m ∧ m < G.size ∧ 0 < w.length ∧ ∀ k, k ∈ l → ∃ x, x ∈ w ∧ G.Ev sf k x
  | [], _, n, hn => ⟨[(n, none)], n, ⟨rfl, n, rfl, rfl⟩, hn, by simp, fun _ h => nomatch h⟩
  | k :: l, hl, n, hn => by
    obtain ⟨w, m, hw, hm, x, hx, hev⟩ := G.walk_of_to hG (hD n hn k (hl k (by simp)))
    obtain ⟨w', m', hw', hm', hpos, hall⟩ :=
      LGraph.walk_of_discharges hG hD l (fun k' h => hl k' (by simp [h])) m hm
    refine ⟨w ++ w', m', hw.append hw', hm', by simp; omega, fun k' hk' => ?_⟩
    rcases List.mem_cons.mp hk' with rfl | hk'
    · exact ⟨x, by simp [hx], hev⟩
    · obtain ⟨y, hy, hev'⟩ := hall k' hk'
      exact ⟨y, by simp [hy], hev'⟩

/-- Every later node of a path is reachable from an earlier one. -/
theorem LGraph.Path.reach (hG : G.Closed) (P : G.Path) (t : Nat) :
    ∀ d, G.Reach (fun x => x = P.ν t) (P.ν (t + d))
  | 0 => .init rfl (P.lt hG t)
  | d + 1 => by
    have ih := LGraph.Path.reach hG P t d
    have hs := P.step (t + d)
    revert hs
    cases P.ε (t + d) with
    | none => intro hs; rw [show t + (d + 1) = t + d + 1 by omega, show P.ν (t + d + 1) = P.ν (t + d) from hs]; exact ih
    | some j => intro hs; rw [show t + (d + 1) = t + d + 1 by omega, hs.2]; exact .step ih hs.1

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

/-- **The discharge condition implies machine closure.** The path follows, round after round,
    a walk that discharges every helper. -/
theorem LGraph.fairFrom_of_to (hG : G.Closed) {sf : κ → Bool} {ks : List κ}
    (hks : ∀ k, k ∈ ks) (hD : G.Discharges sf ks) : G.MachineClosed sf := by
  intro n hn
  -- Rounds: a node and a walk from it to the next round's node.
  obtain ⟨r, hP, hQ⟩ := dep_choice
    (P := fun i (x : Nat × List (Nat × Option Nat)) => x.1 < G.size ∧ (i = 0 → x.1 = n) ∧
      0 < x.2.length ∧ (∃ m, m < G.size ∧ G.IsWalk x.1 x.2 m) ∧
      ∀ k, ∃ y, y ∈ x.2 ∧ G.Ev sf k y)
    (Q := fun _ x y => G.IsWalk x.1 x.2 y.1)
    (by
      obtain ⟨w, m, hw, hm, hpos, hall⟩ := G.walk_of_discharges hG hD ks (fun _ h => h) n hn
      exact ⟨(n, w), hn, fun _ => rfl, hpos, ⟨m, hm, hw⟩, fun k => hall k (hks k)⟩)
    (fun i x ⟨_, _, _, ⟨m, hm, hw⟩, _⟩ => by
      obtain ⟨w', m', hw', hm', hpos, hall⟩ :=
        G.walk_of_discharges hG hD ks (fun _ h => h) m hm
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
      rw [(hQ 0).head (hlen 0)]; exact (hP 0).1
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

end Graph

/-! ### The Boolean test -/

section Check
variable {κ : Type y} (G : LGraph κ)

/-- A mark per node, from a test. -/
def LGraph.marks (p : Nat → Bool) : Array Bool := ((List.range G.size).map p).toArray

/-- One pass over the nodes `n - 1, …, 0`: mark a node that has a marked successor. Nodes are
    numbered in the order the model checker found them, so one pass in descending order
    usually closes the marks under predecessors. -/
def LGraph.sweep : Nat → Array Bool → Array Bool
  | 0, X => X
  | n + 1, X =>
    LGraph.sweep n
      (if !X.getD n false && (List.range (G.deg n)).any (fun j => X.getD (G.tgt n j) false)
        then X.setIfInBounds n true else X)

/-- No unmarked node has a marked successor. -/
def LGraph.stableB (X : Array Bool) : Bool :=
  (List.range G.size).all fun n =>
    X.getD n false || (List.range (G.deg n)).all fun j => !X.getD (G.tgt n j) false

/-- The nodes that reach a marked node: passes until stable, at most `fuel` of them. -/
def LGraph.back : Nat → Array Bool → Array Bool
  | 0, X => X
  | f + 1, X => if G.stableB X then X else LGraph.back f (G.sweep G.size X)

/-- Some step from `n` (a stutter or an edge) may be a step of `k`. -/
def LGraph.takes (k : κ) (n : Nat) : Bool :=
  G.hs k n || (List.range (G.deg n)).any (G.hb k n)

/-- The unmarked nodes are closed under steps and have `k` disabled. -/
def LGraph.trapB (en E : Array Bool) : Bool :=
  (List.range G.size).all fun n =>
    E.getD n false ||
      (!en.getD n false && (List.range (G.deg n)).all fun j => !E.getD (G.tgt n j) false)

/-- The discharge condition for helper `k`. `en` holds `k`'s enabledness per node, computed
    once; `takes` is asked only where `k` is enabled. For a strongly fair `k`, `E` marks the
    nodes that reach a node with `k` enabled, and `trapB` checks that its complement is closed. -/
def LGraph.mcAt (sf : κ → Bool) (k : κ) : Bool :=
  let en := G.marks (G.en k)
  let fuel := G.size + 1
  if sf k then
    let E := G.back fuel en
    let X := G.back fuel (G.marks fun n => !E.getD n false || (en.getD n false && G.takes k n))
    G.trapB en E && (List.range G.size).all fun n => X.getD n false
  else
    let X := G.back fuel (G.marks fun n => !en.getD n false || G.takes k n)
    (List.range G.size).all fun n => X.getD n false

/-- **The machine-closure test**: the discharge condition for every helper of the list. -/
def LGraph.mcB (sf : κ → Bool) (ks : List κ) : Bool := ks.all (G.mcAt sf)

variable {G}

theorem LGraph.getD_marks (p : Nat → Bool) (n : Nat) :
    (G.marks p).getD n false = (decide (n < G.size) && p n) := by
  by_cases h : n < G.size <;> simp [LGraph.marks, Array.getD, h]

theorem getD_set_true {X : Array Bool} {n m : Nat}
    (h : (X.setIfInBounds n true).getD m false = true) : m = n ∨ X.getD m false = true := by
  by_cases hmn : m = n
  · exact Or.inl hmn
  · right
    simp only [Array.getD, Array.size_setIfInBounds] at h ⊢
    split at h
    · rename_i hlt
      simp only [hlt, ↓reduceDIte]
      rwa [Array.getInternal_eq_getElem, Array.getElem_setIfInBounds_ne (h := fun e => hmn e.symm)] at h
    · cases h

theorem LGraph.sweep_to {T : Nat → Prop} : ∀ (f : Nat) (X : Array Bool), f ≤ G.size →
    (∀ m, X.getD m false = true → G.To T m) → ∀ m, (G.sweep f X).getD m false = true → G.To T m
  | 0, _, _, h => h
  | f + 1, X, hf, h => by
    refine LGraph.sweep_to f _ (by omega) fun m hm => ?_
    split at hm
    · rename_i hc
      simp only [Bool.and_eq_true, List.any_eq_true, List.mem_range] at hc
      obtain ⟨-, j, hj, hx⟩ := hc
      rcases getD_set_true hm with rfl | hm
      · exact .step (by omega) hj (h _ hx)
      · exact h m hm
    · exact h m hm

theorem LGraph.back_to {T : Nat → Prop} : ∀ (f : Nat) (X : Array Bool),
    (∀ m, X.getD m false = true → G.To T m) → ∀ m, (G.back f X).getD m false = true → G.To T m
  | 0, _, h => h
  | f + 1, X, h => by
    intro m hm
    simp only [LGraph.back] at hm
    split at hm
    · exact h m hm
    · exact LGraph.back_to f _ (LGraph.sweep_to _ _ (Nat.le_refl _) h) m hm

/-- Unmarked nodes of a trap never reach a node with `k` enabled. -/
theorem LGraph.quiet_of_trap (hG : G.Closed) {k : κ} {E : Array Bool}
    (ht : G.trapB (G.marks (G.en k)) E = true) {n : Nat} (hn : n < G.size)
    (hE : E.getD n false = false) : G.Quiet k n := by
  simp only [LGraph.trapB, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.and_eq_true,
    Bool.not_eq_true', LGraph.getD_marks, Bool.and_eq_false_iff, decide_eq_false_iff_not] at ht
  have key : ∀ m, G.Reach (fun x => x = n) m → m < G.size ∧ E.getD m false = false := by
    intro m hm
    induction hm with
    | init h hlt => subst h; exact ⟨hlt, hE⟩
    | @step m j _ hj ih =>
      rcases ht m ih.1 with h | ⟨-, h⟩
      · rw [ih.2] at h; cases h
      · exact ⟨hG m ih.1 j hj, h j hj⟩
  intro m hm
  obtain ⟨hlt, hEm⟩ := key m hm
  rcases ht m hlt with h | ⟨h | h, -⟩
  · rw [hEm] at h; cases h
  · exact absurd hlt h
  · exact h

theorem LGraph.tk_of_takes {sf : κ → Bool} {k : κ} {n : Nat} (h : G.takes k n = true) :
    G.Tk sf k n := by
  simp only [LGraph.takes, Bool.or_eq_true, List.any_eq_true, List.mem_range] at h
  rcases h with h | ⟨j, hj, h⟩
  · exact ⟨none, n, rfl, Or.inl h⟩
  · exact ⟨some j, _, ⟨hj, rfl⟩, Or.inl h⟩

theorem LGraph.mcAt_sound (hG : G.Closed) {sf : κ → Bool} {k : κ} (h : G.mcAt sf k = true)
    {n : Nat} (hn : n < G.size) : G.To (G.Tk sf k) n := by
  simp only [LGraph.mcAt] at h
  split at h
  · rename_i hsf
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
    refine LGraph.back_to _ _ (fun m hm => ?_) n (h.2 n hn)
    simp only [LGraph.getD_marks, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq] at hm
    obtain ⟨hlt, hE | ⟨-, ht⟩⟩ := hm
    · exact .here hlt ⟨none, m, rfl, Or.inr (Or.inr ⟨hsf, LGraph.quiet_of_trap hG h.1 hlt hE⟩)⟩
    · exact .here hlt (LGraph.tk_of_takes ht)
  · rename_i hsf
    simp only [List.all_eq_true, List.mem_range] at h
    refine LGraph.back_to _ _ (fun m hm => ?_) n (h n hn)
    simp only [LGraph.getD_marks, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hm
    obtain ⟨hlt, (he | he) | ht⟩ := hm
    · exact absurd hlt he
    · exact .here hlt ⟨none, m, rfl, Or.inr (Or.inl ⟨by simpa using hsf, he⟩)⟩
    · exact .here hlt (LGraph.tk_of_takes ht)

/-- A passing test gives the discharge condition. -/
theorem LGraph.mcB_discharges (hG : G.Closed) {sf : κ → Bool} {ks : List κ}
    (h : G.mcB sf ks = true) : G.Discharges sf ks := fun _ hn k hk =>
  LGraph.mcAt_sound hG (List.all_eq_true.mp h k hk) hn

/-- **Soundness of the machine-closure test.** If it passes for a list of all helpers, there
    is a fair path from every node. -/
theorem LGraph.mcB_sound (hG : G.Closed) {sf : κ → Bool} {ks : List κ} (hks : ∀ k, k ∈ ks)
    (h : G.mcB sf ks = true) : G.MachineClosed sf :=
  LGraph.fairFrom_of_to hG hks (LGraph.mcB_discharges hG h)

end Check

/-! ### Exactness of the test against the discharge condition -/

section Exact
variable {κ : Type y} {G : LGraph κ}

theorem getD_set_mono {X : Array Bool} {n m : Nat} (h : X.getD m false = true) :
    (X.setIfInBounds n true).getD m false = true := by
  simp only [Array.getD, Array.size_setIfInBounds] at h ⊢
  split at h
  · rename_i hlt
    simp only [hlt, ↓reduceDIte, Array.getInternal_eq_getElem] at h ⊢
    by_cases hmn : n = m
    · subst hmn; simp
    · rwa [Array.getElem_setIfInBounds_ne (h := hmn)]
  · cases h

theorem getD_set_self {X : Array Bool} {n : Nat} (h : n < X.size) :
    (X.setIfInBounds n true).getD n false = true := by
  simp [Array.getD, h]

theorem LGraph.sweep_size : ∀ (f : Nat) (X : Array Bool), (G.sweep f X).size = X.size
  | 0, _ => rfl
  | f + 1, X => by
    simp only [LGraph.sweep]
    rw [LGraph.sweep_size f]
    split <;> simp

theorem LGraph.sweep_mono : ∀ (f : Nat) (X : Array Bool) {m : Nat},
    X.getD m false = true → (G.sweep f X).getD m false = true
  | 0, _, _, h => h
  | f + 1, X, m, h => by
    refine LGraph.sweep_mono f _ ?_
    split
    · exact getD_set_mono h
    · exact h

/-- A pass marks every unmarked node below `f` that has a marked successor. -/
theorem LGraph.sweep_hit : ∀ (f : Nat) (X : Array Bool) {n j : Nat}, n < f → n < X.size →
    j < G.deg n → X.getD (G.tgt n j) false = true → (G.sweep f X).getD n false = true
  | 0, _, _, _, h, _, _, _ => absurd h (by omega)
  | f + 1, X, n, j, hn, hsz, hj, hx => by
    show (G.sweep f (if (!X.getD f false &&
      (List.range (G.deg f)).any (fun j => X.getD (G.tgt f j) false)) = true
      then X.setIfInBounds f true else X)).getD n false = true
    by_cases hc : (!X.getD f false &&
      (List.range (G.deg f)).any (fun j => X.getD (G.tgt f j) false)) = true
    · rw [if_pos hc]
      by_cases hnf : n = f
      · subst hnf; exact LGraph.sweep_mono _ _ (getD_set_self hsz)
      · exact LGraph.sweep_hit f _ (by omega) (by simpa using hsz) hj (getD_set_mono hx)
    · rw [if_neg hc]
      by_cases hnf : n = f
      · subst hnf
        refine LGraph.sweep_mono _ _ ?_
        cases hX : X.getD n false
        · exfalso
          apply hc
          simp only [hX, Bool.not_false, Bool.true_and, List.any_eq_true, List.mem_range]
          exact ⟨j, hj, hx⟩
        · rfl
      · exact LGraph.sweep_hit f _ (by omega) hsz hj hx

/-- Marked nodes among `0 … size-1`. -/
def LGraph.count (G : LGraph κ) (X : Array Bool) : Nat :=
  (List.range G.size).countP fun n => X.getD n false

theorem LGraph.count_lt {X Y : Array Bool} (hle : ∀ m, X.getD m false = true → Y.getD m false = true)
    {n : Nat} (hn : n < G.size) (hX : X.getD n false = false) (hY : Y.getD n false = true) :
    G.count X < G.count Y := by
  have h1 : G.count X ≤ G.count Y := List.countP_mono_left fun m _ h => hle m h
  have h2 : G.count X ≠ G.count Y := fun he => by
    have := countP_eq_imp (fun m _ h => hle m h) he n (List.mem_range.mpr hn) hY
    rw [hX] at this; cases this
  omega

theorem LGraph.count_le (X : Array Bool) : G.count X ≤ G.size := by
  have := List.countP_le_length (p := fun n => X.getD n false) (l := List.range G.size)
  simpa [LGraph.count] using this

theorem LGraph.back_mono : ∀ (f : Nat) (X : Array Bool) {m : Nat},
    X.getD m false = true → (G.back f X).getD m false = true
  | 0, _, _, h => h
  | f + 1, X, m, h => by
    simp only [LGraph.back]
    split
    · exact h
    · exact LGraph.back_mono f _ (LGraph.sweep_mono _ _ h)

/-- With one more pass than nodes the marks are stable: each pass that is needed marks a node. -/
theorem LGraph.back_stable : ∀ (f : Nat) (X : Array Bool), X.size = G.size →
    G.size < f + G.count X → G.stableB (G.back f X) = true
  | 0, X, _, h => absurd (G.count_le X) (by omega)
  | f + 1, X, hsz, h => by
    simp only [LGraph.back]
    split
    · assumption
    · rename_i hns
      simp only [LGraph.stableB, List.all_eq_true, List.mem_range, Bool.or_eq_true,
        Bool.not_eq_true', Classical.not_forall, not_or, Bool.not_eq_true] at hns
      obtain ⟨n, hn, hX, j, hj, hx⟩ := hns
      simp only [Bool.not_eq_false] at hx
      have hlt := G.count_lt (fun m h => LGraph.sweep_mono G.size X h) hn hX
        (LGraph.sweep_hit G.size X hn (by omega) hj hx)
      exact LGraph.back_stable f _ (by rw [LGraph.sweep_size]; exact hsz) (by omega)

/-- Stable marks that cover `T` cover every node that reaches `T`. -/
theorem LGraph.to_marked {T : Nat → Prop} {X : Array Bool} (hst : G.stableB X = true)
    (hT : ∀ m, m < G.size → T m → X.getD m false = true) {n : Nat} (h : G.To T n) :
    X.getD n false = true := by
  simp only [LGraph.stableB, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true'] at hst
  induction h with
  | here hn h => exact hT _ hn h
  | @step n j hn hj _ ih =>
    rcases hst n hn with h | h
    · exact h
    · rw [h j hj] at ih; cases ih

theorem LGraph.Reach.trans {I : Nat → Prop} {a b : Nat} (h1 : G.Reach I a)
    (h2 : G.Reach (fun x => x = a) b) : G.Reach I b := by
  induction h2 with
  | init h _ => subst h; exact h1
  | step _ hj ih => exact .step ih hj

theorem LGraph.To.reach {T : Nat → Prop} {n : Nat} (h : G.To T n) :
    ∃ m, G.Reach (fun x => x = n) m ∧ T m := by
  induction h with
  | here hn h => exact ⟨_, .init rfl hn, h⟩
  | @step n j hn hj _ ih =>
    obtain ⟨m, hm, hT⟩ := ih
    exact ⟨m, LGraph.Reach.trans (.step (.init rfl hn) hj) hm, hT⟩

theorem LGraph.Reach.to (hG : G.Closed) {T : Nat → Prop} {n m : Nat}
    (h : G.Reach (fun x => x = n) m) : m < G.size ∧ (G.To T m → G.To T n) := by
  induction h with
  | init h hn => subst h; exact ⟨hn, id⟩
  | @step m j _ hj ih => exact ⟨hG m ih.1 j hj, fun h => ih.2 (.step ih.1 hj h)⟩

theorem LGraph.takes_of_isH {k : κ} {m m' : Nat} {o : Option Nat} (hs : G.Step m o m')
    (h : G.isH k m o = true) : G.takes k m = true := by
  simp only [LGraph.takes, Bool.or_eq_true, List.any_eq_true, List.mem_range]
  cases o with
  | none => exact Or.inl h
  | some j => exact Or.inr ⟨j, hs.1, h⟩

/-- The discharge condition for `k` passes the test. For a strongly fair `k` the test looks
    for steps of `k` only where `k` is enabled, which loses nothing when a step of `k` implies
    `k` enabled (as it does for exact tests). -/
theorem LGraph.mcAt_complete {sf : κ → Bool} {k : κ}
    (hen : sf k = true → ∀ n o, G.isH k n o = true → G.en k n = true)
    (h : ∀ n, n < G.size → G.To (G.Tk sf k) n) : G.mcAt sf k = true := by
  have hfuel : ∀ X : Array Bool, G.size < G.size + 1 + G.count X := fun _ => by omega
  have hmsz : ∀ p, (G.marks p).size = G.size := fun p => by simp [LGraph.marks]
  simp only [LGraph.mcAt]
  split
  · rename_i hsf
    have hEst := LGraph.back_stable (G.size + 1) (G.marks (G.en k)) (hmsz _) (hfuel _)
    have hEen : ∀ m, m < G.size → G.en k m = true →
        (G.back (G.size + 1) (G.marks (G.en k))).getD m false = true := fun m hm he =>
      LGraph.back_mono _ _ (by rw [LGraph.getD_marks]; simp [hm, he])
    have hquiet : ∀ m, G.Quiet k m →
        (G.back (G.size + 1) (G.marks (G.en k))).getD m false = false := by
      intro m hq
      cases hE : (G.back (G.size + 1) (G.marks (G.en k))).getD m false
      · rfl
      · obtain ⟨m', hr, he⟩ := (LGraph.back_to (T := fun x => G.en k x = true) _ _ (fun x hx => by
          simp only [LGraph.getD_marks, Bool.and_eq_true, decide_eq_true_eq] at hx
          exact .here hx.1 hx.2) m hE).reach
        rw [hq m' hr] at he; cases he
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range]
    refine ⟨?_, fun n hn => LGraph.to_marked (LGraph.back_stable _ _ (hmsz _) (hfuel _))
      (fun m hm hT => LGraph.back_mono _ _ ?_) (h n hn)⟩
    · simp only [LGraph.trapB, List.all_eq_true, List.mem_range, Bool.or_eq_true,
        Bool.and_eq_true, Bool.not_eq_true', LGraph.getD_marks]
      simp only [LGraph.stableB, List.all_eq_true, List.mem_range, Bool.or_eq_true,
        Bool.not_eq_true'] at hEst
      intro n hn
      rcases hEst n hn with hE | hE
      · exact Or.inl hE
      · cases hE' : (G.back (G.size + 1) (G.marks (G.en k))).getD n false
        · refine Or.inr ⟨?_, hE⟩
          cases he : G.en k n
          · simp
          · rw [hEen n hn he] at hE'; cases hE'
        · exact Or.inl rfl
    · obtain ⟨o, m', hs, hev⟩ := hT
      simp only [LGraph.getD_marks, hm, decide_true, Bool.true_and, Bool.or_eq_true,
        Bool.not_eq_true', Bool.and_eq_true]
      rcases hev with hH | ⟨hw, -⟩ | ⟨-, hq⟩
      · exact Or.inr ⟨hen hsf m o hH, LGraph.takes_of_isH hs hH⟩
      · rw [hsf] at hw; cases hw
      · exact Or.inl (hquiet m hq)
  · rename_i hsf
    simp only [List.all_eq_true, List.mem_range]
    refine fun n hn => LGraph.to_marked (LGraph.back_stable _ _ (hmsz _) (hfuel _))
      (fun m hm hT => LGraph.back_mono _ _ ?_) (h n hn)
    obtain ⟨o, m', hs, hev⟩ := hT
    simp only [LGraph.getD_marks, hm, decide_true, Bool.true_and, Bool.or_eq_true,
      Bool.not_eq_true']
    rcases hev with hH | ⟨-, he⟩ | ⟨hst, -⟩
    · exact Or.inr (LGraph.takes_of_isH hs hH)
    · exact Or.inl he
    · exact absurd hst hsf

/-- **The test decides the discharge condition**, when a step of a strongly fair helper
    implies the helper enabled. -/
theorem LGraph.mcB_iff (hG : G.Closed) {sf : κ → Bool} {ks : List κ}
    (hen : ∀ k, k ∈ ks → sf k = true → ∀ n o, G.isH k n o = true → G.en k n = true) :
    G.mcB sf ks = true ↔ G.Discharges sf ks :=
  ⟨LGraph.mcB_discharges hG, fun h => List.all_eq_true.mpr fun k hk =>
    LGraph.mcAt_complete (hen k hk) fun n hn => h n hn k hk⟩

/-- A node of a path reaches whatever a later node of the path reaches. -/
theorem LGraph.Path.to (hG : G.Closed) (P : G.Path) {T : Nat → Prop} :
    ∀ d t, G.To T (P.ν (t + d)) → G.To T (P.ν t)
  | 0, _, h => h
  | d + 1, t, h => by
    have hs := P.step t
    have ih := LGraph.Path.to hG P d (t + 1) (by rwa [show t + 1 + d = t + (d + 1) by omega])
    revert hs
    cases P.ε t with
    | none => intro hs; rwa [show P.ν (t + 1) = P.ν t from hs] at ih
    | some j => intro hs; rw [hs.2] at ih; exact .step (P.lt hG t) hs.1 ih

/-- Machine closure gives the discharge condition for the weakly fair helpers. -/
theorem LGraph.to_of_fairFrom_weak (hG : G.Closed) {sf : κ → Bool} {k : κ} (hw : sf k = false)
    {n : Nat} (h : G.FairFrom sf n) : G.To (G.Tk sf k) n := by
  obtain ⟨P, rfl, hf⟩ := h
  have hk := hf k
  rw [hw] at hk
  have key : ∃ t, G.Ev sf k (P.ν t, P.ε t) := by
    by_cases hall : ∀ m, G.en k (P.ν (0 + m)) = true
    · obtain ⟨t, ht⟩ := hk 0 hall
      exact ⟨0 + t, Or.inl ht⟩
    · simp only [Classical.not_forall, Bool.not_eq_true] at hall
      obtain ⟨m, hm⟩ := hall
      exact ⟨0 + m, Or.inr (Or.inl ⟨hw, hm⟩)⟩
  obtain ⟨t, ht⟩ := key
  have := LGraph.Path.to hG P (T := G.Tk sf k) t 0
    (by rw [Nat.zero_add]; exact .here (P.lt hG t) ⟨_, _, P.step t, ht⟩)
  exact this

/-- **For weakly fair helpers the test is exact**: it passes iff the graph is machine closed. -/
theorem LGraph.mcB_iff_weak (hG : G.Closed) {sf : κ → Bool} {ks : List κ} (hks : ∀ k, k ∈ ks)
    (hw : ∀ k, sf k = false) : G.mcB sf ks = true ↔ G.MachineClosed sf :=
  ⟨LGraph.mcB_sound hG hks, fun h =>
    (LGraph.mcB_iff hG fun k _ hs => by rw [hw k] at hs; cases hs).mpr fun n hn k _ =>
      LGraph.to_of_fairFrom_weak hG (hw k) (h n hn)⟩

/-- **Fairness of sub-actions passes the test** (the usual sufficient condition for machine
    closure): if wherever a helper is enabled some step of the graph is a step of it, the
    discharge condition holds, whatever is weakly and whatever strongly fair. -/
theorem LGraph.discharges_of_subaction (hG : G.Closed) {sf : κ → Bool} {ks : List κ}
    (hsub : ∀ k, k ∈ ks → ∀ n, n < G.size → G.en k n = true → G.takes k n = true) :
    G.Discharges sf ks := by
  intro n hn k hk
  have step : ∀ m, m < G.size → G.en k m = true → G.To (G.Tk sf k) m := fun m hm he =>
    .here hm (LGraph.tk_of_takes (hsub k hk m hm he))
  cases hsf : sf k with
  | false =>
    cases he : G.en k n
    · exact .here hn ⟨none, n, rfl, Or.inr (Or.inl ⟨hsf, he⟩)⟩
    · exact step n hn he
  | true =>
    by_cases hq : G.Quiet k n
    · exact .here hn ⟨none, n, rfl, Or.inr (Or.inr ⟨hsf, hq⟩)⟩
    · simp only [LGraph.Quiet, Classical.not_forall, Bool.not_eq_false] at hq
      obtain ⟨m, hr, he⟩ := hq
      obtain ⟨hm, hto⟩ := hr.to hG (T := G.Tk sf k)
      exact hto (step m hm he)

end Exact

/-! ### Certificates: every finite run extends to a fair behavior -/

section Oracle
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

theorem fgraph_closed (hs : o.safeOK c = true) : (o.fgraph c).Closed :=
  fun _ hn _ hj => (safe_edge hs hn hj).2.1

/-- Every state of a concrete behavior is the state of a certificate node. -/
theorem run_node (hs : o.safeOK c = true) {e : exec σ}
    (he : o.concrete.toSpec.safety_stutter e) : ∀ t, ∃ n, n < c.size ∧ c.st n = e t := by
  obtain ⟨hinit, hstep⟩ := he
  have hstep := always_action_iff.mp hstep
  intro t
  induction t with
  | zero =>
    obtain ⟨k, hk, hkx⟩ := List.getElem_of_mem (o.inits_complete _ hinit)
    have hi := hs
    simp only [safeOK, Bool.and_eq_true] at hi
    have := allIdx_get hi.1 k hk
    rw [hkx] at this
    simp only [checkInit, Bool.and_eq_true, decide_eq_true_eq, Nat.zero_add] at this
    exact ⟨_, this.1.1, this.1.2⟩
  | succ t ih =>
    obtain ⟨n, hn, hst⟩ := ih
    rcases hstep t with hx | heq
    · rw [← hst] at hx
      obtain ⟨j, hj, hjx⟩ := List.getElem_of_mem (o.succ_complete _ _ hx)
      obtain ⟨-, hlt, h3⟩ := safe_edge hs hn hj
      exact ⟨_, hlt, h3.trans hjx⟩
    · exact ⟨n, hn, hst.trans heq⟩

/-- The states along a path of the certificate graph take steps of the concrete spec. -/
theorem path_step (hs : o.safeOK c = true) (hx : o.Exact) (P : (o.fgraph c).Path) (t : Nat) :
    o.concrete.next (c.st (P.ν t)) (c.st (P.ν (t + 1))) ∨ c.st (P.ν t) = c.st (P.ν (t + 1)) := by
  have hst := P.step t
  revert hst
  cases P.ε t with
  | none => intro hst; right; rw [show P.ν (t + 1) = P.ν t from hst]
  | some j =>
    intro hst
    obtain ⟨hj, hν⟩ : j < (o.succ (c.st (P.ν t))).length ∧ P.ν (t + 1) = c.tgt (P.ν t) j := hst
    obtain ⟨-, -, h3⟩ := safe_edge hs (P.lt (fgraph_closed hs) t) hj
    left
    rw [hν, h3]
    exact hx.succ_sound _ _ (List.getElem_mem _)

/-- A fair path of the certificate graph is fair as a sequence of concrete states. -/
theorem path_fair (hx : o.Exact) (P : (o.fgraph c).Path) (hf : P.Fair o.sf) (k : κ) :
    FairT (o.sf k) (fun t => enabled (o.H k) (c.st (P.ν t)))
      (fun t => o.H k (c.st (P.ν t)) (c.st (P.ν (t + 1)))) := by
  refine FairT.mono (fun t h => hx.HenB_complete _ _ h) (fun t ht => ?_) (hf k)
  have hst := P.step t
  revert ht hst
  cases P.ε t with
  | none =>
    intro ht hst
    rw [show P.ν (t + 1) = P.ν t from hst]; exact hx.HB_sound _ _ _ ht
  | some j =>
    intro ht hst
    have hst : _ ∧ P.ν (t + 1) = c.tgt (P.ν t) j := hst
    rw [hst.2]; exact hx.HB_sound _ _ _ ht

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
  have h0 : c.st (P.ν 0) = e₀ N := by rw [hP0]; exact hst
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
  · refine fairness_iff_fairT.mpr (FairT.shift N (fun t => ?_) (fun t => ?_) (path_fair hx P hfair k))
    · show enabled (o.H k) (e (N + t)) ↔ _
      rw [htail t]
    · show o.H k (e (N + t)) (e (N + t + 1)) ↔ _
      rw [htail t, show N + t + 1 = N + (t + 1) by omega, htail (t + 1)]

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

end LiveOracle

end Oracle

/-! ### Examples, checked by `decide` -/

/-- The fair examples of NodeCert.lean are not vacuous. -/
theorem tp3Live_nonvacuous : tp3Live.nonvacuous tp3LCert [false, true] = true := by decide
theorem sfLive_nonvacuous : sfLive.nonvacuous sfLCert [false, true] = true := by decide

/-- One node, no edge, and a helper that is enabled there and never taken: an action outside
    `next`, or one whose subscript never changes. -/
def mcPhantom : LGraph Unit where
  size := 1
  deg := fun _ => 0
  tgt := fun _ _ => 0
  q := fun _ => false
  flag := fun _ _ => false
  en := fun _ _ => true
  hb := fun _ _ _ => false
  hs := fun _ _ => false

theorem mcPhantom_rejected : mcPhantom.mcB (fun _ => false) [()] = false := by decide

/-- The rejection is exact: no path of `mcPhantom` is fair. -/
theorem mcPhantom_not_closed : ¬ mcPhantom.MachineClosed (fun _ => false) := fun h => by
  have := (LGraph.mcB_iff_weak (G := mcPhantom) (fun _ _ _ hj => absurd hj (Nat.not_lt_zero _))
    (ks := [()]) (fun _ => by simp) (fun _ => rfl)).mpr h
  rw [mcPhantom_rejected] at this; cases this

/-- Two strongly fair helpers that exclude each other: `false` is enabled at node `0`, `true`
    at node `1`, the nodes are joined both ways, and no step is a step of either. Each helper
    alone has a fair path (stay at the other node, as in `mcGap`); together they have none. -/
def mcConflict : LGraph Bool where
  size := 2
  deg := fun _ => 1
  tgt := fun n _ => 1 - n
  q := fun _ => false
  flag := fun _ _ => false
  en := fun k n => if k then n == 1 else n == 0
  hb := fun _ _ _ => false
  hs := fun _ _ => false

theorem mcConflict_closed : mcConflict.Closed := fun n _ _ _ => by
  show 1 - n < 2
  omega

theorem mcConflict_rejected : mcConflict.mcB (fun _ => true) [false, true] = false := by decide

theorem mcConflict_not_closed : ¬ mcConflict.MachineClosed (fun _ => true) := by
  intro h
  obtain ⟨P, -, hf⟩ := h 0 (by decide)
  have hlt := P.lt mcConflict_closed
  have noH : ∀ k t, mcConflict.isH k (P.ν t) (P.ε t) = false := fun k t => by
    cases P.ε t <;> rfl
  have away : ∀ (k : Bool) (v : Nat), (∀ n, n = v → mcConflict.en k n = true) →
      ∃ m, ∀ t, P.ν (m + t) ≠ v := by
    intro k v hv
    apply Classical.byContradiction
    intro hno
    have hno : ∀ m, ∃ t, P.ν (m + t) = v := fun m => Classical.byContradiction fun hm =>
      hno ⟨m, fun t ht => hm ⟨t, ht⟩⟩
    have hk : FairT true (fun t => mcConflict.en k (P.ν t) = true)
      (fun t => mcConflict.isH k (P.ν t) (P.ε t) = true) := hf k
    obtain ⟨t, ht⟩ := hk 0 fun m => by
      obtain ⟨t, ht⟩ := hno m
      exact ⟨t, hv _ (by rw [Nat.zero_add]; exact ht)⟩
    rw [noH] at ht; cases ht
  obtain ⟨m0, h0⟩ := away false 0 (fun n hn => by subst hn; rfl)
  obtain ⟨m1, h1⟩ := away true 1 (fun n hn => by subst hn; rfl)
  have a := h0 m1
  have b := h1 m0
  rw [Nat.add_comm] at b
  have c : P.ν (m0 + m1) < 2 := hlt _
  omega

/-- **The test is not complete for strong fairness.** The helper is strongly fair, enabled at
    node `0` only, and never taken; the nodes are joined both ways. Stuttering at node `1`
    forever is fair, so the graph is machine closed, but node `1` is not closed under steps
    (node `0` stays reachable) and the test rejects. -/
def mcGap : LGraph Unit where
  size := 2
  deg := fun _ => 1
  tgt := fun n _ => 1 - n
  q := fun _ => false
  flag := fun _ _ => false
  en := fun _ n => n == 0
  hb := fun _ _ _ => false
  hs := fun _ _ => false

theorem mcGap_rejected : mcGap.mcB (fun _ => true) [()] = false := by decide

theorem mcGap_closed : mcGap.MachineClosed (fun _ => true) := by
  let P1 : mcGap.Path := ⟨fun _ => 1, fun _ => none, by decide, fun _ => rfl⟩
  have hP1 : P1.Fair (fun _ => true) := fun k N hen => by
    obtain ⟨t, ht⟩ := hen 0
    cases ht
  intro n hn
  have hn : n < 2 := hn
  by_cases h1 : n = 1
  · exact ⟨P1, h1.symm, hP1⟩
  · have h0 : n = 0 := by omega
    subst h0
    refine ⟨P1.cons 0 (by decide) (some 0) ⟨by decide, rfl⟩, rfl, ?_⟩
    exact LGraph.Path.fair_of_tail (P := P1) (d := 1)
      (fun t => by rw [Nat.add_comm]; exact ⟨rfl, rfl⟩) hP1

end LeslieSim
