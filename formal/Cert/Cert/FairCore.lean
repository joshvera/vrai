/-
Fair cores: the exact condition for machine closure of the certificate graph, for weakly
and strongly fair helpers.

A helper `k` is *discharged* at a node if some step from the node is a step of `k`, or `k`
is weakly fair and disabled there. A *fair core* is a set `S` of nodes such that, in the
graph restricted to `S`, at every node of `S` and for every helper `k`:

- `k` weakly fair: the node reaches a node where `k` is discharged;
- `k` strongly fair: `k` is disabled at the node, or the node reaches one where `k` is
  discharged (a step of `k`).

A path that stays in a fair core and discharges the helpers in turn is fair
(`LGraph.FairCore.fairFrom`); a strongly fair helper it skips is never enabled again in the
core. Conversely the nodes a fair path visits from some time on are a fair core
(`LGraph.Path.fairCore`). So a node starts a fair path exactly when it reaches a fair core
(`LGraph.fairFrom_iff`), and the graph is machine closed exactly when every node does
(`LGraph.machineClosed_iff`). Fair cores are closed under union, so there is a largest one;
ClosureTest.lean computes it. Std only, Lean 4.36.
-/
import Cert.FairPath

namespace LeslieSim

universe y

variable {κ : Type y} {G : LGraph κ}

/-! ### The graph inside a set of nodes -/

/-- The graph restricted to the nodes `Z`: an edge that leaves `Z` becomes a self-loop that
    is a step of no helper. Nodes keep their numbers, and edges their positions. -/
def LGraph.restrict (G : LGraph κ) (Z : Nat → Bool) : LGraph κ :=
  { G with
    tgt := fun n j => if Z (G.tgt n j) then G.tgt n j else n
    hb := fun k n j => Z (G.tgt n j) && G.hb k n j }

theorem LGraph.restrict_closed (hG : G.Closed) (Z : Nat → Bool) : (G.restrict Z).Closed :=
  fun n hn j hj => by
    show (if Z (G.tgt n j) = true then G.tgt n j else n) < G.size
    split
    · exact hG n hn j hj
    · exact hn

/-- `Z` is closed under the edges of the graph restricted to it. -/
theorem LGraph.restrict_inv (Z : Nat → Bool) : (G.restrict Z).Inv (fun n => Z n = true) :=
  fun n hn j _ => by
    show Z (if Z (G.tgt n j) = true then G.tgt n j else n) = true
    split
    · assumption
    · exact hn

/-- A path of the restricted graph as a path of the graph: a redirected edge is a stutter. -/
def LGraph.Path.unrestrict {Z : Nat → Bool} (P : (G.restrict Z).Path) : G.Path where
  ν := P.ν
  ε := fun t => match P.ε t with
    | none => none
    | some j => if Z (G.tgt (P.ν t) j) then some j else none
  start := P.start
  step := fun t => by
    have h := P.step t
    revert h
    cases P.ε t with
    | none => exact id
    | some j =>
      intro h
      have h : j < G.deg (P.ν t) ∧
          P.ν (t + 1) = if Z (G.tgt (P.ν t) j) = true then G.tgt (P.ν t) j else P.ν t := h
      by_cases hz : Z (G.tgt (P.ν t) j) = true
      · simp only [hz, ↓reduceIte] at h ⊢; exact h
      · simp only [hz] at h ⊢; exact h.2

/-- A path whose nodes are all in `Z` is a path of the graph restricted to `Z`. -/
def LGraph.Path.restrict (P : G.Path) (Z : Nat → Bool) (hZ : ∀ t, Z (P.ν t) = true) :
    (G.restrict Z).Path where
  ν := P.ν
  ε := P.ε
  start := P.start
  step := fun t => by
    have h := P.step t
    revert h
    cases P.ε t with
    | none => exact id
    | some j =>
      intro h
      have h : j < G.deg (P.ν t) ∧ P.ν (t + 1) = G.tgt (P.ν t) j := h
      show j < G.deg (P.ν t) ∧
        P.ν (t + 1) = if Z (G.tgt (P.ν t) j) = true then G.tgt (P.ν t) j else P.ν t
      rw [← h.2, hZ (t + 1)]
      exact ⟨h.1, rfl⟩

theorem LGraph.Path.unrestrict_fair {Z : Nat → Bool} {sf : κ → Bool} (P : (G.restrict Z).Path)
    (h : P.Fair sf) : P.unrestrict.Fair sf := fun k => by
  refine FairT.mono (fun _ h => h) (fun t ht => ?_) (h k)
  show G.isH k (P.ν t) (match P.ε t with
    | none => none
    | some j => if Z (G.tgt (P.ν t) j) then some j else none) = true
  revert ht
  cases P.ε t with
  | none => exact id
  | some j =>
    intro ht
    have ht : (Z (G.tgt (P.ν t) j) && G.hb k (P.ν t) j) = true := ht
    simp only [Bool.and_eq_true] at ht
    simp only [ht.1, ↓reduceIte]
    exact ht.2

/-- A fair path inside `Z` is a fair path of the graph. -/
theorem LGraph.FairFrom.of_restrict {Z : Nat → Bool} {sf : κ → Bool} {n : Nat}
    (h : (G.restrict Z).FairFrom sf n) : G.FairFrom sf n :=
  let ⟨P, h0, hf⟩ := h
  ⟨P.unrestrict, h0, P.unrestrict_fair hf⟩

/-! ### Fair cores -/

/-- Some step from `n` (a stutter or an edge) may be a step of `k`. -/
def LGraph.takes (G : LGraph κ) (k : κ) (n : Nat) : Bool :=
  G.hs k n || (List.range (G.deg n)).any (G.hb k n)

theorem LGraph.takes_iff {k : κ} {n : Nat} :
    G.takes k n = true ↔ ∃ o n', G.Step n o n' ∧ G.isH k n o = true := by
  simp only [LGraph.takes, Bool.or_eq_true, List.any_eq_true, List.mem_range]
  constructor
  · rintro (h | ⟨j, hj, h⟩)
    · exact ⟨none, n, rfl, h⟩
    · exact ⟨some j, _, ⟨hj, rfl⟩, h⟩
  · rintro ⟨o, n', hs, h⟩
    cases o with
    | none => exact Or.inl h
    | some j => exact Or.inr ⟨j, hs.1, h⟩

/-- `k` is discharged at node `n`: some step from `n` is a step of `k`, or `k` is weakly fair
    and disabled at `n`. -/
def LGraph.dis (G : LGraph κ) (sf : κ → Bool) (k : κ) (n : Nat) : Bool :=
  (!sf k && !G.en k n) || G.takes k n

/-- What a fair core asks of helper `k` at node `n`: the node reaches one where `k` is
    discharged, or `k` is strongly fair and disabled at `n`. -/
def LGraph.Ok (G : LGraph κ) (sf : κ → Bool) (k : κ) (n : Nat) : Prop :=
  (sf k = true ∧ G.en k n = false) ∨ G.Reaches (fun m => G.dis sf k m = true) n

/-- **Fair core**: a set of nodes that asks nothing of the rest of the graph. In the graph
    restricted to `S`, every helper of `ks` is `Ok` at every node of `S`. -/
def LGraph.FairCore (G : LGraph κ) (sf : κ → Bool) (ks : List κ) (S : Nat → Bool) : Prop :=
  ∀ n, S n = true → n < G.size ∧ ∀ k, k ∈ ks → (G.restrict S).Ok sf k n

theorem LGraph.tk_of_dis {sf : κ → Bool} {k : κ} {n : Nat} (h : G.dis sf k n = true) :
    G.Tk sf k n := by
  simp only [LGraph.dis, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
  rcases h with ⟨hw, he⟩ | h
  · exact ⟨none, n, rfl, Or.inr (Or.inl ⟨hw, he⟩)⟩
  · obtain ⟨o, n', hs, hH⟩ := LGraph.takes_iff.mp h
    exact ⟨o, n', hs, Or.inl hH⟩

/-- **Every node of a fair core starts a fair path**, which stays in the core. -/
theorem LGraph.FairCore.fairFrom (hG : G.Closed) {sf : κ → Bool} {ks : List κ}
    (hks : ∀ k, k ∈ ks) {S : Nat → Bool} (hS : G.FairCore sf ks S) {n : Nat}
    (hn : S n = true) : G.FairFrom sf n := by
  refine LGraph.FairFrom.of_restrict (Z := S) ?_
  refine LGraph.fairFrom_of_discharges (S := fun n => S n = true) (LGraph.restrict_closed hG S)
    hks (fun n h => (hS n h).1) (LGraph.restrict_inv S) (fun n hn k hk => ?_) hn
  have ofDis : ∀ m, (G.restrict S).Reaches (fun x => (G.restrict S).dis sf k x = true) m →
      (G.restrict S).Reaches ((G.restrict S).Tk sf k) m := fun m ⟨m', hr, hd⟩ =>
    ⟨m', hr, LGraph.tk_of_dis hd⟩
  rcases (hS n hn).2 k hk with ⟨hsf, -⟩ | h
  · -- Strongly fair and disabled here: quiet from here on, or enabled at a later node of `S`.
    by_cases hq : (G.restrict S).Quiet k n
    · exact ⟨n, .init rfl (hS n hn).1, none, n, rfl, Or.inr (Or.inr ⟨hsf, hq⟩)⟩
    · simp only [LGraph.Quiet, Classical.not_forall, Bool.not_eq_false] at hq
      obtain ⟨m, hr, he⟩ := hq
      have hm : S m = true := hr.inv (S := fun n => S n = true) (LGraph.restrict_inv S) hn
      rcases (hS m hm).2 k hk with ⟨-, he'⟩ | h
      · rw [show (G.restrict S).en k m = G.en k m from rfl] at he'
        rw [show (G.restrict S).en k m = G.en k m from rfl, he'] at he; cases he
      · exact LGraph.Reaches.trans hr (ofDis m h)
  · exact ofDis n h

/-- A larger set keeps what a smaller one has: reachability inside it, and discharges. -/
theorem LGraph.Ok.mono {sf : κ → Bool} {k : κ} {S Z : Nat → Bool}
    (hsub : ∀ n, S n = true → Z n = true) {n : Nat} (hn : S n = true)
    (h : (G.restrict S).Ok sf k n) : (G.restrict Z).Ok sf k n := by
  rcases h with h | ⟨m, hr, hd⟩
  · exact Or.inl h
  · right
    have key : ∀ m, (G.restrict S).Reach (fun x => x = n) m →
        S m = true ∧ (G.restrict Z).Reach (fun x => x = n) m := by
      intro m hr
      induction hr with
      | init h hlt => subst h; exact ⟨hn, .init rfl hlt⟩
      | @step m j _ hj ih =>
        show S (if S (G.tgt m j) = true then G.tgt m j else m) = true ∧
          (G.restrict Z).Reach _ (if S (G.tgt m j) = true then G.tgt m j else m)
        by_cases hs : S (G.tgt m j) = true
        · simp only [hs, ↓reduceIte, true_and]
          have := LGraph.Reach.step (G := G.restrict Z) ih.2 hj
          rwa [show (G.restrict Z).tgt m j = G.tgt m j by
            show (if Z (G.tgt m j) = true then G.tgt m j else m) = _
            simp only [hsub _ hs, ↓reduceIte]] at this
        · simp only [hs]; exact ih
    refine ⟨m, (key m hr).2, ?_⟩
    simp only [LGraph.dis, LGraph.takes, LGraph.restrict, Bool.or_eq_true, Bool.and_eq_true,
      List.any_eq_true, List.mem_range] at hd ⊢
    rcases hd with hd | hd | ⟨j, hj, hs, hb⟩
    · exact Or.inl hd
    · exact Or.inr (Or.inl hd)
    · exact Or.inr (Or.inr ⟨j, hj, hsub _ hs, hb⟩)

/-- A strongly fair helper of the list is taken again and again, or never enabled from some
    time `T` on; one `T` for the whole list. -/
theorem LGraph.Path.settles (P : G.Path) {sf : κ → Bool} (hf : P.Fair sf) :
    ∀ ks : List κ, ∃ T, ∀ k, k ∈ ks → sf k = true →
      (∀ N, ∃ t, G.isH k (P.ν (N + t)) (P.ε (N + t)) = true) ∨
        ∀ t, T ≤ t → G.en k (P.ν t) = false
  | [] => ⟨0, fun _ h => nomatch h⟩
  | k :: ks => by
    obtain ⟨T, hT⟩ := LGraph.Path.settles P hf ks
    by_cases hinf : ∀ m, ∃ t, G.en k (P.ν (m + t)) = true
    · refine ⟨T, fun k' hk' hs => ?_⟩
      rcases List.mem_cons.mp hk' with rfl | hk'
      · left
        intro N
        have hk := hf k'
        rw [hs] at hk
        exact hk N fun m => by
          obtain ⟨t, ht⟩ := hinf (N + m)
          exact ⟨t, by rw [← Nat.add_assoc]; exact ht⟩
      · exact hT k' hk' hs
    · simp only [Classical.not_forall, not_exists, Bool.not_eq_true] at hinf
      obtain ⟨m, hm⟩ := hinf
      refine ⟨max T m, fun k' hk' hs => ?_⟩
      rcases List.mem_cons.mp hk' with rfl | hk'
      · right
        intro t ht
        have := hm (t - m)
        rwa [show m + (t - m) = t by omega] at this
      · rcases hT k' hk' hs with h | h
        · exact Or.inl h
        · exact Or.inr fun t ht => h t (by omega)

open Classical in
/-- **The tail of a fair path is a fair core.** From some time `T` on, the nodes the path
    visits are a fair core for the helpers of `ks`: the path itself leads from each of them
    to a step of a helper, or to a node where a weakly fair helper is disabled, and a
    strongly fair helper that is not taken again is by then never enabled. -/
theorem LGraph.Path.fairCore (hG : G.Closed) (P : G.Path) {sf : κ → Bool} (hf : P.Fair sf)
    (ks : List κ) : ∃ T S, G.FairCore sf ks S ∧ S (P.ν T) = true := by
  obtain ⟨T, hT⟩ := P.settles hf ks
  let S : Nat → Bool := fun n => decide (∃ t, T ≤ t ∧ P.ν t = n)
  have hin : ∀ t, T ≤ t → S (P.ν t) = true := fun t ht => decide_eq_true ⟨t, ht, rfl⟩
  -- Inside `S` the path's later nodes stay reachable: its tail is a path of `G.restrict S`.
  have hreach : ∀ t, T ≤ t → ∀ d,
      (G.restrict S).Reach (fun x => x = P.ν t) (P.ν (t + d)) := by
    intro t ht d
    have h : (G.restrict S).Reach (fun x => x = P.ν (T + (t - T))) (P.ν (T + (t - T + d))) :=
      (((P.drop hG T).restrict S fun u => hin (T + u) (Nat.le_add_right T u)).reach
        (LGraph.restrict_closed hG S) (t - T) d)
    rwa [show T + (t - T + d) = t + d by omega, show T + (t - T) = t by omega] at h
  -- A step of `k` on the path, after `T`, is a step of `k` inside `S`.
  have htakes : ∀ k t, T ≤ t → G.isH k (P.ν t) (P.ε t) = true →
      (G.restrict S).dis sf k (P.ν t) = true := by
    intro k t ht hH
    have hs := P.step t
    simp only [LGraph.dis, Bool.or_eq_true]
    right
    simp only [LGraph.takes, LGraph.restrict, Bool.or_eq_true, List.any_eq_true, List.mem_range,
      Bool.and_eq_true]
    revert hs hH
    cases P.ε t with
    | none => exact fun hH _ => Or.inl hH
    | some j =>
      intro hH hs
      have hs : j < G.deg (P.ν t) ∧ P.ν (t + 1) = G.tgt (P.ν t) j := hs
      exact Or.inr ⟨j, hs.1, by rw [← hs.2]; exact hin _ (by omega), hH⟩
  refine ⟨T, S, fun n hn => ?_, hin T (Nat.le_refl T)⟩
  obtain ⟨t, ht, rfl⟩ := of_decide_eq_true hn
  refine ⟨P.lt hG t, fun k hk => ?_⟩
  have taken : ∀ t', G.isH k (P.ν (t + t')) (P.ε (t + t')) = true →
      (G.restrict S).Ok sf k (P.ν t) := fun t' hH =>
    Or.inr ⟨_, hreach t ht t', htakes k (t + t') (by omega) hH⟩
  cases hsf : sf k with
  | false =>
    have hk := hf k
    rw [hsf] at hk
    by_cases hall : ∀ m, G.en k (P.ν (t + m)) = true
    · obtain ⟨t', ht'⟩ := hk t hall
      exact taken t' ht'
    · simp only [Classical.not_forall, Bool.not_eq_true] at hall
      obtain ⟨m, hm⟩ := hall
      refine Or.inr ⟨_, hreach t ht m, ?_⟩
      simp only [LGraph.dis, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true']
      exact Or.inl ⟨hsf, hm⟩
  | true =>
    rcases hT k hk hsf with h | h
    · obtain ⟨t', ht'⟩ := h t
      exact taken t' ht'
    · exact Or.inl ⟨hsf, h t ht⟩

/-- **A node starts a fair path exactly when it reaches a fair core.** -/
theorem LGraph.fairFrom_iff (hG : G.Closed) {sf : κ → Bool} {ks : List κ}
    (hks : ∀ k, k ∈ ks) {n : Nat} : G.FairFrom sf n ↔
      ∃ S, G.FairCore sf ks S ∧ G.Reaches (fun m => S m = true) n := by
  constructor
  · rintro ⟨P, rfl, hf⟩
    obtain ⟨T, S, hS, hT⟩ := P.fairCore hG hf ks
    exact ⟨S, hS, P.ν T, by have := P.reach hG 0 T; rwa [Nat.zero_add] at this, hT⟩
  · rintro ⟨S, hS, m, hr, hm⟩
    exact (hS.fairFrom hG hks hm).of_reach hG hr

/-- **Machine closure, exactly**: every node reaches a fair core. -/
theorem LGraph.machineClosed_iff (hG : G.Closed) {sf : κ → Bool} {ks : List κ}
    (hks : ∀ k, k ∈ ks) : G.MachineClosed sf ↔
      ∀ n, n < G.size → ∃ S, G.FairCore sf ks S ∧ G.Reaches (fun m => S m = true) n :=
  ⟨fun h n hn => (LGraph.fairFrom_iff hG hks).mp (h n hn),
   fun h n hn => (LGraph.fairFrom_iff hG hks).mpr (h n hn)⟩

/-- **Fairness of sub-actions is machine closed** (the usual sufficient condition): if
    wherever a helper is enabled some step of the graph is a step of it, every node is in a
    fair core, whatever is weakly and whatever strongly fair. -/
theorem LGraph.machineClosed_of_subaction (hG : G.Closed) {sf : κ → Bool} {ks : List κ}
    (hks : ∀ k, k ∈ ks)
    (hsub : ∀ k n, n < G.size → G.en k n = true → G.takes k n = true) :
    G.MachineClosed sf := by
  have hcore : G.FairCore sf ks (fun n => decide (n < G.size)) := fun n hn => by
    have hn : n < G.size := of_decide_eq_true hn
    refine ⟨hn, fun k _ => ?_⟩
    cases he : G.en k n with
    | false =>
      cases hsf : sf k with
      | true => exact Or.inl ⟨hsf, he⟩
      | false =>
        refine Or.inr ⟨n, .init rfl hn, ?_⟩
        simp only [LGraph.dis, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true']
        exact Or.inl ⟨hsf, he⟩
    | true =>
      refine Or.inr ⟨n, .init rfl hn, ?_⟩
      have ht := hsub k n hn he
      simp only [LGraph.dis, LGraph.takes, LGraph.restrict, Bool.or_eq_true, Bool.and_eq_true,
        List.any_eq_true, List.mem_range, decide_eq_true_eq] at ht ⊢
      rcases ht with ht | ⟨j, hj, hb⟩
      · exact Or.inr (Or.inl ht)
      · exact Or.inr (Or.inr ⟨j, hj, hG n hn j hj, hb⟩)
  exact fun n hn => hcore.fairFrom hG hks (decide_eq_true hn)

end LeslieSim
