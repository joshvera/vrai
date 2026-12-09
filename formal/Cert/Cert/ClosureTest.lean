/-
The machine-closure test: a Boolean test of `LGraph.MachineClosed`, computed from the graph
alone (no witness in the certificate), exact for weakly and strongly fair helpers.

It computes the largest fair core (FairCore.lean) by rounds: start from every node, and drop
the nodes at which some helper is not `Ok` in the graph restricted to the nodes that are
left, until a round drops none (`LGraph.core`). Each round is one backward reachability per
helper (`LGraph.back`, Marks.lean). The graph is machine closed exactly when every node
reaches the core (`LGraph.mcB_iff`). When every helper can be discharged from every node,
which is the case when the helpers are sub-actions of `next`, the first round drops nothing.
Std only, Lean 4.36.
-/
import Cert.FairCore
import Cert.Marks

namespace LeslieSim

universe y

/-! ### The largest fair core, and the test -/

/-- Every marked node of `Z` is marked in `Z'`. -/
def subB (Z Z' : Array Bool) : Bool :=
  (List.range Z.size).all fun n => !Z.getD n false || Z'.getD n false

theorem subB_iff {Z Z' : Array Bool} :
    subB Z Z' = true ↔ ∀ n, Z.getD n false = true → Z'.getD n false = true := by
  simp only [subB, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · intro h n hn
    have hlt : n < Z.size := by
      simp only [Array.getD] at hn
      split at hn
      · assumption
      · cases hn
    rcases h n hlt with h | h
    · rw [h] at hn; cases hn
    · exact h
  · intro h n _
    cases hZ : Z.getD n false
    · exact Or.inl rfl
    · exact Or.inr (h n hZ)

section Test
variable {κ : Type y} (G : LGraph κ)

/-- The nodes at which helper `k` is `Ok`: one backward reachability from the nodes where
    `k` is discharged. `takes` is asked at every node for a strongly fair `k`, and where `k`
    is enabled for a weakly fair one. -/
def LGraph.okAt (sf : κ → Bool) (k : κ) : Array Bool :=
  let X := G.back (G.size + 1) (G.marks (G.dis sf k))
  G.marks fun n => (sf k && !G.en k n) || X.getD n false

/-- One round: the nodes of `Z` at which every helper is `Ok` inside `Z`. -/
def LGraph.prune (sf : κ → Bool) (ks : List κ) (Z : Array Bool) : Array Bool :=
  let oks := ks.map ((G.restrict fun n => Z.getD n false).okAt sf)
  G.marks fun n => Z.getD n false && oks.all (·.getD n false)

/-- Rounds from `Z` until one drops no node, at most `fuel` of them. Out of fuel the answer
    is the empty set, which is a fair core too; `size + 1` rounds from all nodes are enough
    (`LGraph.core_greatest`). -/
def LGraph.core (sf : κ → Bool) (ks : List κ) : Nat → Array Bool → Array Bool
  | 0, _ => G.marks fun _ => false
  | f + 1, Z =>
    let Z' := G.prune sf ks Z
    if subB Z Z' then Z else LGraph.core sf ks f Z'

/-- **The machine-closure test**, for a list `ks` of all helpers: every node reaches the
    largest fair core. -/
def LGraph.mcB (sf : κ → Bool) (ks : List κ) : Bool :=
  let Z := G.core sf ks (G.size + 1) (G.marks fun _ => true)
  let X := G.back (G.size + 1) Z
  (List.range G.size).all fun n => X.getD n false

variable {G}

theorem LGraph.marks_size (p : Nat → Bool) : (G.marks p).size = G.size := by
  simp [LGraph.marks]

theorem LGraph.getD_okAt (hG : G.Closed) {sf : κ → Bool} {k : κ} {n : Nat} :
    (G.okAt sf k).getD n false = true ↔ n < G.size ∧ G.Ok sf k n := by
  have hX : ∀ n, (G.back (G.size + 1) (G.marks (G.dis sf k))).getD n false = true ↔
      G.Reaches (fun m => G.dis sf k m = true) n := fun n => by
    rw [LGraph.getD_back hG (G.marks_size _)]
    constructor
    · rintro ⟨m, hr, hm⟩
      simp only [LGraph.getD_marks, Bool.and_eq_true] at hm
      exact ⟨m, hr, hm.2⟩
    · rintro ⟨m, hr, hm⟩
      exact ⟨m, hr, by
        show (G.marks (G.dis sf k)).getD m false = true
        rw [LGraph.getD_marks]; simp [hr.lt hG, hm]⟩
  simp only [LGraph.okAt, LGraph.getD_marks, Bool.and_eq_true, decide_eq_true_eq,
    Bool.or_eq_true, Bool.not_eq_true', hX, LGraph.Ok]

theorem LGraph.getD_prune (hG : G.Closed) {sf : κ → Bool} {ks : List κ} {Z : Array Bool}
    {n : Nat} : (G.prune sf ks Z).getD n false = true ↔
      n < G.size ∧ Z.getD n false = true ∧
        ∀ k, k ∈ ks → (G.restrict fun n => Z.getD n false).Ok sf k n := by
  simp only [LGraph.prune, LGraph.getD_marks, Bool.and_eq_true, decide_eq_true_eq,
    List.all_map, List.all_eq_true, Function.comp_apply]
  constructor
  · rintro ⟨hn, hZ, hk⟩
    exact ⟨hn, hZ, fun k h => ((LGraph.getD_okAt (LGraph.restrict_closed hG _)).mp (hk k h)).2⟩
  · rintro ⟨hn, hZ, hk⟩
    exact ⟨hn, hZ, fun k h =>
      (LGraph.getD_okAt (LGraph.restrict_closed hG _)).mpr ⟨hn, hk k h⟩⟩

theorem LGraph.core_size {sf : κ → Bool} {ks : List κ} : ∀ (f : Nat) (Z : Array Bool),
    Z.size = G.size → (G.core sf ks f Z).size = G.size
  | 0, _, _ => G.marks_size _
  | f + 1, Z, h => by
    simp only [LGraph.core]
    split
    · exact h
    · exact LGraph.core_size f _ (G.marks_size _)

/-- What `core` returns is a fair core. -/
theorem LGraph.core_fairCore (hG : G.Closed) {sf : κ → Bool} {ks : List κ} :
    ∀ (f : Nat) (Z : Array Bool), G.FairCore sf ks fun n => (G.core sf ks f Z).getD n false
  | 0, _ => fun n hn => by
    simp only [LGraph.core, LGraph.getD_marks, Bool.and_false] at hn
    cases hn
  | f + 1, Z => by
    simp only [LGraph.core]
    split
    · rename_i hsub
      intro n hn
      obtain ⟨hlt, -, hk⟩ := (LGraph.getD_prune hG).mp (subB_iff.mp hsub n hn)
      exact ⟨hlt, hk⟩
    · exact LGraph.core_fairCore hG f _

/-- **`core` returns the largest fair core**: it holds every fair core inside the starting
    set, given more rounds than the starting set has nodes. -/
theorem LGraph.core_greatest (hG : G.Closed) {sf : κ → Bool} {ks : List κ} {S : Nat → Bool}
    (hS : G.FairCore sf ks S) : ∀ (f : Nat) (Z : Array Bool), Z.size = G.size →
      G.count Z < f → (∀ n, S n = true → Z.getD n false = true) →
      ∀ n, S n = true → (G.core sf ks f Z).getD n false = true
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | f + 1, Z, hsz, hf, hZ => by
    simp only [LGraph.core]
    split
    · exact hZ
    · rename_i hsub
      have hle : ∀ m, (G.prune sf ks Z).getD m false = true → Z.getD m false = true :=
        fun m hm => ((LGraph.getD_prune hG).mp hm).2.1
      simp only [subB, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
        Classical.not_forall, not_or, Bool.not_eq_false, Bool.not_eq_true] at hsub
      obtain ⟨n, hn, hZn, hPn⟩ := hsub
      have hlt := G.count_lt hle (hsz ▸ hn) hPn hZn
      exact LGraph.core_greatest hG hS f _ (G.marks_size _) (by omega) fun m hm =>
        (LGraph.getD_prune hG).mpr ⟨(hS m hm).1, hZ m hm, fun k hk =>
          LGraph.Ok.mono hZ hm ((hS m hm).2 k hk)⟩

/-- **The test is exact.** For a list `ks` of all helpers, weakly or strongly fair as `sf`
    says, the test passes iff there is a fair path from every node. -/
theorem LGraph.mcB_iff (hG : G.Closed) {sf : κ → Bool} {ks : List κ} (hks : ∀ k, k ∈ ks) :
    G.mcB sf ks = true ↔ G.MachineClosed sf := by
  have hsz := LGraph.core_size (G := G) (sf := sf) (ks := ks) (G.size + 1) _
    (G.marks_size fun _ => true)
  rw [LGraph.machineClosed_iff hG hks]
  simp only [LGraph.mcB, List.all_eq_true, List.mem_range, LGraph.getD_back hG hsz]
  refine ⟨fun h n hn => ⟨_, LGraph.core_fairCore hG _ _, h n hn⟩, fun h n hn => ?_⟩
  obtain ⟨S, hS, m, hr, hm⟩ := h n hn
  exact ⟨m, hr, LGraph.core_greatest hG hS _ _ (G.marks_size _)
    (Nat.lt_succ_of_le (G.count_le _))
    (fun m hm => by rw [LGraph.getD_marks]; simp [(hS m hm).1]) m hm⟩

/-- With no helper every path is fair, and the test passes without reading an edge. -/
theorem LGraph.mcB_nil (G : LGraph κ) (sf : κ → Bool) : G.mcB sf [] = true := by
  have hall : ∀ n, n < G.size → (G.marks fun _ => true).getD n false = true := fun n hn => by
    rw [LGraph.getD_marks]; simp [hn]
  have hcore : G.core sf [] (G.size + 1) (G.marks fun _ => true) = G.marks fun _ => true := by
    simp only [LGraph.core]
    rw [if_pos]
    refine subB_iff.mpr fun n hn => ?_
    rw [LGraph.getD_marks] at hn
    simp only [LGraph.prune, List.map_nil, List.all_nil, Bool.and_true]
    rw [LGraph.getD_marks]
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.and_true] at hn ⊢
    exact ⟨hn, hall n hn⟩
  have hback : G.back (G.size + 1) (G.marks fun _ => true) = G.marks fun _ => true := by
    simp only [LGraph.back]
    rw [if_pos]
    simp only [LGraph.stableB, List.all_eq_true, List.mem_range, Bool.or_eq_true]
    exact fun n hn => Or.inl (hall n hn)
  simp only [LGraph.mcB, hcore, hback, List.all_eq_true, List.mem_range]
  exact hall

/-- Soundness, the direction `certify` uses: a pass gives a fair path from every node. -/
theorem LGraph.mcB_sound (hG : G.Closed) {sf : κ → Bool} {ks : List κ} (hks : ∀ k, k ∈ ks)
    (h : G.mcB sf ks = true) : G.MachineClosed sf :=
  (LGraph.mcB_iff hG hks).mp h

end Test

end LeslieSim
