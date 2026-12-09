/-
The machine-closure test: a Boolean test of `LGraph.MachineClosed`, computed from the graph
alone (no witness in the certificate), exact for weakly and strongly fair helpers.

It computes the largest fair core (FairCore.lean) by rounds: start from every node, and drop
the nodes at which some helper is not `Ok` in the graph restricted to the nodes that are
left, until a round drops none (`LGraph.core`). Each round is one backward reachability per
helper (`LGraph.back`). The graph is machine closed exactly when every node reaches the
core (`LGraph.mcB_iff`). When every helper can be discharged from every node, which is the
case when the helpers are sub-actions of `next`, the first round drops nothing.
Std only, Lean 4.36.
-/
import Cert.FairCore

namespace LeslieSim

universe y

/-! ### Marks and backward reachability -/

section Marks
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
      rwa [Array.getInternal_eq_getElem,
        Array.getElem_setIfInBounds_ne (h := fun e => hmn e.symm)] at h
    · cases h

/-- A pass marks only nodes that reach a marked node. -/
theorem LGraph.sweep_reaches {T : Nat → Prop} : ∀ (f : Nat) (X : Array Bool), f ≤ G.size →
    (∀ m, X.getD m false = true → G.Reaches T m) →
    ∀ m, (G.sweep f X).getD m false = true → G.Reaches T m
  | 0, _, _, h => h
  | f + 1, X, hf, h => by
    refine LGraph.sweep_reaches f _ (by omega) fun m hm => ?_
    split at hm
    · rename_i hc
      simp only [Bool.and_eq_true, List.any_eq_true, List.mem_range] at hc
      obtain ⟨-, j, hj, hx⟩ := hc
      rcases getD_set_true hm with rfl | hm
      · exact LGraph.Reaches.step (by omega) hj (h _ hx)
      · exact h m hm
    · exact h m hm

theorem LGraph.back_reaches {T : Nat → Prop} : ∀ (f : Nat) (X : Array Bool),
    (∀ m, X.getD m false = true → G.Reaches T m) →
    ∀ m, (G.back f X).getD m false = true → G.Reaches T m
  | 0, _, h => h
  | f + 1, X, h => by
    intro m hm
    simp only [LGraph.back] at hm
    split at hm
    · exact h m hm
    · exact LGraph.back_reaches f _ (LGraph.sweep_reaches _ _ (Nat.le_refl _) h) m hm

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

theorem LGraph.count_lt {X Y : Array Bool}
    (hle : ∀ m, X.getD m false = true → Y.getD m false = true)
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
theorem LGraph.reaches_marked (hG : G.Closed) {T : Nat → Prop} {X : Array Bool}
    (hst : G.stableB X = true) (hT : ∀ m, m < G.size → T m → X.getD m false = true) {n : Nat}
    (h : G.Reaches T n) : X.getD n false = true := by
  simp only [LGraph.stableB, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true'] at hst
  obtain ⟨m, hr, hm⟩ := h
  have key : ∀ m, G.Reach (fun x => x = n) m → X.getD m false = true →
      X.getD n false = true := by
    intro m hr
    induction hr with
    | init h _ => subst h; exact id
    | @step m j hr hj ih =>
      intro hx
      rcases hst m (hr.lt hG) with h | h
      · exact ih h
      · rw [h j hj] at hx; cases hx
  exact key m hr (hT m (hr.lt hG) hm)

/-- **`back` computes backward reachability**: with one more pass than nodes, the marked
    nodes are the nodes that reach a node marked at the start. -/
theorem LGraph.getD_back (hG : G.Closed) {X : Array Bool} (hsz : X.size = G.size) {n : Nat} :
    (G.back (G.size + 1) X).getD n false = true ↔
      G.Reaches (fun m => X.getD m false = true) n := by
  constructor
  · refine LGraph.back_reaches _ _ (fun m hm => ⟨m, .init rfl ?_, hm⟩) n
    rw [← hsz]
    simp only [Array.getD] at hm
    split at hm
    · assumption
    · cases hm
  · exact LGraph.reaches_marked hG (LGraph.back_stable _ _ hsz (by omega))
      fun m _ hm => LGraph.back_mono _ _ hm

end Marks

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
