/-
Marks on the nodes of a graph, and reachability computed with them.

- Backward: `LGraph.back` marks the nodes that reach a marked node, by passes in descending
  order until stable. With one more pass than nodes it is exact (`LGraph.getD_back`). The
  machine-closure test (ClosureTest.lean) is built from it.
- Forward: `LGraph.reachB` tests that every node is reachable from the initial nodes, by
  passes in ascending order until one marks no new node. It is sound
  (`LGraph.reachB_sound`). Completeness is not proved.
Std only, Lean 4.36.
-/
import Cert.FairPath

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

/-! ### Forward reachability -/

variable (G)

/-- Mark the successors of node `n`. -/
def LGraph.markSucc (n : Nat) (X : Array Bool) : Array Bool :=
  (List.range (G.deg n)).foldl (fun X j => X.setIfInBounds (G.tgt n j) true) X

/-- One pass over the nodes `0, …, size - 1`: mark the successors of each marked node. -/
def LGraph.fwd (X : Array Bool) : Array Bool :=
  (List.range G.size).foldl (fun X n => if X.getD n false then G.markSucc n X else X) X

/-- Forward passes until one marks no new node, at most `fuel` of them. -/
def LGraph.fwdN : Nat → Array Bool → Array Bool
  | 0, X => X
  | f + 1, X =>
    let X' := G.fwd X
    if G.count X' == G.count X then X' else LGraph.fwdN f X'

/-- **The reachability test**: forward passes from the nodes of `ini` mark every node. A pass
    of the test shows that every node is reachable from `ini` (`LGraph.reachB_sound`). That
    it passes whenever every node is reachable is not proved. -/
def LGraph.reachB (ini : List Nat) : Bool :=
  let X := G.fwdN (G.size + 1) (G.marks fun n => ini.contains n)
  (List.range G.size).all fun n => X.getD n false

variable {G}

/-- A fold keeps what each of its steps keeps. -/
theorem foldl_keeps {α β : Type} {P : β → Prop} {f : β → α → β} :
    ∀ (l : List α), (∀ b a, a ∈ l → P b → P (f b a)) → ∀ b, P b → P (l.foldl f b)
  | [], _, _, hb => hb
  | a :: l, h, b, hb =>
    foldl_keeps l (fun b a' ha' => h b a' (List.mem_cons_of_mem a ha')) _
      (h b a (List.mem_cons_self ..) hb)

/-- A forward pass marks only nodes reachable from the marked ones. -/
theorem LGraph.fwd_reach {I : Nat → Prop} {X : Array Bool}
    (h : ∀ m, X.getD m false = true → G.Reach I m) :
    ∀ m, (G.fwd X).getD m false = true → G.Reach I m := by
  refine foldl_keeps (P := fun X => ∀ m, X.getD m false = true → G.Reach I m) _
    (fun X n _ hX => ?_) X h
  split
  · rename_i hn
    refine foldl_keeps (P := fun X => ∀ m, X.getD m false = true → G.Reach I m) _
      (fun Y j hj hY m hm => ?_) X hX
    rcases getD_set_true hm with rfl | hm
    · exact .step (hX n hn) (List.mem_range.mp hj)
    · exact hY m hm
  · exact hX

theorem LGraph.fwdN_reach {I : Nat → Prop} : ∀ (f : Nat) (X : Array Bool),
    (∀ m, X.getD m false = true → G.Reach I m) →
    ∀ m, (G.fwdN f X).getD m false = true → G.Reach I m
  | 0, _, h => h
  | f + 1, X, h => by
    simp only [LGraph.fwdN]
    split
    · exact LGraph.fwd_reach h
    · exact LGraph.fwdN_reach f _ (LGraph.fwd_reach h)

/-- **The reachability test is sound**: on a pass, every node is reachable from a node of
    `ini`. -/
theorem LGraph.reachB_sound {I : Nat → Prop} {ini : List Nat} (hini : ∀ n, n ∈ ini → I n)
    (h : G.reachB ini = true) : ∀ n, n < G.size → G.Reach I n := by
  intro n hn
  simp only [LGraph.reachB, List.all_eq_true, List.mem_range] at h
  refine LGraph.fwdN_reach _ _ (fun m hm => ?_) n (h n hn)
  rw [LGraph.getD_marks] at hm
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hm
  exact .init (hini m hm.2) hm.1

end Marks

end LeslieSim
