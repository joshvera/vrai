import Pipeline.Verify
import TypedTLA.Temporal

/-!
# Liveness under weak fairness: `◇□P` and `P ~> Q`

`Stab M P` and `LeadsTo M P Q` are stated on `TypedTLA.Temporal`: behaviours are
`NextOrStutter M.Next`, fairness is `WeakFair M.Next`, and both count only non-stuttering steps.

Two generic theorems over a representation relation carry the proofs, as `rep_sound` does for
safety: `stab_rep` and `leadsTo_rep`. Both take a rank `X → Nat` on the checked set.

`checkStab` and `checkLeads` are their instances on Typed TLA values with `R` equality. They take
the rank as any function `Val → Nat`, so the rank is untrusted: `stab_sound` and `leadsTo_sound`
hold for every rank and every tree. `verifyStabK`/`verifyStabN` and `verifyLeadsK`/`verifyLeadsN`
compute the trees and a rank inside the term (`RankTree`, longest paths by iteration).

The checks are sound. Their completeness is not proved: a rejection means nothing.
-/

namespace Pipeline

open TypedTLA

/-! ## The generic theorems -/

/-- A sequence that never increases and decreases whenever `D` holds meets `D` finitely often. -/
theorem mono_fin (a : Nat → Nat) (D : Nat → Prop) (hm : ∀ k, a (k + 1) ≤ a k)
    (hd : ∀ k, D k → a (k + 1) < a k) : ∃ k0, ∀ m, k0 ≤ m → ¬ D m := by
  have mono : ∀ k d, a (k + d) ≤ a k := by
    intro k d; induction d with
    | zero => exact Nat.le_refl _
    | succ d ih => exact Nat.le_trans (hm (k + d)) ih
  suffices ∀ n k, a k ≤ n → ∃ k0, ∀ m, k0 ≤ m → ¬ D m from this (a 0) 0 (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro k hk
    refine ⟨k, fun m hm' hD => ?_⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm'
    have := mono k d; have := hd _ hD; omega
  | succ n ih =>
    intro k hk
    by_cases h : ∃ m, k ≤ m ∧ D m
    · obtain ⟨m, hm', hD⟩ := h
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm'
      have := mono k d; have := hd _ hD
      exact ih (k + d + 1) (by omega)
    · exact ⟨k, fun m hm' hD => h ⟨m, hm', hD⟩⟩

/-- **`◇□P` under `WF(N)`.** Every initial state is represented in `T`; a state-changing step
from a represented state is represented again, never raises the rank, and lowers it when `P`
fails; a represented state where `P` fails is enabled. `R` need not be functional. -/
theorem stab_rep {S X : Type} (I : S → Prop) (N : S → S → Prop) (P : S → Prop)
    (R : S → X → Prop) (T : X → Prop) (rk : X → Nat)
    (hI : ∀ s, I s → ∃ x, R s x ∧ T x)
    (hS : ∀ s x s', R s x → T x → N s s' → s' ≠ s →
      ∃ x', R s' x' ∧ T x' ∧ rk x' ≤ rk x ∧ (¬ P s → rk x' < rk x))
    (hE : ∀ s x, R s x → T x → ¬ P s → Enabled N s)
    (σ : Behavior S) (h0 : I (σ 0)) (hN : NextOrStutter N σ) (hF : WeakFair N σ) :
    ∃ k, ∀ m, k ≤ m → P (σ m) := by
  let Sub := fun k => {x : X // R (σ k) x ∧ T x}
  have hnext : ∀ k (x : Sub k), ∃ y : Sub (k + 1),
      rk y.1 ≤ rk x.1 ∧ (σ (k + 1) ≠ σ k → ¬ P (σ k) → rk y.1 < rk x.1) := by
    intro k x
    by_cases he : σ (k + 1) = σ k
    · exact ⟨⟨x.1, by rw [he]; exact x.2⟩, Nat.le_refl _, fun h => absurd he h⟩
    · rcases hN k with h | h
      · obtain ⟨x', h1, h2, h3, h4⟩ := hS _ x.1 _ x.2.1 x.2.2 h he
        exact ⟨⟨x', h1, h2⟩, h3, fun _ hp => h4 hp⟩
      · exact absurd h he
  obtain ⟨x0, hx0⟩ := hI _ h0
  let g : (k : Nat) → Sub k := fun k =>
    Nat.rec (motive := Sub) ⟨x0, hx0⟩ (fun k x => Classical.choose (hnext k x)) k
  have hg : ∀ k, rk (g (k + 1)).1 ≤ rk (g k).1 ∧
      (σ (k + 1) ≠ σ k → ¬ P (σ k) → rk (g (k + 1)).1 < rk (g k).1) :=
    fun k => Classical.choose_spec (hnext k (g k))
  obtain ⟨k0, hk0⟩ := mono_fin (fun k => rk (g k).1) (fun k => σ (k + 1) ≠ σ k ∧ ¬ P (σ k))
    (fun k => (hg k).1) (fun k h => (hg k).2 h.1 h.2)
  refine ⟨k0, fun m hm => Classical.byContradiction fun hp => ?_⟩
  have stay : ∀ d, σ (m + d) = σ m := by
    intro d; induction d with
    | zero => rfl
    | succ d ih =>
      have := hk0 (m + d) (by omega)
      rw [ih] at this
      have h' : σ (m + d + 1) = σ m := Classical.byContradiction fun hne => this ⟨hne, hp⟩
      exact h'
  rcases hF with h | h
  · obtain ⟨m', hm', hne⟩ := h m
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm'
    rw [stay d] at hne
    exact hne (hE _ (g m).1 (g m).2.1 (g m).2.2 hp)
  · obtain ⟨m', hm', hs⟩ := h m
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm'
    exact hs.2 (by rw [show m + d + 1 = m + (d + 1) from rfl, stay (d + 1), stay d])

/-- **`P ~> Q` under `WF(N)`.** Every `P ∧ ¬Q` state is represented in `T`; a state-changing
step from a represented `¬Q` state enters `Q` or is represented again at a lower rank; a
represented `¬Q` state is enabled. -/
theorem leadsTo_rep {S X : Type} (N : S → S → Prop) (P Q : S → Prop)
    (R : S → X → Prop) (T : X → Prop) (rk : X → Nat)
    (hP : ∀ s, P s → ¬ Q s → ∃ x, R s x ∧ T x)
    (hS : ∀ s x s', R s x → T x → ¬ Q s → N s s' → s' ≠ s →
            Q s' ∨ ∃ x', R s' x' ∧ T x' ∧ rk x' < rk x)
    (hE : ∀ s x, R s x → T x → ¬ Q s → Enabled N s)
    (σ : Behavior S) (hN : NextOrStutter N σ) (hF : WeakFair N σ) :
    ∀ k, P (σ k) → ∃ m, m ≥ k ∧ Q (σ m) := by
  intro k hPk
  apply Classical.byContradiction
  intro hno
  have hq : ∀ d, ¬ Q (σ (k + d)) := fun d h => hno ⟨k + d, by omega, h⟩
  let Sub := fun d => {x : X // R (σ (k + d)) x ∧ T x}
  have hnext : ∀ d (x : Sub d), ∃ y : Sub (d + 1),
      rk y.1 ≤ rk x.1 ∧ (σ (k + d + 1) ≠ σ (k + d) → rk y.1 < rk x.1) := by
    intro d x
    by_cases he : σ (k + d + 1) = σ (k + d)
    · exact ⟨⟨x.1, by show R (σ (k + d + 1)) _ ∧ _; rw [he]; exact x.2⟩, Nat.le_refl _,
        fun h => absurd he h⟩
    · rcases hN (k + d) with h | h
      · rcases hS _ x.1 _ x.2.1 x.2.2 (hq d) h he with hQ | ⟨x', h1, h2, h3⟩
        · exact absurd hQ (hq (d + 1))
        · exact ⟨⟨x', h1, h2⟩, Nat.le_of_lt h3, fun _ => h3⟩
      · exact absurd h he
  obtain ⟨x0, hx0⟩ := hP _ hPk (hq 0)
  let g : (d : Nat) → Sub d := fun d =>
    Nat.rec (motive := Sub) ⟨x0, hx0⟩ (fun d x => Classical.choose (hnext d x)) d
  have hg : ∀ d, rk (g (d + 1)).1 ≤ rk (g d).1 ∧
      (σ (k + d + 1) ≠ σ (k + d) → rk (g (d + 1)).1 < rk (g d).1) :=
    fun d => Classical.choose_spec (hnext d (g d))
  obtain ⟨k0, hk0⟩ := mono_fin (fun d => rk (g d).1) (fun d => σ (k + d + 1) ≠ σ (k + d))
    (fun d => (hg d).1) (fun d h => (hg d).2 h)
  have stay : ∀ d, σ (k + k0 + d) = σ (k + k0) := by
    intro d; induction d with
    | zero => rfl
    | succ d ih =>
      have := hk0 (k0 + d) (by omega)
      have h' : σ (k + (k0 + d) + 1) = σ (k + (k0 + d)) := Classical.byContradiction this
      rw [show k + k0 + (d + 1) = k + (k0 + d) + 1 by omega, h', ← ih]
      congr 1; omega
  rcases hF with h | h
  · obtain ⟨m', hm', hne⟩ := h (k + k0)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm'
    rw [stay d] at hne
    exact hne (hE _ (g k0).1 (g k0).2.1 (g k0).2.2 (hq k0))
  · obtain ⟨m', hm', hs⟩ := h (k + k0)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm'
    exact hs.2 (by rw [show k + k0 + d + 1 = k + k0 + (d + 1) from rfl, stay (d + 1), stay d])

/-! ## The verdicts -/

/-- **`◇□P` under `WF(next)`**: every fair behaviour of `M` has a suffix on which `P` is `true`. -/
def Stab (M : Model) (P : Expr) : Prop :=
  ∀ σ : Behavior Val, M.Init (σ 0) → NextOrStutter M.Next σ → WeakFair M.Next σ →
    ∃ k, ∀ m, k ≤ m → eval (Model.env (σ m)) P = .ok (.bool true)

/-- **`P ~> Q` under `WF(next)`**: on every fair behaviour of `M`, a point where `P` is `true`
is followed (or met) by one where `Q` is `true`. -/
def LeadsTo (M : Model) (P Q : Expr) : Prop :=
  ∀ σ : Behavior Val, M.Init (σ 0) → NextOrStutter M.Next σ → WeakFair M.Next σ →
    ∀ k, eval (Model.env (σ k)) P = .ok (.bool true) →
      ∃ m, m ≥ k ∧ eval (Model.env (σ m)) Q = .ok (.bool true)

/-! ## What the checks evaluate -/

/-- Equality by `Val.cmp`. -/
def eqB (x y : Val) : Bool :=
  match Val.cmp x y with
  | .eq => true
  | _ => false

theorem eqB_iff {x y : Val} : eqB x y = true ↔ x = y := by
  rw [← Val.cmp_eq_iff x y]; unfold eqB; split <;> simp_all

/-- `φ` evaluates to `true` at `s`. -/
def holdsB (φ : Expr) (s : Val) : Bool := isTrue (eval (Model.env s) φ)

theorem holdsB_iff {φ : Expr} {s : Val} :
    holdsB φ s = true ↔ eval (Model.env s) φ = .ok (.bool true) := isTrue_iff

/-- The state-changing successors of `s`. -/
def moves (M : Model) (s : Val) : List Val :=
  (evA (Model.env s) M.next).1.filter (fun s' => !eqB s' s)

theorem mem_moves {M : Model} {s s' : Val} : s' ∈ moves M s ↔ M.Next s s' ∧ s' ≠ s := by
  simp [moves, Model.Next, evA_eq, ← eqB_iff]

theorem enabled_of_moves {M : Model} {s : Val} (h : (moves M s).isEmpty = false) :
    Enabled M.Next s := by
  obtain ⟨s', hs'⟩ := List.exists_mem_of_ne_nil _ (List.isEmpty_eq_false_iff.1 h)
  exact ⟨s', mem_moves.1 hs'⟩

/-! ## `checkStab` -/

/-- At `s`: no move raises the rank; where `P` fails, a move exists and every move lowers it. -/
def stabAt (M : Model) (P : Expr) (rk : Val → Nat) (s : Val) : Bool :=
  let ms := moves M s
  if holdsB P s then ms.all (fun s' => decide (rk s' ≤ rk s))
  else !ms.isEmpty && ms.all (fun s' => decide (rk s' < rk s))

/-- `checkTree` on `t`, and `stabAt` at every state of `t`. -/
def checkStab (M : Model) (P : Expr) (t : VTree) (rk : Val → Nat) : Bool :=
  checkTree M t && t.all (stabAt M P rk)

/-- The states of a checked tree: initial states are in it and moves stay in it. -/
theorem checkTree_closed {M : Model} {t : VTree} (h : checkTree M t = true) :
    (∀ s, M.Init s → s ∈ t.toList) ∧ ∀ s s', s ∈ t.toList → M.Next s s' → s' ∈ t.toList := by
  simp only [checkTree, Bool.and_eq_true] at h
  exact ⟨(checkGlobal_sound h.1).2, fun s s' hs hn =>
    (checkAt_sound (VTree.all_sound h.2 s hs)).2 s' hn⟩

theorem stab_sound {M : Model} {P : Expr} {t : VTree} {rk : Val → Nat}
    (h : checkStab M P t rk = true) : Safe M ∧ Stab M P := by
  simp only [checkStab, Bool.and_eq_true] at h
  obtain ⟨hT, hS⟩ := h
  obtain ⟨hInit, hClosed⟩ := checkTree_closed hT
  refine ⟨checkTree_sound M t hT, fun σ h0 hN hF => ?_⟩
  refine stab_rep M.Init M.Next (fun s => eval (Model.env s) P = .ok (.bool true)) (· = ·)
    (· ∈ t.toList) rk (fun s hs => ⟨s, rfl, hInit s hs⟩) ?_ ?_ σ h0 hN hF
  · rintro s x s' rfl hx hn hne
    have hs := VTree.all_sound hS s hx
    have hm : s' ∈ moves M s := mem_moves.2 ⟨hn, hne⟩
    refine ⟨s', rfl, hClosed s s' hx hn, ?_⟩
    unfold stabAt at hs
    by_cases hp : holdsB P s = true
    · simp only [hp, ite_true, List.all_eq_true, decide_eq_true_eq] at hs
      exact ⟨hs s' hm, fun hnp => absurd (holdsB_iff.1 hp) hnp⟩
    · simp only [hp, Bool.false_eq_true, ite_false, Bool.and_eq_true, List.all_eq_true,
        decide_eq_true_eq] at hs
      exact ⟨Nat.le_of_lt (hs.2 s' hm), fun _ => hs.2 s' hm⟩
  · rintro s x rfl hx hnp
    have hs := VTree.all_sound hS s hx
    unfold stabAt at hs
    have hp : ¬ holdsB P s = true := fun hp => hnp (holdsB_iff.1 hp)
    simp only [hp, Bool.false_eq_true, ite_false, Bool.and_eq_true, Bool.not_eq_true'] at hs
    exact enabled_of_moves hs.1

/-! ## `checkLeads` -/

/-- At a `¬Q` state `s` of `u`: a move exists, and every move enters `Q` or stays in `u` at a
lower rank. -/
def leadsAt (M : Model) (Q : Expr) (u : VTree) (rk : Val → Nat) (s : Val) : Bool :=
  holdsB Q s ||
    (let ms := moves M s
     !ms.isEmpty && ms.all (fun s' => holdsB Q s' || (u.mem s' && decide (rk s' < rk s))))

/-- `checkTree` on `t`; every `P ∧ ¬Q` state of `t` is in `u`; `leadsAt` at every state of `u`.
`u` is meant to hold the states reachable from a `P ∧ ¬Q` state before `Q`. -/
def checkLeads (M : Model) (P Q : Expr) (t u : VTree) (rk : Val → Nat) : Bool :=
  checkTree M t && t.all (fun s => !holdsB P s || holdsB Q s || u.mem s) &&
    u.all (leadsAt M Q u rk)

theorem reachable_of_behavior {M : Model} {σ : Behavior Val} (h0 : M.Init (σ 0))
    (hN : NextOrStutter M.Next σ) : ∀ k, Reachable M.Init M.Next (σ k)
  | 0 => .init h0
  | k + 1 => .step (reachable_of_behavior h0 hN k) (hN k)

theorem leadsTo_sound {M : Model} {P Q : Expr} {t u : VTree} {rk : Val → Nat}
    (h : checkLeads M P Q t u rk = true) : Safe M ∧ LeadsTo M P Q := by
  simp only [checkLeads, Bool.and_eq_true] at h
  obtain ⟨⟨hT, hP⟩, hU⟩ := h
  refine ⟨checkTree_sound M t hT, fun σ h0 hN hF k hk => ?_⟩
  refine leadsTo_rep M.Next
    (fun s => Reachable M.Init M.Next s ∧ eval (Model.env s) P = .ok (.bool true))
    (fun s => eval (Model.env s) Q = .ok (.bool true)) (· = ·) (· ∈ u.toList) rk ?_ ?_ ?_
    σ hN hF k ⟨reachable_of_behavior h0 hN k, hk⟩
  · rintro s ⟨hr, hp⟩ hnq
    have hs := VTree.all_sound hP s (checkTree_reach hT s hr)
    have hq : holdsB Q s = false := Bool.eq_false_iff.2 fun hq => hnq (holdsB_iff.1 hq)
    simp only [holdsB_iff.2 hp, hq, Bool.not_true, Bool.false_or] at hs
    exact ⟨s, rfl, VTree.mem_sound hs⟩
  · rintro s x s' rfl hx hnq hn hne
    have hs := VTree.all_sound hU s hx
    have hq : holdsB Q s = false := Bool.eq_false_iff.2 fun hq => hnq (holdsB_iff.1 hq)
    simp only [leadsAt, hq, Bool.false_or, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
      decide_eq_true_eq] at hs
    rcases hs.2 s' (mem_moves.2 ⟨hn, hne⟩) with hq' | ⟨hm, hlt⟩
    · exact Or.inl (holdsB_iff.1 hq')
    · exact Or.inr ⟨s', rfl, VTree.mem_sound hm, hlt⟩
  · rintro s x rfl hx hnq
    have hs := VTree.all_sound hU s hx
    have hq : holdsB Q s = false := Bool.eq_false_iff.2 fun hq => hnq (holdsB_iff.1 hq)
    simp only [leadsAt, hq, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at hs
    exact enabled_of_moves hs.1

/-! ## An untrusted rank, computed in the term -/

/-- A graph on the nodes of a tree, with a rank per node: `succ` are the edges that count,
`w` is what each of them adds. The nodes are Typed TLA states here and orbit representatives
in `Pipeline.IR.LiveSym`. -/
inductive RankTree (α : Type) where
  | leaf
  | node (l : RankTree α) (x : α) (succ : List α) (w : Nat) (rk : Nat) (r : RankTree α)

namespace RankTree

variable {α : Type}

/-- The rank of `y`, `0` when absent. -/
def get (cmp : α → α → Ordering) (y : α) : RankTree α → Nat
  | leaf => 0
  | node l x _ _ k r => match cmp y x with
    | .lt => get cmp y l
    | .eq => k
    | .gt => get cmp y r

/-- The graph on `t`'s nodes, in `t`'s shape, all ranks `0`. -/
def ofTree (succ : α → List α) (w : α → Nat) : Tree α → RankTree α
  | .leaf => leaf
  | .node l x r => node (ofTree succ w l) x (succ x) (w x) 0 (ofTree succ w r)

/-- One round: every rank becomes the largest `rank s' + w` over its edges, read from `whole`.
The flag says whether a rank changed. -/
def round (cmp : α → α → Ordering) (whole : RankTree α) : RankTree α → RankTree α × Bool
  | leaf => (leaf, false)
  | node l x ss w k r =>
    let k' := ss.foldl (fun m s' => max m (whole.get cmp s' + w)) 0
    match round cmp whole l, round cmp whole r with
    | (l', cl), (r', cr) => (node l' x ss w k' r', cl || cr || k' != k)

/-- Rounds until nothing changes, at most `fuel`. On a graph whose weighted cycles all have
weight `0` the result is the longest weighted path from each node. -/
def iterate (cmp : α → α → Ordering) : Nat → RankTree α → RankTree α
  | 0, g => g
  | fuel + 1, g => match round cmp g g with
    | (g', true) => iterate cmp fuel g'
    | (g', false) => g'

end RankTree

/-- A rank for `checkStab`: the largest number of moves out of `¬P` states on a path from `s`. -/
def stabRank (M : Model) (P : Expr) (t : VTree) (fuel : Nat) : RankTree Val :=
  (RankTree.ofTree (moves M) (fun s => if holdsB P s then 0 else 1) t).iterate Val.cmp fuel

/-- The `P ∧ ¬Q` states of `t` and what they reach before `Q`. -/
def leadsRegion (M : Model) (P Q : Expr) (t : VTree) (fuel : Nat) : VTree :=
  SearchK.searchFrom { M with next := .req (.not Q) M.next }
    (t.toList.filter (fun s => holdsB P s && !holdsB Q s)) fuel

/-- A rank for `checkLeads`: the longest path of moves between `¬Q` states from `s`. -/
def leadsRank (M : Model) (Q : Expr) (u : VTree) (fuel : Nat) : RankTree Val :=
  (RankTree.ofTree
    (fun s => if holdsB Q s then [] else (moves M s).filter (fun s' => !holdsB Q s'))
    (fun _ => 1) u).iterate Val.cmp fuel

/-! ## Search, rank and check in one closed term -/

/-- `checkStab` on a tree, with the rank computed from it. -/
def stabOn (M : Model) (P : Expr) (t : VTree) (fuel : Nat) : Bool :=
  let g := stabRank M P t fuel
  checkStab M P t (g.get Val.cmp ·)

/-- `checkLeads` on a tree, with the region and the rank computed from it. -/
def leadsOn (M : Model) (P Q : Expr) (t : VTree) (fuel : Nat) : Bool :=
  let u := leadsRegion M P Q t fuel
  let g := leadsRank M Q u fuel
  checkLeads M P Q t u (g.get Val.cmp ·)

/-- `◇□P` for the kernel. `fuel` bounds the search's depth and the rank's rounds. -/
def verifyStabK (M : Model) (P : Expr) (fuel : Nat := 1000) : Bool :=
  stabOn M P (SearchK.search M fuel) fuel

/-- `P ~> Q` for the kernel. -/
def verifyLeadsK (M : Model) (P Q : Expr) (fuel : Nat := 1000) : Bool :=
  leadsOn M P Q (SearchK.search M fuel) fuel

/-- `◇□P` for the compiler. A rank needs at most as many rounds as there are states. -/
def verifyStabN (M : Model) (P : Expr) : Bool :=
  match searchSorted M with
  | .ok S => stabOn M P (Tree.ofList S) (S.length + 1)
  | .error _ => false

/-- `P ~> Q` for the compiler. -/
def verifyLeadsN (M : Model) (P Q : Expr) : Bool :=
  match searchSorted M with
  | .ok S => leadsOn M P Q (Tree.ofList S) (S.length + 1)
  | .error _ => false

theorem verifyStabK_sound {M : Model} {P : Expr} {fuel : Nat}
    (h : verifyStabK M P fuel = true) : Safe M ∧ Stab M P := stab_sound h

theorem verifyLeadsK_sound {M : Model} {P Q : Expr} {fuel : Nat}
    (h : verifyLeadsK M P Q fuel = true) : Safe M ∧ LeadsTo M P Q := leadsTo_sound h

theorem verifyStabN_sound {M : Model} {P : Expr} (h : verifyStabN M P = true) :
    Safe M ∧ Stab M P := by
  unfold verifyStabN at h
  split at h
  · exact stab_sound h
  · cases h

theorem verifyLeadsN_sound {M : Model} {P Q : Expr} (h : verifyLeadsN M P Q = true) :
    Safe M ∧ LeadsTo M P Q := by
  unfold verifyLeadsN at h
  split at h
  · exact leadsTo_sound h
  · cases h

end Pipeline
