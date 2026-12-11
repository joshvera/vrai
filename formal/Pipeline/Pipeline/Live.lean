import Pipeline.Verify
import Pipeline.View

/-!
# Liveness under weak fairness: `◇□P` and `P ~> Q`

`Stab M P` and `LeadsTo M P Q` are stated on `TypedTLA.Temporal`: behaviours are
`NextOrStutter M.Next`, fairness is `WeakFair M.Next`, and both count only non-stuttering steps.

Two generic theorems over a representation relation carry the proofs, as `rep_sound` does for
safety: `stab_rep` and `leadsTo_rep`. Both take a rank `X → Nat` on the checked set.

The checks are written once, on a `View` of the system (`View.stabAt`, `View.leadsOK`), and
proved once (`View.stab_sound`, `View.leads_sound`) with `R s x := C s ∧ enc s = x`. They take
the rank as any function, so the rank is untrusted: the theorems hold for every rank and every
tree. `checkStab` and `checkLeads` are the checks on Typed TLA values (`Model.view`), where
`enc` is the identity; `Pipeline/IR/Live.lean` has them on IR values.
`verifyStabK`/`verifyStabN` and `verifyLeadsK`/`verifyLeadsN` compute the trees and a rank
inside the term (`RankTree`, longest paths by iteration).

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

theorem reachable_of_behavior {S : Type} {I : S → Prop} {N : S → S → Prop} {σ : Behavior S}
    (h0 : I (σ 0)) (hN : NextOrStutter N σ) : ∀ k, Reachable I N (σ k)
  | 0 => .init h0
  | k + 1 => .step (reachable_of_behavior h0 hN k) (hN k)

theorem yes_iff {o : Option Bool} : yes o = true ↔ o = some true := by
  unfold yes; split <;> simp_all

theorem no_iff {o : Option Bool} : no o = true ↔ o = some false := by
  unfold no; split <;> simp_all

/-! ## The checks, on a view -/

namespace View

variable {X : Type} (V : View X)

/-- At `x`: no move raises the rank; where `p` does not answer `true`, a move exists and every
move lowers it. -/
def stabAt (p : X → Option Bool) (rk : X → Nat) (x : X) : Bool :=
  match V.moves x with
  | some ms =>
    if yes (p x) then ms.all (fun y => decide (rk y ≤ rk x))
    else !ms.isEmpty && ms.all (fun y => decide (rk y < rk x))
  | none => false

/-- At a state `x` of `u` where `q` does not answer `true`: a move exists, and every move
enters `q` or stays in `u` at a lower rank. -/
def leadsAt (q : X → Option Bool) (u : Tree X) (rk : X → Nat) (x : X) : Bool :=
  yes (q x) ||
    match V.moves x with
    | some ms =>
      !ms.isEmpty && ms.all (fun y => yes (q y) || (u.mem V.cmp y && decide (rk y < rk x)))
    | none => false

/-- Every state of `t` where `p` does not answer `false` and `q` does not answer `true` is in
`u`; `leadsAt` at every state of `u`. `u` is meant to hold the states reachable from a `p ∧ ¬q`
state before `q`. -/
def leadsOK (p q : X → Option Bool) (t u : Tree X) (rk : X → Nat) : Bool :=
  t.all (fun x => no (p x) || yes (q x) || u.mem V.cmp x) && u.all (V.leadsAt q u rk)

section sound
variable {V} {S : Type} {enc : S → X} {C I : S → Prop} {N : S → S → Prop} {P Q : S → Prop}
  {p q : X → Option Bool} {t u : Tree X} {rk : X → Nat}

/-- **`◇□P` on a view**: `stab_rep` with a state represented by its encoding. -/
theorem stab_sound (hV : V.Sound enc C I N) (hp : PredSound enc C P p)
    (hT : Closed enc C I N (· ∈ t.toList)) (h : t.all (V.stabAt p rk) = true)
    (σ : Behavior S) (h0 : I (σ 0)) (hN : NextOrStutter N σ) (hF : WeakFair N σ) :
    ∃ k, ∀ m, k ≤ m → P (σ m) := by
  refine stab_rep I N P (fun s x => C s ∧ enc s = x) (· ∈ t.toList) rk
    (fun s hs => ⟨enc s, ⟨(hT.init s hs).1, rfl⟩, (hT.init s hs).2⟩) ?_ ?_ σ h0 hN hF
  · rintro s x s' ⟨hc, rfl⟩ hx hn hne
    have hs := Tree.all_sound h _ hx
    unfold stabAt at hs
    split at hs
    · next ms hms =>
      obtain ⟨hc', hm⟩ := (hV.moves hc hms).1 s' hn hne
      refine ⟨enc s', ⟨hc', rfl⟩, (hT.step s s' hc hx hn).2, ?_⟩
      by_cases hy : yes (p (enc s)) = true
      · simp only [hy, ite_true, List.all_eq_true, decide_eq_true_eq] at hs
        exact ⟨hs _ hm, fun hnp => absurd ((hp s true hc (yes_iff.1 hy)).2 rfl) hnp⟩
      · simp only [hy, Bool.false_eq_true, ite_false, Bool.and_eq_true, List.all_eq_true,
          decide_eq_true_eq] at hs
        exact ⟨Nat.le_of_lt (hs.2 _ hm), fun _ => hs.2 _ hm⟩
    · cases hs
  · rintro s x ⟨hc, rfl⟩ hx hnp
    have hs := Tree.all_sound h _ hx
    unfold stabAt at hs
    split at hs
    · next ms hms =>
      have hy : ¬ yes (p (enc s)) = true := fun hy => hnp ((hp s true hc (yes_iff.1 hy)).2 rfl)
      simp only [hy, Bool.false_eq_true, ite_false, Bool.and_eq_true, Bool.not_eq_true',
        List.isEmpty_eq_false_iff] at hs
      obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ hs.1
      obtain ⟨s', hn, hne, -⟩ := (hV.moves hc hms).2 w hw
      exact ⟨s', hn, hne⟩
    · cases hs

/-- **`P ~> Q` on a view**: `leadsTo_rep` with `P` strengthened by reachability. -/
theorem leads_sound (hV : V.Sound enc C I N) (hp : PredSound enc C P p)
    (hq : PredSound enc C Q q) (hT : Closed enc C I N (· ∈ t.toList))
    (h : V.leadsOK p q t u rk = true)
    (σ : Behavior S) (h0 : I (σ 0)) (hN : NextOrStutter N σ) (hF : WeakFair N σ) :
    ∀ k, P (σ k) → ∃ m, m ≥ k ∧ Q (σ m) := by
  simp only [leadsOK, Bool.and_eq_true] at h
  obtain ⟨hP, hU⟩ := h
  have hmem : ∀ {y : X}, u.mem V.cmp y = true → y ∈ u.toList :=
    Tree.mem_sound fun y x => (hV.cmp y x).1
  have hnq : ∀ {s : S}, C s → ¬ Q s → yes (q (enc s)) = false := fun hc hn =>
    Bool.eq_false_iff.2 fun hy => hn ((hq _ true hc (yes_iff.1 hy)).2 rfl)
  intro k hk
  refine leadsTo_rep N (fun s => Reachable I N s ∧ P s) Q (fun s x => C s ∧ enc s = x)
    (· ∈ u.toList) rk ?_ ?_ ?_ σ hN hF k ⟨reachable_of_behavior h0 hN k, hk⟩
  · rintro s ⟨hr, hps⟩ hn
    obtain ⟨hc, ht⟩ := hT.reach hr
    have hs := Tree.all_sound hP _ ht
    simp only [Bool.or_eq_true, hnq hc hn, Bool.false_eq_true, or_false] at hs
    rcases hs with hs | hs
    · exact absurd ((hp s false hc (no_iff.1 hs)).1 hps) (by simp)
    · exact ⟨enc s, ⟨hc, rfl⟩, hmem hs⟩
  · rintro s x s' ⟨hc, rfl⟩ hx hn hstep hne
    have hs := Tree.all_sound hU _ hx
    simp only [leadsAt, hnq hc hn, Bool.false_or] at hs
    split at hs
    · next ms hms =>
      obtain ⟨hc', hm⟩ := (hV.moves hc hms).1 s' hstep hne
      simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hs
      rcases hs.2 _ hm with hq' | ⟨hin, hlt⟩
      · exact Or.inl ((hq s' true hc' (yes_iff.1 hq')).2 rfl)
      · exact Or.inr ⟨enc s', ⟨hc', rfl⟩, hmem hin, hlt⟩
    · cases hs
  · rintro s x ⟨hc, rfl⟩ hx hn
    have hs := Tree.all_sound hU _ hx
    simp only [leadsAt, hnq hc hn, Bool.false_or] at hs
    split at hs
    · next ms hms =>
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hs
      obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ hs.1
      obtain ⟨s', hstep, hne, -⟩ := (hV.moves hc hms).2 w hw
      exact ⟨s', hstep, hne⟩
    · cases hs

end sound

end View

/-! ## An untrusted rank, computed in the term -/

/-- A graph on the states of a tree, with a rank per state: `succ` are the edges that count,
`w` is what each of them adds. The states are a view's representations here and orbit
representatives in `Pipeline.IR.LiveSym`. -/
inductive RankTree (X : Type) where
  | leaf
  | node (l : RankTree X) (x : X) (succ : List X) (w : Nat) (rk : Nat) (r : RankTree X)

namespace RankTree

variable {X : Type} (cmp : X → X → Ordering)

/-- The rank of `y`, `0` when absent. -/
def get (y : X) : RankTree X → Nat
  | leaf => 0
  | node l x _ _ k r => match cmp y x with
    | .lt => get y l
    | .eq => k
    | .gt => get y r

/-- The graph on `t`'s states, in `t`'s shape, all ranks `0`. -/
def ofTree (succ : X → List X) (w : X → Nat) : Tree X → RankTree X
  | .leaf => leaf
  | .node l x r => node (ofTree succ w l) x (succ x) (w x) 0 (ofTree succ w r)

/-- One round: every rank becomes the largest `rank s' + w` over its edges, read from `whole`.
The flag says whether a rank changed. -/
def round (whole : RankTree X) : RankTree X → RankTree X × Bool
  | leaf => (leaf, false)
  | node l x ss w k r =>
    let k' := ss.foldl (fun m s' => max m (whole.get cmp s' + w)) 0
    match round whole l, round whole r with
    | (l', cl), (r', cr) => (node l' x ss w k' r', cl || cr || k' != k)

/-- Rounds until nothing changes, at most `fuel`. On a graph whose weighted cycles all have
weight `0` the result is the longest weighted path from each state. -/
def iterate : Nat → RankTree X → RankTree X
  | 0, g => g
  | fuel + 1, g => match round cmp g g with
    | (g', true) => iterate fuel g'
    | (g', false) => g'

end RankTree

namespace View

variable {X : Type} (V : View X)

/-- The moves of `x`, none where the view errs. -/
def movesOr (x : X) : List X := (V.moves x).getD []

/-- A rank for `stabAt`: the largest number of moves out of `¬p` states on a path from `x`. -/
def stabRank (p : X → Option Bool) (t : Tree X) (fuel : Nat) : RankTree X :=
  (RankTree.ofTree V.movesOr (fun x => if yes (p x) then 0 else 1) t).iterate V.cmp fuel

/-- The `p ∧ ¬q` states of `t` and what they reach before `q`. -/
def leadsRegion (p q : X → Option Bool) (t : Tree X) (fuel : Nat) : Tree X :=
  Tree.search V.cmp (fun x => if yes (q x) then [] else (V.next x).getD [])
    (t.toList.filter fun x => !no (p x) && !yes (q x)) fuel

/-- A rank for `leadsAt`: the longest path of moves between `¬q` states from `x`. -/
def leadsRank (q : X → Option Bool) (u : Tree X) (fuel : Nat) : RankTree X :=
  (RankTree.ofTree
    (fun x => if yes (q x) then [] else (V.movesOr x).filter fun y => !yes (q y))
    (fun _ => 1) u).iterate V.cmp fuel

/-- `stabAt` at every state of a tree, with the rank computed from it. -/
def stabOn (p : X → Option Bool) (t : Tree X) (fuel : Nat) : Bool :=
  let g := V.stabRank p t fuel
  t.all (V.stabAt p (g.get V.cmp ·))

/-- `leadsOK` on a tree, with the region and the rank computed from it. -/
def leadsOn (p q : X → Option Bool) (t : Tree X) (fuel : Nat) : Bool :=
  let u := V.leadsRegion p q t fuel
  let g := V.leadsRank q u fuel
  V.leadsOK p q t u (g.get V.cmp ·)

end View

/-! ## The verdicts -/

/-- **`◇□P` under `WF(next)`**: every fair behaviour of `M` has a suffix on which `P` is `true`. -/
def Stab (M : Model) (P : Expr) : Prop :=
  ∀ σ : Behavior Val, M.Init (σ 0) → NextOrStutter M.Next σ → WeakFair M.Next σ →
    ∃ k, ∀ m, k ≤ m → M.ev (Model.env (σ m)) P = .ok (.bool true)

/-- **`P ~> Q` under `WF(next)`**: on every fair behaviour of `M`, a point where `P` is `true`
is followed (or met) by one where `Q` is `true`. -/
def LeadsTo (M : Model) (P Q : Expr) : Prop :=
  ∀ σ : Behavior Val, M.Init (σ 0) → NextOrStutter M.Next σ → WeakFair M.Next σ →
    ∀ k, M.ev (Model.env (σ k)) P = .ok (.bool true) →
      ∃ m, m ≥ k ∧ M.ev (Model.env (σ m)) Q = .ok (.bool true)

/-! ## On Typed TLA values -/

/-- The successors of `s` by the action `a`. -/
def succs (M : Model) (a : Action) (s : Val) : List Val := (M.evA (Model.env s) a).1

theorem mem_succs {M : Model} {a : Action} {s s' : Val} : s' ∈ succs M a s ↔ M.Act a s s' :=
  Iff.rfl

/-- `next`'s successors of `s`, or `none` where `next` errs, as the IR's view reads them. -/
def nextOk (M : Model) (s : Val) : Option (List Val) :=
  match M.evA (Model.env s) M.next with
  | (l, false) => some l
  | (_, true) => none

theorem nextOk_some {M : Model} {s : Val} {l : List Val} (h : nextOk M s = some l) :
    l = succs M M.next s ∧ (M.evA (Model.env s) M.next).2 = false := by
  unfold nextOk at h
  split at h
  · next l' e => cases h; simp [succs, e]
  · cases h

/-- `init`'s states, or `none` where `init` errs. -/
def initOk (M : Model) : Option (List Val) :=
  match M.evA (fun _ => none) M.init with
  | (l, false) => some l
  | (_, true) => none

theorem initOk_some {M : Model} {l : List Val} (h : initOk M = some l) :
    l = (M.evA (fun _ => none) M.init).1 ∧ (M.evA (fun _ => none) M.init).2 = false := by
  unfold initOk at h
  split at h
  · next l' e => cases h; simp [e]
  · cases h

/-- **A model as the checks read it**: Typed TLA values, which represent themselves. `init`
and `next` answer only where they do not err (`initOk`, `nextOk`), as the IR's view, so a
check that reads the spec's at an image fails where it errs (`ImagesOk`,
`Pipeline/Refine.lean`). -/
def Model.view (M : Model) : View Val where
  cmp := Val.cmp
  init := initOk M
  next := nextOk M
  fair := M.fairness.map fun a => (a.strong, fun s => some (succs M a.act s))

/-- The successors of the action `a`, read off `evA`, are its steps. -/
theorem actSound_succs (M : Model) (a : Action) :
    ActSound id (fun _ => True) (M.Act a) (fun s => some (succs M a s)) := by
  rintro s l - h
  cases h
  exact ⟨fun s' h => ⟨trivial, mem_succs.2 h⟩, fun w hw => ⟨w, mem_succs.1 hw, rfl⟩⟩

theorem Model.view_sound (M : Model) : M.view.Sound id (fun _ => True) M.Init M.Next where
  cmp := Val.cmp_exact
  inj := fun _ _ _ _ h => h
  init := by
    rintro l h
    obtain ⟨rfl, -⟩ := initOk_some h
    exact ⟨fun s h => ⟨trivial, h⟩, fun w hw => ⟨w, hw, rfl⟩⟩
  next := fun s l hs h => by
    obtain ⟨rfl, -⟩ := nextOk_some h
    exact actSound_succs M M.next s _ hs rfl

/-- `φ` evaluates to `true` at `s`. -/
def holdsB (M : Model) (φ : Expr) (s : Val) : Bool := isTrue (M.ev (Model.env s) φ)

theorem holdsB_iff {M : Model} {φ : Expr} {s : Val} :
    holdsB M φ s = true ↔ M.ev (Model.env s) φ = .ok (.bool true) := isTrue_iff

/-- The expression `φ` of the model as a view's predicate. -/
def holds (M : Model) (φ : Expr) (s : Val) : Option Bool := some (holdsB M φ s)

theorem holds_sound (M : Model) (φ : Expr) :
    PredSound id (fun _ => True) (fun s => M.ev (Model.env s) φ = .ok (.bool true))
      (holds M φ) := by
  rintro s b - h
  cases h
  exact holdsB_iff.symm

/-- The states of a checked tree: initial states are in it and moves stay in it. -/
theorem checkTree_closed {M : Model} {t : VTree} (h : checkTree M t = true) :
    Closed id (fun _ => True) M.Init M.Next (· ∈ t.toList) := by
  simp only [checkTree, Bool.and_eq_true] at h
  exact ⟨fun s hs => ⟨trivial, (checkGlobal_sound h.1).2 s hs⟩, fun s s' _ hs hn =>
    ⟨trivial, (checkAt_sound (VTree.all_sound h.2 s hs)).2 s' hn⟩⟩

/-- `checkTree` on `t`, and `stabAt` at every state of `t`. -/
def checkStab (M : Model) (P : Expr) (t : VTree) (rk : Val → Nat) : Bool :=
  checkTree M t && t.all (M.view.stabAt (holds M P) rk)

theorem stab_sound {M : Model} {P : Expr} {t : VTree} {rk : Val → Nat}
    (h : checkStab M P t rk = true) : Safe M ∧ Stab M P := by
  simp only [checkStab, Bool.and_eq_true] at h
  exact ⟨checkTree_sound M t h.1,
    View.stab_sound M.view_sound (holds_sound M P) (checkTree_closed h.1) h.2⟩

/-- `checkTree` on `t`, and `leadsOK` on `t` and the region `u`. -/
def checkLeads (M : Model) (P Q : Expr) (t u : VTree) (rk : Val → Nat) : Bool :=
  checkTree M t && M.view.leadsOK (holds M P) (holds M Q) t u rk

theorem leadsTo_sound {M : Model} {P Q : Expr} {t u : VTree} {rk : Val → Nat}
    (h : checkLeads M P Q t u rk = true) : Safe M ∧ LeadsTo M P Q := by
  simp only [checkLeads, Bool.and_eq_true] at h
  exact ⟨checkTree_sound M t h.1,
    View.leads_sound M.view_sound (holds_sound M P) (holds_sound M Q) (checkTree_closed h.1) h.2⟩

/-! ## Search, rank and check in one closed term -/

/-- `checkStab` on a tree, with the rank computed from it. -/
def stabOn (M : Model) (P : Expr) (t : VTree) (fuel : Nat) : Bool :=
  checkTree M t && M.view.stabOn (holds M P) t fuel

/-- `checkLeads` on a tree, with the region and the rank computed from it. -/
def leadsOn (M : Model) (P Q : Expr) (t : VTree) (fuel : Nat) : Bool :=
  checkTree M t && M.view.leadsOn (holds M P) (holds M Q) t fuel

theorem stabOn_sound {M : Model} {P : Expr} {t : VTree} {fuel : Nat}
    (h : stabOn M P t fuel = true) : Safe M ∧ Stab M P :=
  stab_sound (rk := ((M.view.stabRank (holds M P) t fuel).get Val.cmp ·)) h

theorem leadsOn_sound {M : Model} {P Q : Expr} {t : VTree} {fuel : Nat}
    (h : leadsOn M P Q t fuel = true) : Safe M ∧ LeadsTo M P Q :=
  leadsTo_sound (u := M.view.leadsRegion (holds M P) (holds M Q) t fuel)
    (rk := ((M.view.leadsRank (holds M Q) (M.view.leadsRegion (holds M P) (holds M Q) t fuel) fuel).get
      Val.cmp ·)) h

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
    (h : verifyStabK M P fuel = true) : Safe M ∧ Stab M P := stabOn_sound h

theorem verifyLeadsK_sound {M : Model} {P Q : Expr} {fuel : Nat}
    (h : verifyLeadsK M P Q fuel = true) : Safe M ∧ LeadsTo M P Q := leadsOn_sound h

theorem verifyStabN_sound {M : Model} {P : Expr} (h : verifyStabN M P = true) :
    Safe M ∧ Stab M P := by
  unfold verifyStabN at h
  split at h
  · exact stabOn_sound h
  · cases h

theorem verifyLeadsN_sound {M : Model} {P Q : Expr} (h : verifyLeadsN M P Q = true) :
    Safe M ∧ LeadsTo M P Q := by
  unfold verifyLeadsN at h
  split at h
  · exact leadsOn_sound h
  · cases h

end Pipeline
