import Pipeline.Fair

/-!
# Fair behaviours exist: machine closure from the sub-action condition

A statement about every fair behaviour of a system is vacuous if the system has none. The
fairness conditions of a system are *machine closed* when every finite prefix of a behaviour
extends to a fair behaviour. The usual sufficient condition is that every fairness action is
a sub-action of the next-state relation. `fair_from` and `fair_extends` prove it once, for any
state space (finite or not) and any list of weak and strong conditions, from the weaker
condition `SubAction`: wherever a fairness action is enabled, one of its state-changing steps
is a step of the system.

**The scheduler.** The conditions wait in a queue. At each state the first condition in the
queue whose action is enabled takes a step and moves to the back; if none is enabled the
behaviour stutters. A condition that is enabled and does not step moves towards the front,
because the one that steps was ahead of it. So an action that is enabled infinitely often
steps infinitely often, which is strong fairness, and strong fairness gives weak fairness.

`formal/Cert` proves the same rule for certificate graphs (`LGraph.machineClosed_of_subaction`,
used by `certify_of_subParts`), on its own notion of fairness; this one is on
`TypedTLA.Temporal`'s `WeakFair` and `StrongFair`, which `Refines` uses.
-/

namespace Pipeline

open TypedTLA

/-- `Init`, then `Next` steps or stutters, with every fairness condition. -/
def FairBehavior {S : Type} (I : S → Prop) (N : S → S → Prop) (fair : List (FairOn S))
    (σ : Behavior S) : Prop :=
  I (σ 0) ∧ NextOrStutter N σ ∧ ∀ a ∈ fair, a.Holds σ

/-- **The sub-action condition** on the states `P`: wherever a fairness action is enabled, one
of its state-changing steps is a step of `N`. It holds when every fairness action is a
sub-action of `N`. -/
def SubAction {S : Type} (N : S → S → Prop) (fair : List (FairOn S)) (P : S → Prop) : Prop :=
  ∀ s, P s → ∀ a ∈ fair, Enabled a.act s → ∃ s', NonStutterStep a.act s s' ∧ N s s'

theorem not_inf_often {P : Nat → Prop} (h : ¬ ∀ k, ∃ m, m ≥ k ∧ P m) :
    ∃ k, ∀ m, m ≥ k → ¬ P m :=
  Classical.byContradiction fun h' => h fun k =>
    Classical.byContradiction fun h'' => h' ⟨k, fun m hm hp => h'' ⟨m, hm, hp⟩⟩

/-! ## The queue -/

/-- The first element of `q` that satisfies `p` is ahead of every other that does. -/
theorem find_first {p : Nat → Bool} {i : Nat} : ∀ {q : List Nat}, q.find? p = some i →
    p i = true ∧ i ∈ q ∧ ∀ j, j ∈ q → p j = true → j ≠ i → q.idxOf i < q.idxOf j
  | [], h => by simp at h
  | x :: xs, h => by
    rw [List.find?_cons] at h
    cases hx : p x with
    | true =>
      rw [hx] at h
      cases h
      refine ⟨hx, List.mem_cons_self, fun j _ _ hj => ?_⟩
      simp [List.idxOf_cons, Ne.symm hj]
    | false =>
      rw [hx] at h
      obtain ⟨h1, h2, h3⟩ := find_first h
      have hxi : x ≠ i := fun e => by subst e; rw [h1] at hx; cases hx
      refine ⟨h1, List.mem_cons_of_mem _ h2, fun j hj hp hne => ?_⟩
      have hxj : x ≠ j := fun e => by subst e; rw [hp] at hx; cases hx
      rcases List.mem_cons.1 hj with rfl | hj
      · exact absurd rfl hxj
      · simpa [List.idxOf_cons, hxi, hxj] using h3 j hj hp hne

theorem idxOf_append_mem {j : Nat} {l : List Nat} : ∀ {q : List Nat}, j ∈ q →
    (q ++ l).idxOf j = q.idxOf j
  | [], h => by cases h
  | x :: xs, h => by
    by_cases hx : x = j
    · simp [hx]
    · have := idxOf_append_mem (l := l) ((List.mem_cons.1 h).resolve_left (Ne.symm hx))
      simp [List.idxOf_cons, hx, this]

/-- Moving `i` to the back moves no other element back, and moves forward those behind `i`. -/
theorem idxOf_requeue {i j : Nat} (hji : j ≠ i) : ∀ {q : List Nat}, j ∈ q →
    (q.erase i ++ [i]).idxOf j ≤ q.idxOf j ∧
      (q.idxOf i < q.idxOf j → (q.erase i ++ [i]).idxOf j < q.idxOf j)
  | [], h => by cases h
  | x :: xs, h => by
    by_cases hxi : x = i
    · subst hxi
      have hj : j ∈ xs := (List.mem_cons.1 h).resolve_left hji
      simp [List.idxOf_cons, Ne.symm hji, idxOf_append_mem hj]
    · by_cases hxj : x = j
      · subst hxj
        simp [List.idxOf_cons, hxi]
      · have ih := idxOf_requeue hji (q := xs) ((List.mem_cons.1 h).resolve_left (Ne.symm hxj))
        simpa [List.idxOf_cons, List.erase_cons, hxi, hxj] using ih

/-- One step of the scheduler: the first condition in the queue that `en` says is enabled
steps by `pick` and moves to the back. -/
noncomputable def sched {S : Type} (en : S → Nat → Prop) (pick : S → Nat → S)
    (c : S × List Nat) : S × List Nat :=
  open Classical in
  match c.2.find? (fun i => decide (en c.1 i)) with
  | some i => (pick c.1 i, c.2.erase i ++ [i])
  | none => c

theorem sched_cases {S : Type} (en : S → Nat → Prop) (pick : S → Nat → S) (c : S × List Nat) :
    (sched en pick c = c ∧ ∀ j, j ∈ c.2 → ¬ en c.1 j) ∨
    ∃ i, sched en pick c = (pick c.1 i, c.2.erase i ++ [i]) ∧ en c.1 i ∧ i ∈ c.2 ∧
      ∀ j, j ∈ c.2 → en c.1 j → j ≠ i → c.2.idxOf i < c.2.idxOf j := by
  classical
  unfold sched
  cases h : c.2.find? (fun i => decide (en c.1 i)) with
  | none =>
    refine Or.inl ⟨rfl, fun j hj he => ?_⟩
    have := List.find?_eq_none.1 h j hj
    simp [he] at this
  | some i =>
    obtain ⟨h1, h2, h3⟩ := find_first h
    exact Or.inr ⟨i, rfl, of_decide_eq_true h1, h2,
      fun j hj he hne => h3 j hj (decide_eq_true he) hne⟩

/-! ## The theorems -/

/-- **A fair behaviour from every state.** `P` is closed under steps and satisfies the
sub-action condition: every state of `P` starts a behaviour that satisfies every fairness
condition, weak or strong. -/
theorem fair_from {S : Type} {N : S → S → Prop} {fair : List (FairOn S)} {P : S → Prop}
    (hP : ∀ s s', P s → N s s' → P s') (hsub : SubAction N fair P) (s0 : S) (h0 : P s0) :
    ∃ σ : Behavior S, σ 0 = s0 ∧ NextOrStutter N σ ∧ ∀ a ∈ fair, a.Holds σ := by
  classical
  have hex : ∀ (s : S) (i : Nat), ∃ s', P s → ∀ a : FairOn S, fair[i]? = some a → Enabled a.act s →
      NonStutterStep a.act s s' ∧ N s s' := by
    intro s i
    by_cases h : P s ∧ ∃ a, fair[i]? = some a ∧ Enabled a.act s
    · obtain ⟨hp, a, ha, he⟩ := h
      obtain ⟨s', h1, h2⟩ := hsub s hp a (List.mem_of_getElem? ha) he
      exact ⟨s', fun _ a' ha' _ => by cases ha.symm.trans ha'; exact ⟨h1, h2⟩⟩
    · exact ⟨s, fun hp a ha he => absurd ⟨hp, a, ha, he⟩ h⟩
  let pick : S → Nat → S := fun s i => Classical.choose (hex s i)
  have hpick : ∀ s i, P s → ∀ a : FairOn S, fair[i]? = some a → Enabled a.act s →
      NonStutterStep a.act s (pick s i) ∧ N s (pick s i) :=
    fun s i => Classical.choose_spec (hex s i)
  let en : S → Nat → Prop := fun s i => ∃ a, fair[i]? = some a ∧ Enabled a.act s
  let c : Nat → S × List Nat := fun k =>
    Nat.rec (s0, List.range fair.length) (fun _ c => sched en pick c) k
  have hc : ∀ k, c (k + 1) = sched en pick (c k) := fun _ => rfl
  have hPk : ∀ k, P (c k).1 := by
    intro k
    induction k with
    | zero => exact h0
    | succ k ih =>
      rcases sched_cases en pick (c k) with ⟨h, -⟩ | ⟨i, h, ⟨a, ha, he⟩, -⟩
      · rw [hc, h]; exact ih
      · rw [hc, h]; exact hP _ _ ih (hpick _ i ih a ha he).2
  have hmem : ∀ k i, i < fair.length → i ∈ (c k).2 := by
    intro k i hi
    induction k with
    | zero => exact List.mem_range.2 hi
    | succ k ih =>
      rcases sched_cases en pick (c k) with ⟨h, -⟩ | ⟨i', h, -⟩
      · rw [hc, h]; exact ih
      · rw [hc, h]
        by_cases hii : i = i'
        · subst hii; simp
        · exact List.mem_append_left _ ((List.mem_erase_of_ne hii).2 ih)
  refine ⟨fun k => (c k).1, rfl, fun k => ?_, fun a ha => ?_⟩
  · rcases sched_cases en pick (c k) with ⟨h, -⟩ | ⟨i, h, ⟨a, ha, he⟩, -⟩
    · exact Or.inr (by show (c (k + 1)).1 = _; rw [hc, h])
    · exact Or.inl (by show N _ (c (k + 1)).1; rw [hc, h]; exact (hpick _ i (hPk k) a ha he).2)
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
    have hai : fair[i]? = some fair[i] := List.getElem?_eq_getElem hi
    generalize fair[i] = a at hai
    -- Strong fairness, which gives weak fairness.
    suffices hs : (∃ k, ∀ m, m ≥ k → ¬ Enabled a.act (c m).1) ∨
        (∀ k, ∃ m, m ≥ k ∧ NonStutterStep a.act (c m).1 (c (m + 1)).1) by
      unfold FairOn.Holds
      split
      · exact hs
      · rcases hs with ⟨k, hk⟩ | hs
        · exact Or.inl fun k' => ⟨k + k', by omega, hk _ (by omega)⟩
        · exact Or.inr hs
    by_cases hstep : ∀ k, ∃ m, m ≥ k ∧ NonStutterStep a.act (c m).1 (c (m + 1)).1
    · exact Or.inr hstep
    · obtain ⟨K, hK⟩ := not_inf_often hstep
      -- After `K` the condition never steps, so it never moves back in the queue, and it
      -- moves forward whenever it is enabled.
      have hq : ∀ m, (c (K + m + 1)).2.idxOf i ≤ (c (K + m)).2.idxOf i ∧
          (Enabled a.act (c (K + m)).1 → (c (K + m + 1)).2.idxOf i < (c (K + m)).2.idxOf i) := by
        intro m
        have hin := hmem (K + m) i hi
        rcases sched_cases en pick (c (K + m)) with ⟨h, hno⟩ | ⟨i', h, ⟨a', ha', he'⟩, -, hfirst⟩
        · rw [hc, h]
          exact ⟨Nat.le_refl _, fun he => absurd ⟨a, hai, he⟩ (hno i hin)⟩
        · have hne : i ≠ i' := by
            rintro rfl
            cases hai.symm.trans ha'
            apply hK (K + m) (by omega)
            rw [hc, h]
            exact (hpick _ i (hPk _) a hai he').1
          rw [hc, h]
          have := idxOf_requeue hne hin
          exact ⟨this.1, fun he => this.2 (hfirst i hin ⟨a, hai, he⟩ hne)⟩
      obtain ⟨k0, hk0⟩ := mono_fin (fun m => (c (K + m)).2.idxOf i)
        (fun m => Enabled a.act (c (K + m)).1) (fun m => (hq m).1) (fun m => (hq m).2)
      refine Or.inl ⟨K + k0, fun m hm => ?_⟩
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
      rw [Nat.add_assoc]
      exact hk0 (k0 + d) (by omega)

/-- A fairness condition speaks about a behaviour's suffixes only. -/
theorem FairOn.holds_of_suffix {S : Type} {a : FairOn S} {σ τ : Behavior S} (n : Nat)
    (h : ∀ d, σ (n + d) = τ d) (hτ : a.Holds τ) : a.Holds σ := by
  have often : ∀ {Q : S → S → Prop}, (∀ k, ∃ m, m ≥ k ∧ Q (τ m) (τ (m + 1))) →
      ∀ k, ∃ m, m ≥ k ∧ Q (σ m) (σ (m + 1)) := by
    intro Q hq k
    obtain ⟨m, hm, hQ⟩ := hq k
    exact ⟨n + m, by omega, by rw [h m, show n + m + 1 = n + (m + 1) by omega, h (m + 1)]; exact hQ⟩
  unfold FairOn.Holds at hτ ⊢
  by_cases hst : a.strong = true
  · simp only [hst, ↓reduceIte] at hτ ⊢
    rcases hτ with ⟨k, hk⟩ | hs
    · refine Or.inl ⟨n + k, fun m hm => ?_⟩
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
      rw [Nat.add_assoc, h (k + d)]
      exact hk _ (by omega)
    · exact Or.inr (often hs)
  · simp only [hst] at hτ ⊢
    rcases hτ with hd | hs
    · exact Or.inl (often (Q := fun s _ => ¬ Enabled a.act s) hd)
    · exact Or.inr (often hs)

/-- **Machine closure.** With the sub-action condition on the reachable states, every finite
prefix of a behaviour (`Init`, then steps or stutters) extends to a fair behaviour. -/
theorem fair_extends {S : Type} {I : S → Prop} {N : S → S → Prop} {fair : List (FairOn S)}
    (hsub : SubAction N fair (Reachable I N)) (σ0 : Behavior S) (h0 : I (σ0 0))
    (hN : NextOrStutter N σ0) (n : Nat) :
    ∃ σ, (∀ k, k ≤ n → σ k = σ0 k) ∧ FairBehavior I N fair σ := by
  have hreach : ∀ k, Reachable I N (σ0 k) := fun k => by
    induction k with
    | zero => exact .init h0
    | succ k ih => exact .step ih (hN k)
  obtain ⟨τ, hτ0, hτN, hτF⟩ := fair_from (fun s s' hs h => Reachable.step hs (Or.inl h)) hsub
    (σ0 n) (hreach n)
  let σ : Behavior S := fun k => if k ≤ n then σ0 k else τ (k - n)
  have hpre : ∀ k, k ≤ n → σ k = σ0 k := fun k hk => by simp only [σ, hk, ↓reduceIte]
  have htail : ∀ d, σ (n + d) = τ d := by
    intro d
    by_cases hd : d = 0
    · subst hd; rw [hτ0]; exact hpre n (Nat.le_refl n)
    · simp only [σ, show ¬ n + d ≤ n by omega, ↓reduceIte, Nat.add_sub_cancel_left]
  refine ⟨σ, hpre, by rw [hpre 0 (Nat.zero_le n)]; exact h0, fun k => ?_,
    fun a ha => FairOn.holds_of_suffix n htail (hτF a ha)⟩
  by_cases hk : k < n
  · rw [hpre k (by omega), hpre (k + 1) (by omega)]; exact hN k
  · obtain ⟨d, rfl⟩ : ∃ d, k = n + d := ⟨k - n, by omega⟩
    rw [htail d, show n + d + 1 = n + (d + 1) by omega, htail (d + 1)]
    exact hτN d

end Pipeline
