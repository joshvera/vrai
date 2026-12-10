import Pipeline.Closure

/-!
# Lassos: eventually periodic behaviours, and what holds on them

A `Lasso` is a stem and a non-empty cycle of states. `Lasso.run` is the behaviour that walks
the stem and then the cycle for ever. Nothing is assumed of the states: whether the lasso is a
behaviour of a system is a condition on its `edges`, the steps of the stem and of one round of
the cycle, the step from the cycle's last state back to its first included.

On a run, "infinitely often" is "somewhere on the cycle" and "from some point on" is
"everywhere on the cycle" (`Lasso.infOften_iff`, `Lasso.evAlways_iff`). So `WF` and `SF` of an
action on the run are the finite conditions `FairOn.OnCycle` on the cycle's edges
(`Lasso.holds_iff`), in both directions: a refutation needs the run to be fair for one system
and unfair for another.

`TypedTLA/FairCycle.lean` states the same cycle conditions (`CycleSatisfiesFairness`) and
proves that a fair run exists. Its theorem does not say which run, and a refuted refinement is
a statement about the image of the run itself, so the run is explicit here. A cycle of one
state is a behaviour that stutters for ever, FairCycle's `FairStutterState`.
-/

namespace Pipeline

open TypedTLA

/-- A stem, then a cycle `head :: tail`. -/
structure Lasso (S : Type) where
  pre : List S
  head : S
  tail : List S

namespace Lasso

variable {S : Type}

def cycle (l : Lasso S) : List S := l.head :: l.tail

/-- The stem and one round of the cycle have this many states. -/
def len (l : Lasso S) : Nat := l.pre.length + l.cycle.length

/-- The cycle's state `j`. -/
def cyc (l : Lasso S) (j : Nat) : S := l.cycle.getD j l.head

/-- The stem, then the cycle for ever. -/
def run (l : Lasso S) : Behavior S := fun i =>
  if i < l.pre.length then l.pre.getD i l.head else l.cyc ((i - l.pre.length) % l.cycle.length)

def step (l : Lasso S) (i : Nat) : S × S := (l.run i, l.run (i + 1))

/-- The steps of the stem and of one round of the cycle, closing step included. -/
def edges (l : Lasso S) : List (S × S) := (List.range l.len).map l.step

/-- The steps of one round of the cycle. -/
def cycEdges (l : Lasso S) : List (S × S) :=
  (List.range l.cycle.length).map fun j => l.step (l.pre.length + j)

theorem cycle_pos (l : Lasso S) : 0 < l.cycle.length := Nat.succ_pos _

theorem run_add (l : Lasso S) (a : Nat) :
    l.run (l.pre.length + a) = l.cyc (a % l.cycle.length) := by
  simp only [run, show ¬ l.pre.length + a < l.pre.length by omega, ↓reduceIte,
    Nat.add_sub_cancel_left]

/-- A step on the cycle is the step at the same place of the first round. -/
theorem step_add (l : Lasso S) (a : Nat) :
    l.step (l.pre.length + a) = l.step (l.pre.length + a % l.cycle.length) := by
  simp only [step, Nat.add_assoc, run_add, Nat.mod_mod, Nat.mod_add_mod]

theorem step_mem_cycEdges (l : Lasso S) {m : Nat} (hm : l.pre.length ≤ m) :
    l.step m ∈ l.cycEdges := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [step_add]
  exact List.mem_map.2 ⟨_, List.mem_range.2 (Nat.mod_lt _ l.cycle_pos), rfl⟩

/-- Every step of the cycle is taken again after any point. -/
theorem cycEdges_hit (l : Lasso S) {e : S × S} (he : e ∈ l.cycEdges) (k : Nat) :
    ∃ m, m ≥ k ∧ l.step m = e := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 he
  refine ⟨l.pre.length + (j + l.cycle.length * k), ?_, ?_⟩
  · have := Nat.mul_le_mul_right k l.cycle_pos
    omega
  · rw [step_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (List.mem_range.1 hj)]

theorem cycEdges_sub_edges (l : Lasso S) {e : S × S} (he : e ∈ l.cycEdges) : e ∈ l.edges := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 he
  exact List.mem_map.2 ⟨_, List.mem_range.2 (by have := List.mem_range.1 hj; unfold len; omega),
    rfl⟩

theorem step_mem_edges (l : Lasso S) (m : Nat) : l.step m ∈ l.edges := by
  by_cases h : m < l.len
  · exact List.mem_map.2 ⟨m, List.mem_range.2 h, rfl⟩
  · exact l.cycEdges_sub_edges (l.step_mem_cycEdges (by unfold len at h; omega))

/-- **Infinitely often on the run is somewhere on the cycle.** -/
theorem infOften_iff (l : Lasso S) (Q : S → S → Prop) :
    (∀ k, ∃ m, m ≥ k ∧ Q (l.run m) (l.run (m + 1))) ↔ ∃ e ∈ l.cycEdges, Q e.1 e.2 := by
  constructor
  · intro h
    obtain ⟨m, hm, hq⟩ := h l.pre.length
    exact ⟨l.step m, l.step_mem_cycEdges hm, hq⟩
  · rintro ⟨e, he, hq⟩ k
    obtain ⟨m, hm, rfl⟩ := l.cycEdges_hit he k
    exact ⟨m, hm, hq⟩

/-- **From some point on is everywhere on the cycle.** -/
theorem evAlways_iff (l : Lasso S) (Q : S → S → Prop) :
    (∃ k, ∀ m, m ≥ k → Q (l.run m) (l.run (m + 1))) ↔ ∀ e ∈ l.cycEdges, Q e.1 e.2 := by
  constructor
  · rintro ⟨k, h⟩ e he
    obtain ⟨m, hm, rfl⟩ := l.cycEdges_hit he k
    exact h m hm
  · intro h
    exact ⟨l.pre.length, fun m hm => h _ (l.step_mem_cycEdges hm)⟩

/-- The run takes `N` steps or stutters iff the lasso's edges do. -/
theorem nextOrStutter_iff (l : Lasso S) (N : S → S → Prop) :
    NextOrStutter N l.run ↔ ∀ e ∈ l.edges, N e.1 e.2 ∨ e.2 = e.1 := by
  constructor
  · intro h e he
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
    exact h i
  · intro h i
    exact h _ (l.step_mem_edges i)

end Lasso

/-- A fairness condition on the edges of a cycle: `WF` asks for a state that does not enable
the action, `SF` that no state enables it, or either for a step of the action. -/
def FairOn.OnCycle {S : Type} (a : FairOn S) (es : List (S × S)) : Prop :=
  (if a.strong = true then ∀ e ∈ es, ¬ Enabled a.act e.1 else ∃ e ∈ es, ¬ Enabled a.act e.1) ∨
    ∃ e ∈ es, NonStutterStep a.act e.1 e.2

namespace Lasso

variable {S : Type}

/-- **Fairness on a run is the finite condition on its cycle.** -/
theorem holds_iff (l : Lasso S) (a : FairOn S) : a.Holds l.run ↔ a.OnCycle l.cycEdges := by
  unfold FairOn.Holds FairOn.OnCycle StrongFair WeakFair
  rw [l.infOften_iff (NonStutterStep a.act)]
  split
  · rw [l.evAlways_iff (fun s _ => ¬ Enabled a.act s)]
  · rw [l.infOften_iff (fun s _ => ¬ Enabled a.act s)]

/-- The run is a fair behaviour iff it starts in `I`, its edges are steps or stutters, and
each fairness condition holds on its cycle. -/
theorem fairBehavior_iff (l : Lasso S) (I : S → Prop) (N : S → S → Prop)
    (fair : List (FairOn S)) :
    FairBehavior I N fair l.run ↔
      I (l.run 0) ∧ (∀ e ∈ l.edges, N e.1 e.2 ∨ e.2 = e.1) ∧ ∀ a ∈ fair, a.OnCycle l.cycEdges := by
  unfold FairBehavior
  rw [l.nextOrStutter_iff N]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun a => forall_congr' fun _ => l.holds_iff a

/-- A state predicate holds infinitely often on the run iff it holds somewhere on the cycle. -/
theorem infOften_state_iff (l : Lasso S) (P : S → Prop) :
    (∀ k, ∃ m, m ≥ k ∧ P (l.run m)) ↔ ∃ e ∈ l.cycEdges, P e.1 :=
  l.infOften_iff (fun s _ => P s)

/-- A state of the run from `k` on is a state of the stem from `k` on or a state of the first
round of the cycle. -/
theorem run_from (l : Lasso S) {k m : Nat} (hm : k ≤ m) :
    ∃ i, i < l.len ∧ ¬ (i < k ∧ i < l.pre.length) ∧ l.run m = l.run i := by
  by_cases h : m < l.pre.length
  · exact ⟨m, by unfold len; omega, by omega, rfl⟩
  · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
    refine ⟨l.pre.length + a % l.cycle.length, ?_, by omega, ?_⟩
    · have := Nat.mod_lt a l.cycle_pos
      unfold len; omega
    · rw [run_add, run_add, Nat.mod_mod]

/-- The image of a lasso. -/
def map {T : Type} (F : S → T) (l : Lasso S) : Lasso T := ⟨l.pre.map F, F l.head, l.tail.map F⟩

theorem getD_map {T : Type} (F : S → T) (xs : List S) (j : Nat) (d : S) :
    (xs.map F).getD j (F d) = F (xs.getD j d) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases xs[j]? <;> rfl

/-- The run of the image is the image of the run. -/
theorem run_map {T : Type} (F : S → T) (l : Lasso S) (i : Nat) :
    (l.map F).run i = F (l.run i) := by
  have hc : (l.map F).cycle = l.cycle.map F := rfl
  have hp : (l.map F).pre = l.pre.map F := rfl
  have hh : (l.map F).head = F l.head := rfl
  simp only [run, cyc, hc, hp, hh, List.length_map, getD_map]
  split <;> rfl

end Lasso

end Pipeline

#print axioms Pipeline.Lasso.holds_iff
#print axioms Pipeline.Lasso.fairBehavior_iff
#print axioms Pipeline.Lasso.run_map
