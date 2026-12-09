import Composed.Decide

/-!
# Example: a loop decided from one start state and from no other

`while s ≠ 0 do s := s + 1` over `Nat` (`upLoop`). From `0` it exits at once; from `n + 1` it
runs through every larger number and never exits. All statements are proved.

* It has no global witness: no `Bound` (`no_bound_up`), so no `Finitary` (`no_finitary_up`).
  The global theorems of `Decide.lean` say nothing about it, not even from `0`.
* It has a witness from `0` (`upAt0 : FinitaryAt upLoop 0`): one configuration, closed because
  the body exits there. The search returns the one outcome (`evalFinOn_up`), so by the relative
  theorems the loop halts from `0` with exactly that outcome (`up_exact_zero`), and its total
  correctness is decided there (`up_wp_zero`).
* From `1` it diverges (`up_diverges_succ`) and reaches infinitely many configurations, so no
  witness covers `1`: `FinitaryOn P upLoop` forces `¬ P 1` (`no_finitaryOn_up_one`), and the same
  for every `n + 1` (`no_finitaryOn_up_succ`). The divergence is proved by hand from a recurrent
  set, not by the search: the search decides divergence only where the reach is finite.
* The relative theorems are not the global ones restated: `upAt0` is not of the form
  `Finitary.on w _`, since there is no `w`.
-/

namespace Composed.Examples.DecideFrom

open Composed Composed.Act

/-- The body of `while s ≠ 0 do s := s + 1`. -/
def up : Unit → Act Nat Empty (Unit ⊕ Unit) := fun _ =>
  Act.bind Act.get fun n =>
    match n with
    | 0 => Act.pure (Sum.inr ())
    | m + 1 => Act.bind (Act.set (m + 2)) fun _ => Act.pure (Sum.inl ())

/-- `while s ≠ 0 do s := s + 1`. -/
def upLoop : Act Nat Empty Unit := Act.loop up ()

/-! ## No global witness -/

theorem up_next (m : Nat) : Next up ((), m + 1) ((), m + 2) :=
  run_get_bind.2 (Run.bindOk (run_set.2 rfl) (run_pure.2 rfl))

theorem up_reach (m : Nat) : ∀ n, Reach up ((), m + 1) ((), m + n + 1)
  | 0 => .refl
  | n + 1 => .tail (up_reach m n) (up_next (m + n))

theorem le_sum {l : List (Unit × Nat)} {c : Unit × Nat} (h : c ∈ l) :
    c.2 ≤ (l.map (·.2)).sum := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h; omega

/-- No list holds what the loop reaches from `m + 1`. -/
theorem up_reach_unlisted (m : Nat) (cs : List (Unit × Nat)) :
    ¬ ∀ c, Reach up ((), m + 1) c → c ∈ cs := fun h => by
  have := le_sum (h _ (up_reach m ((cs.map (·.2)).sum)))
  simp only at this
  omega

theorem no_bound_up : Bound up () → False := fun b =>
  up_reach_unlisted 0 (b.cs 1) (b.reach 1)

/-- **The loop has no `Finitary` witness**, although it halts from `0`. -/
theorem no_finitary_up : Finitary upLoop → False := fun w => by
  have key : ∀ {x : Act Nat Empty Unit}, Finitary x → x = upLoop → False := by
    intro x w
    cases w with
    | step h => intro h; cases h
    | bind hx hf => intro h; cases h
    | loop hk b => intro h; cases h; exact no_bound_up b
  exact key w rfl

/-- **No relative witness covers a start `m + 1`**: the reach from there is infinite. -/
theorem no_finitaryOn_up_succ {P : Nat → Prop} (w : FinitaryOn P upLoop) (m : Nat) :
    ¬ P (m + 1) := by
  have key : ∀ {x : Act Nat Empty Unit}, FinitaryOn P x → x = upLoop → ¬ P (m + 1) := by
    intro x w
    cases w with
    | step h => intro h; cases h
    | bind hx hf hQ => intro h; cases h
    | loop hk cs reach =>
      intro h hp
      cases h
      exact up_reach_unlisted m (cs (m + 1)) fun c hr => (reach (m + 1) hp c hr).1
  exact key w rfl

theorem no_finitaryOn_up_one {P : Nat → Prop} (w : FinitaryOn P upLoop) : ¬ P 1 :=
  no_finitaryOn_up_succ w 0

/-- In particular there is no witness from the one start state `1`. -/
theorem no_finitaryAt_up_one : FinitaryAt upLoop 1 → False := fun w =>
  no_finitaryOn_up_one w rfl

/-- **From `m + 1` the loop diverges**, by the recurrent set of the positive states. -/
theorem up_diverges_succ (m : Nat) : upLoop.Diverges (m + 1) :=
  diverges_loop (k := up) (R := fun _ s => 0 < s)
    (fun _ s hs => match s, hs with
      | s + 1, _ => ⟨(), s + 2, up_next s, Nat.succ_pos _⟩)
    (Nat.succ_pos m)

/-! ## The witness from `0` -/

/-- The body has a global witness: it has no loop. -/
def upBody (a : Unit) : Finitary (up a) :=
  .bind .det fun n =>
    match n with
    | 0 => .det
    | _ + 1 => .bind .det fun _ => .det

/-- From `0` the body does not go round again. -/
theorem up_no_next_zero (c : Unit × Nat) : ¬ Next up ((), 0) c := fun h => by
  have h' : (Act.bind Act.get fun n => match n with
      | 0 => (Act.pure (Sum.inr ()) : Act Nat Empty (Unit ⊕ Unit))
      | m + 1 => Act.bind (Act.set (m + 2)) fun _ => Act.pure (Sum.inl ())).Run 0
      (.ok (.inl c.1) c.2) := h
  have h2 : (Act.pure (Sum.inr ()) : Act Nat Empty (Unit ⊕ Unit)).Run 0 (.ok (.inl c.1) c.2) :=
    run_get_bind.1 h'
  cases run_pure.1 h2

/-- **The loop is finitary from `0`**: the one configuration `((), 0)`, closed because the
body exits there. Nothing is owed from any other start. -/
def upAt0 : FinitaryAt upLoop 0 :=
  FinitaryOn.loopClosed (Q := fun _ s => s = 0) (fun a => (upBody a).on _) (fun _ => [((), 0)])
    (fun s hs => by subst hs; exact ⟨List.mem_singleton.2 rfl, rfl⟩)
    (fun s _ c c' hc _ hn => by
      obtain rfl := List.mem_singleton.1 hc
      exact absurd hn (up_no_next_zero c'))

/-- The search from `0`, by evaluation: the loop halts with the state unchanged. -/
theorem evalFinOn_up : evalFinOn upAt0 0 = some [.ok () 0] := by decide

/-- **Decided from `0`** by the relative exactness theorem: the loop halts and its one outcome
is the exit in state `0`. -/
theorem up_exact_zero : upLoop.Halts 0 ∧ ∀ o, upLoop.Run 0 o ↔ o = .ok () 0 := by
  have h := evalFinOn_eq_some upAt0 rfl evalFinOn_up
  exact ⟨h.1, fun o => by rw [← h.2 o]; exact List.mem_singleton⟩

/-- Total correctness from `0`, through `wp_iff_evalFinOn`. -/
theorem up_wp_zero : upLoop.wp (fun _ s => s = 0) (fun _ _ => False) 0 :=
  (wp_iff_evalFinOn upAt0 rfl).2 ⟨_, evalFinOn_up, fun o ho => by
    obtain rfl := List.mem_singleton.1 ho
    rfl⟩

/-- The readings from `0` are decidable from the relative witness. -/
instance : Decidable (upLoop.Halts 0) := (evalFOn_exact upAt0 0 rfl).decHalts

example : upLoop.Halts 0 := by decide

/-- Halting is not the same at the two starts: the relative witness cannot be widened. -/
theorem up_halts_zero_not_one : upLoop.Halts 0 ∧ ¬ upLoop.Halts 1 :=
  ⟨up_exact_zero.1, up_diverges_succ 0⟩

end Composed.Examples.DecideFrom
