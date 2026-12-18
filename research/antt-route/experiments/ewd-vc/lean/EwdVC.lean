/-! Standalone copy of the shallow ewd998 model at N = 4 (formal/Pipeline/Pipeline/Proofs/Ewd998/Shallow.lean)
and its consecution VCs (`step_inv`, Four.lean), with no Pipeline import. Copied by the review's script. -/

namespace Ewd

set_option linter.unusedSimpArgs false

theorem forall_mem_ite_nil {α : Type} (p : Prop) [Decidable p] (l : List α) (P : α → Prop) :
    (∀ y ∈ (if p then l else []), P y) ↔ (p → ∀ y ∈ l, P y) := by
  split <;> simp [*]

/-- A state: `a` is `active`, `c` is `color` (black), `k` is `counter`, `p` is `pending`,
and `pos`, `q`, `tc` are the token's position, sum and colour (black). -/
structure St where
  (a0 a1 a2 a3 : Bool)
  (c0 c1 c2 c3 : Bool)
  (k0 k1 k2 k3 : Int)
  (p0 p1 p2 p3 : Int)
  (pos q : Int)
  (tc : Bool)
  deriving DecidableEq

/-- `state_constraint`. -/
def C (x : St) : Prop :=
  ((x.k0 ≤ 3 ∧ x.p0 ≤ 3) ∧ (x.k1 ≤ 3 ∧ x.p1 ≤ 3) ∧ (x.k2 ≤ 3 ∧ x.p2 ≤ 3) ∧ (x.k3 ≤ 3 ∧ x.p3 ≤ 3)) ∧ x.q ≤ 9

/-- The declared type of the token's position. -/
def posOk (x : St) : Prop := 0 ≤ x.pos ∧ x.pos ≤ 3

/-- `type_ok`. -/
def typeOk (x : St) : Prop := 0 ≤ x.p0 ∧ 0 ≤ x.p1 ∧ 0 ≤ x.p2 ∧ 0 ≤ x.p3

/-- `inv`, Safra's invariant. -/
def inv (x : St) : Prop :=
  x.p0 + x.p1 + x.p2 + x.p3 =
    x.k0 + x.k1 + x.k2 + x.k3 ∧
  ((((x.pos + 1 ≤ 0 → x.a0 = false) ∧ (x.pos + 1 ≤ 1 → x.a1 = false) ∧ (x.pos + 1 ≤ 2 → x.a2 = false) ∧ (x.pos + 1 ≤ 3 → x.a3 = false)) ∧
      (if x.pos = 3 then x.q = 0 else x.q = (if x.pos + 1 ≤ 0 ∧ 0 ≤ 3 then x.k0 else 0) + (if x.pos + 1 ≤ 1 ∧ 1 ≤ 3 then x.k1 else 0) + (if x.pos + 1 ≤ 2 ∧ 2 ≤ 3 then x.k2 else 0) + (if x.pos + 1 ≤ 3 ∧ 3 ≤ 3 then x.k3 else 0))) ∨
    0 < (if 0 ≤ 0 ∧ 0 ≤ x.pos then x.k0 else 0) + (if 0 ≤ 1 ∧ 1 ≤ x.pos then x.k1 else 0) + (if 0 ≤ 2 ∧ 2 ≤ x.pos then x.k2 else 0) + (if 0 ≤ 3 ∧ 3 ≤ x.pos then x.k3 else 0) + x.q ∨
    ((0 ≤ x.pos ∧ x.c0 = true) ∨ (1 ≤ x.pos ∧ x.c1 = true) ∨ (2 ≤ x.pos ∧ x.c2 = true) ∨ (3 ≤ x.pos ∧ x.c3 = true)) ∨
    x.tc = true)

/-- `qb`, the bounds on the token's sum. -/
def qb (x : St) : Prop :=
  x.q ≤ (3 - x.pos) * 3 ∧ 0 - (3 - x.pos) * 3 * 3 ≤ x.q

/-- The inductive invariant without the constraint: the declared type of `pos` and the
model's `inductive` list. -/
def I (x : St) : Prop := posOk x ∧ typeOk x ∧ inv x ∧ qb x

instance (x : St) : Decidable (C x) := by unfold C; infer_instance
instance (x : St) : Decidable (posOk x) := by unfold posOk; infer_instance
instance (x : St) : Decidable (typeOk x) := by unfold typeOk; infer_instance
instance (x : St) : Decidable (inv x) := by unfold inv; infer_instance
instance (x : St) : Decidable (qb x) := by unfold qb; infer_instance
instance (x : St) : Decidable (I x) := by unfold I; infer_instance

/-- What a successor of a state of the model holds of the constraint's bounds on counters
and pending messages: one more. -/
def Near (x : St) : Prop := x.k0 ≤ 4 ∧ x.p0 ≤ 4 ∧ x.k1 ≤ 4 ∧ x.p1 ≤ 4 ∧ x.k2 ≤ 4 ∧ x.p2 ≤ 4 ∧ x.k3 ≤ 4 ∧ x.p3 ≤ 4

/-- The successors, in `next`'s order: `initiate_probe`, `pass_token(i)`, and for each node
`i`: `send_msg(i)` to each other node, `recv_msg(i)`, `deactivate(i)`. -/
def succs (x : St) : List St :=
  (if x.pos = 0 then (if (x.tc = true ∨ x.c0 = true) ∨ 0 < x.k0 + x.q then [{ x with c0 := false, pos := 3, q := 0, tc := false }] else []) else []) ++
  (if x.a1 = false ∧ x.pos = 1 then [{ x with c1 := false, pos := 0, q := x.q + x.k1, tc := (x.c1 || x.tc) }] else []) ++
  (if x.a2 = false ∧ x.pos = 2 then [{ x with c2 := false, pos := 1, q := x.q + x.k2, tc := (x.c2 || x.tc) }] else []) ++
  (if x.a3 = false ∧ x.pos = 3 then [{ x with c3 := false, pos := 2, q := x.q + x.k3, tc := (x.c3 || x.tc) }] else []) ++
  (if x.a0 = true then [{ x with k0 := x.k0 + 1, p1 := x.p1 + 1 }, { x with k0 := x.k0 + 1, p2 := x.p2 + 1 }, { x with k0 := x.k0 + 1, p3 := x.p3 + 1 }] else []) ++
  (if 0 < x.p0 then [{ x with a0 := true, c0 := true, k0 := x.k0 - 1, p0 := x.p0 - 1 }] else []) ++
  (if x.a0 = true then [{ x with a0 := false }] else []) ++
  (if x.a1 = true then [{ x with k1 := x.k1 + 1, p0 := x.p0 + 1 }, { x with k1 := x.k1 + 1, p2 := x.p2 + 1 }, { x with k1 := x.k1 + 1, p3 := x.p3 + 1 }] else []) ++
  (if 0 < x.p1 then [{ x with a1 := true, c1 := true, k1 := x.k1 - 1, p1 := x.p1 - 1 }] else []) ++
  (if x.a1 = true then [{ x with a1 := false }] else []) ++
  (if x.a2 = true then [{ x with k2 := x.k2 + 1, p0 := x.p0 + 1 }, { x with k2 := x.k2 + 1, p1 := x.p1 + 1 }, { x with k2 := x.k2 + 1, p3 := x.p3 + 1 }] else []) ++
  (if 0 < x.p2 then [{ x with a2 := true, c2 := true, k2 := x.k2 - 1, p2 := x.p2 - 1 }] else []) ++
  (if x.a2 = true then [{ x with a2 := false }] else []) ++
  (if x.a3 = true then [{ x with k3 := x.k3 + 1, p0 := x.p0 + 1 }, { x with k3 := x.k3 + 1, p1 := x.p1 + 1 }, { x with k3 := x.k3 + 1, p2 := x.p2 + 1 }] else []) ++
  (if 0 < x.p3 then [{ x with a3 := true, c3 := true, k3 := x.k3 - 1, p3 := x.p3 - 1 }] else []) ++
  (if x.a3 = true then [{ x with a3 := false }] else [])


/-- Opens a state and its invariant `I`, and splits on the token's position, which the ranges
of `inv`'s quantifiers and sums depend on. -/
macro "open_state" x:ident hI:ident : tactic => `(tactic|
  (obtain ⟨⟨hpos0, hpos1⟩, ⟨hp0', hp1', hp2', hp3'⟩, ⟨hsum, hdisj⟩, hq0, hq1⟩ := $hI
   rcases $x:ident with
     ⟨a0, a1, a2, a3, c0, c1, c2, c3, k0, k1, k2, k3, p0, p1, p2, p3, pos, q, tc⟩
   simp only at *
   have hpos : pos = 0 ∨ pos = 1 ∨ pos = 2 ∨ pos = 3 := by omega
   rcases hpos with h | h | h | h <;> subst h))

/-! ### The verification conditions -/

/-- What every successor of a state of the model holds, in the model or not. -/
@[irreducible] def Good (y : St) : Prop := I y ∧ Near y

/-- **Consecution, also for the successors the constraint excludes.** One goal for each
successor and each position of the token. -/
theorem step_inv (x : St) (hC : C x) (hI : I x) : ∀ y ∈ succs x, Good y := by
  obtain ⟨⟨⟨hk0, hp0⟩, ⟨hk1, hp1⟩, ⟨hk2, hp2⟩, hk3, hp3⟩, hq⟩ := hC
  unfold succs
  simp only [List.forall_mem_append, forall_mem_ite_nil, List.forall_mem_cons, List.not_mem_nil,
    false_imp_iff, implies_true, and_true]
  open_state x hI <;> (repeat' first | refine ⟨?_, ?_⟩ | intro _) <;>
    (simp only [Good, I, posOk, typeOk, inv, qb, Near]; grind)


end Ewd
