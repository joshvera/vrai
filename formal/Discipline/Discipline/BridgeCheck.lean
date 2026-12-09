import Discipline.BridgeStep

/-!
# The bridge's hypotheses, as checks

`Discipline.BridgeStep` states that the model with effects of an IR model has the IR's
behaviours under two hypotheses, `Emitted` and `Safe`. Both are facts about the IR, and this
file decides them with functions the kernel can run:

* `emittedB`: `opsPairB` (operations with a result yield pair literals), `labelB` of every
  label (the action translates, the discipline checker accepts the term, the arity fits), and
  `initsB` (the evaluator lists the initial states, and each holds `t₀` in its carrier field).
  `emitted_of_check` is its soundness.
* `invariantB c fuel labels states`: `states` is an inductive invariant that the evaluator
  confirms. It lists the initial states among `states`, and from each of `states` it lists the
  successors of every label without error and among `states`. `reach_of_check`: every state
  the IR reaches is one of `states`; `safe_of_check`: no label has a failing run there.
* `valEq_refl`, `ne_of_valEq`: `valEq` is exact, so a check can show two states different.
* `ofIR_behaviour_checked`: `ofIR_behaviour_iff` from the two checks.

`states` is any list; `Discipline.upTo` computes one for a model with finitely many states.
A model with infinitely many reachable states has no such list, and for it `Safe` is a
hypothesis to prove another way.
-/

namespace Discipline

open SpockIR
open Composed
open TypedTLA (Behavior)

variable {L : Layout} {c : Ctx} {fuel : Nat} {labels : List Label} {t₀ : Val}

/-! ## `Emitted` -/

/-- The check that the evaluator lists the initial states and each holds `t₀` in its carrier
field. -/
def initsB (c : Ctx) (fuel : Nat) (cf : Nat) (t₀ : Val) : Bool :=
  match runAction c fuel c.prog.model.init [] with
  | .ok ss => ss.all fun s => match carrier cf s with
    | some t => valEq t t₀
    | none => false
  | .error _ => false

theorem inits_of_check {cf : Nat} (h : initsB c fuel cf t₀ = true) {s : Val}
    (hs : IRInit c fuel s) : carrier cf s = some t₀ := by
  unfold initsB at h
  cases hr : runAction c fuel c.prog.model.init [] with
  | error e => rw [hr] at h; cases h
  | ok ss =>
    rw [hr] at h
    have := List.all_eq_true.1 h s (((runAction_ok hr).2.2 s).2 hs)
    cases hcar : carrier cf s with
    | none => rw [hcar] at this; cases this
    | some t => rw [hcar] at this; rw [valEq_sound this]

/-- The check of `Emitted`. -/
def emittedB (L : Layout) (c : Ctx) (fuel : Nat) (labels : List Label) (t₀ : Val) : Bool :=
  opsPairB L && labels.all (labelB L) && initsB c fuel L.cf t₀

/-- **`Emitted` from the check.** -/
theorem emitted_of_check (hc : c.prog = L.prog) (h : emittedB L c fuel labels t₀ = true) :
    Emitted L c fuel labels t₀ := by
  simp only [emittedB, Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨hc, opsPair_of_check hc h.1.1, h.1.2, fun _ hs => inits_of_check h.2 hs⟩

/-! ## Distinct values -/

mutual
theorem valEq_refl : ∀ a : Val, valEq a a = true
  | .bool _ | .int _ => by simp [valEq]
  | .atom _ _ => by simp [valEq]
  | .struct _ xs | .tuple xs | .set xs | .seq xs => by simp [valEq, valEqL_refl xs]
  | .ctor _ _ xs => by simp [valEq, valEqL_refl xs]
  | .map xs => by simp [valEq, valEqP_refl xs]

theorem valEqL_refl : ∀ as : List Val, valEqL as as = true
  | [] => rfl
  | a :: as => by simp [valEqL, valEq_refl a, valEqL_refl as]

theorem valEqP_refl : ∀ as : List (Val × Val), valEqP as as = true
  | [] => rfl
  | (a, x) :: as => by simp [valEqP, valEq_refl a, valEq_refl x, valEqP_refl as]
end

/-- Values the check tells apart are different. -/
theorem ne_of_valEq {a b : Val} (h : valEq a b = false) : a ≠ b :=
  fun he => Bool.false_ne_true (h.symm.trans (he ▸ valEq_refl a))

/-! ## `Safe` -/

/-- Every value of `ss` is, as a term, one of `states`. -/
def listedB (states ss : List Val) : Bool := ss.all fun s => states.any (valEq s)

theorem mem_of_listedB {states ss : List Val} (h : listedB states ss = true) {s : Val}
    (hs : s ∈ ss) : s ∈ states := by
  obtain ⟨x, hx, he⟩ := List.any_eq_true.1 (List.all_eq_true.1 h s hs)
  exact valEq_sound he ▸ hx

/-- The evaluator lists the successors of `a(args)` without error, and among `states`. -/
def succsInB (c : Ctx) (fuel : Nat) (states : List Val) (a : ActionId) (args : List Val) : Bool :=
  match runAction c fuel a args with
  | .ok ss => listedB states ss
  | .error _ => false

theorem succsIn_spec {states : List Val} {a : ActionId} {args : List Val}
    (h : succsInB c fuel states a args = true) :
    (∀ e s', ¬ (actionProg c fuel a args).Run default (.err e s')) ∧
      ∀ s', (actionProg c fuel a args).Run default (.ok () s') → s' ∈ states := by
  unfold succsInB at h
  cases hr : runAction c fuel a args with
  | error e => rw [hr] at h; cases h
  | ok ss =>
    rw [hr] at h
    exact ⟨(runAction_ok hr).2.1, fun s' hs => mem_of_listedB h (((runAction_ok hr).2.2 s').2 hs)⟩

/-- The check that `states` is an inductive invariant of the IR model over the labels, with no
failing run: the initial states are among `states`, and so are the successors of every label
from each of them. -/
def invariantB (c : Ctx) (fuel : Nat) (labels : List Label) (states : List Val) : Bool :=
  succsInB c fuel states c.prog.model.init [] &&
    states.all fun s => labels.all fun l => succsInB c fuel states l.1 (s :: l.2)

/-- **Every state the IR reaches is one of the listed ones.** -/
theorem reach_of_check {states : List Val} (h : invariantB c fuel labels states = true) {s : Val}
    (hr : IRReach c fuel labels s) : s ∈ states := by
  simp only [invariantB, Bool.and_eq_true, List.all_eq_true] at h
  induction hr with
  | init hi => exact (succsIn_spec h.1).2 _ hi
  | step _ hl hst ih => exact (succsIn_spec (h.2 _ ih _ hl)).2 _ hst

/-- **`Safe` from the check.** -/
theorem safe_of_check {states : List Val} (h : invariantB c fuel labels states = true) :
    Safe c fuel labels := by
  intro s hr l hl ⟨e, s', herr⟩
  have hmem := reach_of_check h hr
  simp only [invariantB, Bool.and_eq_true, List.all_eq_true] at h
  exact (succsIn_spec (h.2 s hmem l hl)).1 e s' herr

/-- **The behaviours of the bound model are the IR's behaviours, from checks.** -/
theorem ofIR_behaviour_checked {states : List Val} (hc : c.prog = L.prog)
    (he : emittedB L c fuel labels t₀ = true) (hi : invariantB c fuel labels states = true)
    (b : Behavior (Val × Val)) :
    (irSpec L c fuel labels t₀).IsBehavior b ↔
      ∃ e, IRBehavior c fuel labels e ∧ b = fun k => split L.cf (e k) :=
  ofIR_behaviour_iff (emitted_of_check hc he) (safe_of_check hi) b

end Discipline
