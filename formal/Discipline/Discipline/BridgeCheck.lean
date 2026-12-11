import Discipline.BridgeStep

/-!
# The bridge's hypotheses, as checks

`Discipline.BridgeStep` states that the model with effects of an IR model has the IR's
behaviours under two hypotheses, `Emitted` and `SafeG` (`Safe` without a guard). Both are facts about the IR, and this
file decides them with functions the kernel can run:

* `emittedB`: `opsPairB` (operations with a result yield pair literals), `labelB` of every
  label (the action translates, the discipline checker accepts the term, the arity fits), and
  `initsB` (the evaluator lists the initial states, and each holds `t₀` in its carrier field).
  `emitted_of_check` is its soundness.
* `invariantGB c fuel labels G states`: `states` is an inductive invariant within the guard `G`
  that the evaluator confirms. It lists the initial states, and those `G` keeps are among
  `states`; from each of `states` it lists the successors of every label without error, and
  those reached by a step `G` keeps are among `states`. `reach_of_check`: every state the IR
  reaches within `G` is one of `states`; `safe_of_check`: no label has a failing run there.
  `invariantB` is the check at `Guard.top`, for `Safe`.
* `valEq_refl`, `ne_of_valEq`: `valEq` is exact, so a check can show two states different.
* `ofIR_behaviourG_checked`, `ofIR_behaviour_checked`: `ofIR_behaviourG_iff` and
  `ofIR_behaviour_iff` from the two checks.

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
def initsB (c : Ctx) (fuel : Nat) (cf : List Nat) (t₀ : Val) : Bool :=
  match runAction c fuel c.prog.model.init [] with
  | .ok ss => ss.all fun s => match carrierL cf s with
    | some t => valEq t t₀
    | none => false
  | .error _ => false

theorem inits_of_check {cf : List Nat} (h : initsB c fuel cf t₀ = true) {s : Val}
    (hs : IRInit c fuel s) : carrierL cf s = some t₀ := by
  unfold initsB at h
  cases hr : runAction c fuel c.prog.model.init [] with
  | error e => rw [hr] at h; cases h
  | ok ss =>
    rw [hr] at h
    have := List.all_eq_true.1 h s (((runAction_ok hr).2.2 s).2 hs)
    cases hcar : carrierL cf s with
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

/-- The evaluator lists the successors of `a(args)` without error, and those `keep` keeps are
among `states`. -/
def succsInB (c : Ctx) (fuel : Nat) (keep : Val → Bool) (states : List Val) (a : ActionId)
    (args : List Val) : Bool :=
  match runAction c fuel a args with
  | .ok ss => listedB states (ss.filter keep)
  | .error _ => false

theorem succsIn_spec {keep : Val → Bool} {states : List Val} {a : ActionId} {args : List Val}
    (h : succsInB c fuel keep states a args = true) :
    (∀ e s', ¬ (actionProg c fuel a args).Run default (.err e s')) ∧
      ∀ s', (actionProg c fuel a args).Run default (.ok () s') → keep s' = true → s' ∈ states := by
  unfold succsInB at h
  cases hr : runAction c fuel a args with
  | error e => rw [hr] at h; cases h
  | ok ss =>
    rw [hr] at h
    exact ⟨(runAction_ok hr).2.1, fun s' hs hk =>
      mem_of_listedB h (List.mem_filter.2 ⟨((runAction_ok hr).2.2 s').2 hs, hk⟩)⟩

/-- The check that `states` is an inductive invariant of the IR model over the labels within
the guard, with no failing run: the initial states the guard keeps are among `states`, and so
are the successors of every label from each of them by a step the guard keeps. A successor the
guard excludes is listed by the evaluator and need not be in `states`: it is not expanded. -/
def invariantGB (c : Ctx) (fuel : Nat) (labels : List Label) (G : Guard) (states : List Val) :
    Bool :=
  succsInB c fuel G.init states c.prog.model.init [] &&
    states.all fun s => labels.all fun l => succsInB c fuel (G.step s) states l.1 (s :: l.2)

/-- The check of an inductive invariant of the unguarded model. -/
abbrev invariantB (c : Ctx) (fuel : Nat) (labels : List Label) (states : List Val) : Bool :=
  invariantGB c fuel labels .top states

variable {G : Guard}

/-- **Every state the IR reaches within the guard is one of the listed ones.** -/
theorem reach_of_check {states : List Val} (h : invariantGB c fuel labels G states = true)
    {s : Val} (hr : IRReachG c fuel labels G s) : s ∈ states := by
  simp only [invariantGB, Bool.and_eq_true, List.all_eq_true] at h
  induction hr with
  | init hi hg => exact (succsIn_spec h.1).2 _ hi hg
  | step _ hl hst hg ih => exact (succsIn_spec (h.2 _ ih _ hl)).2 _ hst hg

/-- **`SafeG` from the check** (`Safe` at `invariantB`). -/
theorem safe_of_check {states : List Val} (h : invariantGB c fuel labels G states = true) :
    SafeG c fuel labels G := by
  intro s hr l hl ⟨e, s', herr⟩
  have hmem := reach_of_check h hr
  simp only [invariantGB, Bool.and_eq_true, List.all_eq_true] at h
  exact (succsIn_spec (h.2 s hmem l hl)).1 e s' herr

/-- **The behaviours of the guarded bound model are the IR's behaviours within the guard, from
checks.** -/
theorem ofIR_behaviourG_checked {states : List Val} (hc : c.prog = L.prog)
    (he : emittedB L c fuel labels t₀ = true) (hi : invariantGB c fuel labels G states = true)
    (b : Behavior (Val × Val)) :
    (irSpecG L c fuel labels t₀ G).IsBehavior b ↔
      ∃ e, IRBehaviorG c fuel labels G e ∧ b = fun k => split L.cf (e k) :=
  ofIR_behaviourG_iff (emitted_of_check hc he) (safe_of_check hi) b

/-- **The behaviours of the bound model are the IR's behaviours, from checks.** -/
theorem ofIR_behaviour_checked {states : List Val} (hc : c.prog = L.prog)
    (he : emittedB L c fuel labels t₀ = true) (hi : invariantB c fuel labels states = true)
    (b : Behavior (Val × Val)) :
    (irSpec L c fuel labels t₀).IsBehavior b ↔
      ∃ e, IRBehavior c fuel labels e ∧ b = fun k => split L.cf (e k) :=
  ofIR_behaviour_iff (emitted_of_check hc he) (safe_of_check hi) b

end Discipline
