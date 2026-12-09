import Discipline.BridgeCheck

/-!
# The IR model within its constraints

A model's state and step constraints bound the engine's search (`SpockIR.Constraint`;
`spock_engine/src/search.rs`, `Work::look`): a successor is checked, and it is stored and later
expanded only if it holds the state constraints and the step to it holds the step constraints.
An initial state is treated the same way with the state constraints. So the engine expands
exactly the states reached from an initial state the constraints keep by steps they keep.

This file is the guard of `Discipline.BridgeGuard` for a model's constraints, and the bridge
within it.

* `conGuard c`: initial states that hold the state constraints (`Ctx.stateOk`), steps the
  engine keeps (`Ctx.inModel` answers `true`: `stateOk` of the successor and `stepOk` of the
  step).
* `IRStepC`, `IRReachC` (the states the engine expands), `IRBehaviorC`, `SafeC` (no failing run
  of a label from a state the engine expands), `irSpecC` (the bound model, its actions disabled
  on the steps the constraints exclude).
* `IRChecked`: the states the engine checks: the initial states and the successors of expanded
  states, kept or not. Invariants are evaluated there; `next` is not.
* `ofIR_behaviourC_iff`: the behaviours of `irSpecC` are `IRBehaviorC`, under `Emitted` and
  `SafeC`. `ofIR_behaviourC_checked`: from the checks.
* `conGuard_top` and `irBehaviorC_eq`, `safeC_iff`, `irStepC_iff`: a model without constraints
  has `conGuard = Guard.top`, and the constrained notions are the unconstrained ones.
* `ConDefined`, `conDefinedB`, `conDefined_of_check`: no constraint the engine evaluates fails
  with an error. `stateOk` and `stepOk` read an error as `false`; the engine reports it. Under
  `ConDefined` no error is read as an exclusion.

Beyond the constraints the statements say nothing: a state the engine does not expand has no
`IRStepC` successor, and `SafeC` allows `next` to fail there.
-/

namespace Discipline

open SpockIR
open Composed
open TypedTLA (Behavior)

/-- **The guard of a model's constraints**, as the engine applies them. -/
def conGuard (c : Ctx) : Guard where
  init := c.stateOk
  step s s' := c.stateOk s' && c.stepOk s s'

/-- A step of the IR action `l` that the constraints keep. -/
def IRStepC (c : Ctx) (fuel : Nat) (l : Label) (s s' : Val) : Prop :=
  IRStep c fuel l s s' ∧ c.stateOk s' = true ∧ c.stepOk s s' = true

/-- The states the engine expands: reached by steps the constraints keep. -/
abbrev IRReachC (c : Ctx) (fuel : Nat) (labels : List Label) : Val → Prop :=
  IRReachG c fuel labels (conGuard c)

/-- The behaviours of the IR model within its constraints (`irBehaviorC_iff`). -/
abbrev IRBehaviorC (c : Ctx) (fuel : Nat) (labels : List Label) : (Nat → Val) → Prop :=
  IRBehaviorG c fuel labels (conGuard c)

/-- No label has a failing run from a state the engine expands. -/
abbrev SafeC (c : Ctx) (fuel : Nat) (labels : List Label) : Prop :=
  SafeG c fuel labels (conGuard c)

/-- The bound model within the constraints. -/
abbrev irSpecC (L : Layout) (c : Ctx) (fuel : Nat) (labels : List Label) (t₀ : Val) :
    Spec (Val × Val) Err :=
  irSpecG L c fuel labels t₀ (conGuard c)

/-- **The states the engine checks**: the initial states, and the successors of the states it
expands, whether the constraints keep them or not. -/
def IRChecked (c : Ctx) (fuel : Nat) (labels : List Label) (s : Val) : Prop :=
  IRInit c fuel s ∨ ∃ p l, IRReachC c fuel labels p ∧ l ∈ labels ∧ IRStep c fuel l p s

variable {L : Layout} {c : Ctx} {fuel : Nat} {labels : List Label} {t₀ : Val}

theorem conGuard_step {s s' : Val} :
    (conGuard c).step s s' = true ↔ c.stateOk s' = true ∧ c.stepOk s s' = true := by
  simp [conGuard]

/-- The guard's steps are those the engine's `constrained_in` keeps. -/
theorem conGuard_step_iff_inModel {s s' : Val} :
    (conGuard c).step s s' = true ↔ c.inModel s s' = .ok true :=
  conGuard_step.trans (c.inModel_ok_true s s').symm

theorem irBehaviorC_iff {e : Nat → Val} :
    IRBehaviorC c fuel labels e ↔ (IRInit c fuel (e 0) ∧ c.stateOk (e 0) = true) ∧
      ∀ k, (∃ l ∈ labels, IRStepC c fuel l (e k) (e (k + 1))) ∨ e (k + 1) = e k := by
  simp only [IRBehaviorG, IRStepC, conGuard_step]
  rfl

/-- A state the engine expands is one it checks, and it holds the state constraints. -/
theorem IRReachC.checked {s : Val} (hr : IRReachC c fuel labels s) :
    IRChecked c fuel labels s ∧ c.stateOk s = true := by
  cases hr with
  | init h hg => exact ⟨Or.inl h, hg⟩
  | step hp hl hst hg => exact ⟨Or.inr ⟨_, _, hp, hl, hst⟩, (conGuard_step.1 hg).1⟩

/-- **The behaviours of the bound model within the constraints are the IR's behaviours within
the constraints**: `ofIR_behaviourG_iff` at `conGuard`. -/
theorem ofIR_behaviourC_iff (E : Emitted L c fuel labels t₀) (S : SafeC c fuel labels)
    (b : Behavior (Val × Val)) :
    (irSpecC L c fuel labels t₀).IsBehavior b ↔
      ∃ e, IRBehaviorC c fuel labels e ∧ b = fun k => split L.cf (e k) :=
  ofIR_behaviourG_iff E S b

/-! ## A model without constraints -/

/-- **Without constraints the guard keeps everything.** -/
theorem conGuard_top (h₁ : c.prog.model.constraints = []) (h₂ : c.prog.model.stepConstraints = []) :
    conGuard c = .top := by
  simp only [conGuard, Guard.top, Guard.mk.injEq]
  exact ⟨funext (Ctx.stateOk_nil h₁), funext fun s => funext fun s' => by
    rw [Ctx.stateOk_nil h₁, Ctx.stepOk_nil h₂]; rfl⟩

section Unconstrained

variable (h₁ : c.prog.model.constraints = []) (h₂ : c.prog.model.stepConstraints = [])

include h₁ h₂

theorem irStepC_iff (l : Label) (s s' : Val) : IRStepC c fuel l s s' ↔ IRStep c fuel l s s' := by
  simp [IRStepC, Ctx.stateOk_nil h₁, Ctx.stepOk_nil h₂]

theorem irBehaviorC_eq : IRBehaviorC c fuel labels = IRBehavior c fuel labels := by
  rw [IRBehaviorC, conGuard_top h₁ h₂]

theorem irReachC_eq : IRReachC c fuel labels = IRReach c fuel labels := by
  rw [IRReachC, conGuard_top h₁ h₂]

theorem safeC_iff : SafeC c fuel labels ↔ Safe c fuel labels := by
  rw [SafeC, conGuard_top h₁ h₂]

/-- **Without constraints the constrained bridge is the unconstrained one**: its hypothesis is
`Safe`, and the behaviours are those of `irSpec` and `IRBehavior`. -/
theorem irSpecC_isBehavior_iff (b : Behavior (Val × Val)) :
    (irSpecC L c fuel labels t₀).IsBehavior b ↔ (irSpec L c fuel labels t₀).IsBehavior b := by
  rw [irSpecC, conGuard_top h₁ h₂]
  exact irSpecG_top b

end Unconstrained

/-! ## Constraints that fail with an error -/

/-- **No constraint the engine evaluates fails with an error**: the state constraints on every
initial state, and `inModel` on every step from a state it expands. The engine reports such an
error and stops; `stateOk` and `stepOk` read it as `false`. -/
def ConDefined (c : Ctx) (fuel : Nat) (labels : List Label) : Prop :=
  (∀ s, IRInit c fuel s → ∃ b, c.stateIn s = .ok b) ∧
    ∀ p, IRReachC c fuel labels p → ∀ l ∈ labels, ∀ s, IRStep c fuel l p s →
      ∃ b, c.inModel p s = .ok b

/-- Whether an evaluation answers. -/
def answers {α : Type} : M α → Bool
  | .ok _ => true
  | .error _ => false

theorem answers_spec {α : Type} {m : M α} (h : answers m = true) : ∃ a, m = .ok a := by
  cases m with
  | ok a => exact ⟨a, rfl⟩
  | error e => cases h

/-- The evaluator lists the successors of `a(args)`, and `p` holds of each. -/
def succsAllB (c : Ctx) (fuel : Nat) (p : Val → Bool) (a : ActionId) (args : List Val) : Bool :=
  match runAction c fuel a args with
  | .ok ss => ss.all p
  | .error _ => false

theorem succsAll_spec {p : Val → Bool} {a : ActionId} {args : List Val}
    (h : succsAllB c fuel p a args = true) {s : Val}
    (hs : (actionProg c fuel a args).Run default (.ok () s)) : p s = true := by
  unfold succsAllB at h
  cases hr : runAction c fuel a args with
  | error e => rw [hr] at h; cases h
  | ok ss =>
    rw [hr] at h
    exact List.all_eq_true.1 h s (((runAction_ok hr).2.2 s).2 hs)

/-- The check of `ConDefined` on a list of states that holds the expanded ones. -/
def conDefinedB (c : Ctx) (fuel : Nat) (labels : List Label) (states : List Val) : Bool :=
  succsAllB c fuel (fun s => answers (c.stateIn s)) c.prog.model.init [] &&
    states.all fun p => labels.all fun l =>
      succsAllB c fuel (fun s => answers (c.inModel p s)) l.1 (p :: l.2)

/-- **`ConDefined` from the checks.** -/
theorem conDefined_of_check {states : List Val}
    (hi : invariantGB c fuel labels (conGuard c) states = true)
    (hd : conDefinedB c fuel labels states = true) : ConDefined c fuel labels := by
  simp only [conDefinedB, Bool.and_eq_true, List.all_eq_true] at hd
  exact ⟨fun s hs => answers_spec (succsAll_spec hd.1 hs), fun p hp l hl s hs =>
    answers_spec (succsAll_spec (hd.2 p (reach_of_check hi hp) l hl) hs)⟩

/-- Under `ConDefined`, a successor of an expanded state that the guard excludes fails a
constraint: `inModel` answers `false`. -/
theorem ConDefined.excluded (D : ConDefined c fuel labels) {p s : Val} {l : Label}
    (hp : IRReachC c fuel labels p) (hl : l ∈ labels) (hs : IRStep c fuel l p s)
    (hg : (conGuard c).step p s = false) : c.inModel p s = .ok false := by
  obtain ⟨b, hb⟩ := D.2 p hp l hl s hs
  cases b with
  | false => exact hb
  | true => rw [conGuard_step_iff_inModel.2 hb] at hg; cases hg

/-- **The bridge within the constraints, from checks.** -/
theorem ofIR_behaviourC_checked {states : List Val} (hc : c.prog = L.prog)
    (he : emittedB L c fuel labels t₀ = true)
    (hi : invariantGB c fuel labels (conGuard c) states = true) (b : Behavior (Val × Val)) :
    (irSpecC L c fuel labels t₀).IsBehavior b ↔
      ∃ e, IRBehaviorC c fuel labels e ∧ b = fun k => split L.cf (e k) :=
  ofIR_behaviourG_checked hc he hi b

end Discipline
