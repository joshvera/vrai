import TypedTLA.Mode

/-!
# Models and the verdict `Safe`

A model is Typed TLA's own syntax: `assumes`, closed expressions about the constants; an `init`
action evaluated in the empty environment; a `next` action evaluated with the current state
bound to `self`; invariants, expressions over `self`; and whether a state without successors
is a failure (`deadlock`, spock's default). Its meaning is Typed TLA's operational semantics:
the transition relation is `evalAction`'s candidate set and an evaluation error is a failure.

`Safe M` is what a spock `ok` on the safety part of a model claims, stated in that semantics
alone. A model carries its evaluation mode (`Model.cfg`): `M.ev` and `M.evA` are
`TypedTLA.evalM` and `evalActionM` under it, and at the default mode they are `eval` and
`evalAction` (`Model.ev_default`, `Model.evA_default`, `safe_default`).

`Safe` is the whole verdict of a `Model.plain` model. A model with state or step constraints,
step properties or a terminal predicate has the verdict `SafeC` (`Pipeline/Constrained.lean`),
which is `Safe` on plain models (`safeC_iff_safe`).
-/

namespace Pipeline

open TypedTLA

instance : Ord Val := ⟨Val.cmp⟩
instance : Inhabited Val := ⟨.bool false⟩

/-- Atoms come in blocks of `blockSize` indices. A model gives each atom type its own block, so
that a symmetry may permute one type's atoms and leave another's alone. -/
def blockSize : Nat := 16

/-- Atom `i` of block `b`. -/
def atomOf (b i : Nat) : Atom := b * blockSize + i

/-- A fairness condition of a model: weak or strong fairness of an action over `self`, which
need not be `next` (spock's `weakly_fair(a)`, `strongly_fair(a)`). -/
structure Fair where
  strong : Bool
  act : Action
  deriving DecidableEq

structure Model where
  assumes : List Expr := []
  init : Action
  next : Action
  invs : List Expr
  deadlock : Bool := true
  /-- The fairness conditions. `Safe` does not speak about them; `Refines` does. -/
  fairness : List Fair := []
  /-- The evaluation mode: the integer mode (`math`, or `checked64` as spock's engine) and
  the depth of recursive functions. The default is `TypedTLA.eval`'s (`Model.ev_default`). -/
  cfg : Cfg := {}
  /-- State constraints, over `self` (spock's `constraints`). `Safe` does not speak about
  them, nor about the three fields below; `SafeC` (`Pipeline/Constrained.lean`) does. -/
  constraints : List Expr := []
  /-- Step constraints, over `self` and `next` (spock's `step_constraints`). -/
  stepConstraints : List Expr := []
  /-- Step properties, over `self` and `next` (spock's `step_properties`). -/
  stepProps : List Expr := []
  /-- When set, a state without successors is a failure only where this is not `true`
  (spock's `terminal`). -/
  terminal : Option Expr := none
  deriving DecidableEq

namespace Model

/-- A model without constraints, step properties or a terminal predicate: one whose whole
safety verdict is `Safe`. -/
def plain (M : Model) : Bool :=
  M.constraints.isEmpty && M.stepConstraints.isEmpty && M.stepProps.isEmpty && M.terminal.isNone

def env (s : Val) : ValEnv := ValEnv.extend (fun _ => none) "self" s

/-- The value of an expression of the model: Typed TLA's, under the model's mode. -/
def ev (M : Model) (ρ : ValEnv) (e : Expr) : EvalRes := evalM M.cfg .empty ρ e

/-- The candidates of an action of the model, and whether it erred: Typed TLA's, under the
model's mode. Structural, so that the kernel reduces it. -/
def evA (M : Model) (ρ : ValEnv) (a : Action) : List Val × Bool := evalActionM M.cfg ρ a

/-- **At the default mode a model's expressions mean what `TypedTLA.eval` says.** -/
theorem ev_default {M : Model} (h : M.cfg = {}) : M.ev = eval := by
  funext ρ e; rw [ev, h, evalM_default]

/-- **At the default mode a model's actions mean what `TypedTLA.evalAction` says.** -/
theorem evA_default {M : Model} (h : M.cfg = {}) : M.evA = evalAction := by
  funext ρ a; rw [evA, h, evalActionM_default]

def Init (M : Model) (s : Val) : Prop := s ∈ (M.evA (fun _ => none) M.init).1

/-- A step of the action `a` over `self`. -/
def Act (M : Model) (a : Action) (s s' : Val) : Prop := s' ∈ (M.evA (env s) a).1

def Next (M : Model) (s s' : Val) : Prop := s' ∈ (M.evA (env s) M.next).1

/-- Every invariant evaluates to `true` at `s`. -/
def Holds (M : Model) (s : Val) : Prop := ∀ φ ∈ M.invs, M.ev (env s) φ = .ok (.bool true)

/-- `s` has a successor, when the model checks deadlock. -/
def NotDead (M : Model) (s : Val) : Prop := M.deadlock = true → (M.evA (env s) M.next).1 ≠ []

/-- The facts about a model that no state carries. -/
def Global (M : Model) : Prop :=
  (∀ φ ∈ M.assumes, M.ev (fun _ => none) φ = .ok (.bool true)) ∧
  (M.evA (fun _ => none) M.init).2 = false ∧ ∃ s, M.Init s

/-- What holds at a reachable state. -/
def Local (M : Model) (s : Val) : Prop :=
  (M.evA (env s) M.next).2 = false ∧ M.Holds s ∧ M.NotDead s

end Model

/-- **The verdict "holds"**: the assumptions hold, `init` does not err and has a state, and
every reachable state steps without error, satisfies every invariant, and (when checked) has
a successor. -/
def Safe (M : Model) : Prop :=
  M.Global ∧ ∀ s, Reachable M.Init M.Next s → M.Local s

/-- **`Safe` at the default mode, in `TypedTLA.eval` and `evalAction` alone.** -/
theorem safe_default {M : Model} (h : M.cfg = {}) :
    Safe M ↔
      (∀ φ ∈ M.assumes, eval (fun _ => none) φ = .ok (.bool true)) ∧
      (evalAction (fun _ => none) M.init).2 = false ∧
      (∃ s, s ∈ (evalAction (fun _ => none) M.init).1) ∧
      ∀ s, Reachable (fun s => s ∈ (evalAction (fun _ => none) M.init).1)
          (fun s s' => s' ∈ (evalAction (Model.env s) M.next).1) s →
        (evalAction (Model.env s) M.next).2 = false ∧
        (∀ φ ∈ M.invs, eval (Model.env s) φ = .ok (.bool true)) ∧
        (M.deadlock = true → (evalAction (Model.env s) M.next).1 ≠ []) := by
  have hI : M.Init = fun s => s ∈ (evalAction (fun _ => none) M.init).1 := by
    funext s; simp only [Model.Init, Model.evA_default h]
  have hN : M.Next = fun s s' => s' ∈ (evalAction (Model.env s) M.next).1 := by
    funext s s'; simp only [Model.Next, Model.evA_default h]
  simp only [Safe, Model.Global, Model.Local, Model.Holds, Model.NotDead, hI, hN,
    Model.ev_default h, Model.evA_default h, and_assoc]

/-- `eval` answered `true`. -/
def isTrue : EvalRes → Bool
  | .ok (.bool true) => true
  | _ => false

theorem isTrue_iff {r : EvalRes} : isTrue r = true ↔ r = .ok (.bool true) := by
  constructor
  · intro h; unfold isTrue at h; split at h <;> first | rfl | cases h
  · intro h; subst h; rfl

/-- A comparison whose `.eq` is equality. -/
def Exact {α : Type} (cmp : α → α → Ordering) : Prop := ∀ x y, cmp x y = .eq ↔ x = y

/-- Equality by a comparison. -/
def eqBy {α : Type} (cmp : α → α → Ordering) (x y : α) : Bool :=
  match cmp x y with
  | .eq => true
  | _ => false

theorem eqBy_iff {α : Type} {cmp : α → α → Ordering} (hc : Exact cmp) {x y : α} :
    eqBy cmp x y = true ↔ x = y := by
  rw [← hc x y]; unfold eqBy; split <;> simp_all

/-- Membership by a comparison, which the kernel reduces faster than derived equality. -/
def memBy {α : Type} (cmp : α → α → Ordering) (x : α) : List α → Bool
  | [] => false
  | y :: ys => match cmp x y with
    | .eq => true
    | _ => memBy cmp x ys

theorem memBy_iff {α : Type} {cmp : α → α → Ordering} (hc : Exact cmp) {x : α} :
    ∀ {ys : List α}, memBy cmp x ys = true ↔ x ∈ ys
  | [] => by simp [memBy]
  | y :: ys => by
    simp only [memBy, List.mem_cons]
    split
    · next he => simp [(hc x y).1 he]
    · next hne =>
      rw [memBy_iff hc]
      exact ⟨Or.inr, fun h => h.resolve_left fun e => hne ((hc x y).2 e)⟩

theorem Val.cmp_exact : Exact Val.cmp := Val.cmp_eq_iff

/-- Membership by `Val.cmp`. -/
abbrev memB (x : Val) (ys : List Val) : Bool := memBy Val.cmp x ys

theorem memB_iff {x : Val} {ys : List Val} : memB x ys = true ↔ x ∈ ys := memBy_iff Val.cmp_exact

theorem memB_sound {x : Val} {ys : List Val} (h : memB x ys = true) : x ∈ ys := memB_iff.1 h

end Pipeline
