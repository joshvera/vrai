import TypedTLA.Actions
import TypedTLA.Inductive

/-!
# Models and the verdict `Safe`

A model is Typed TLA's own syntax: `assumes`, closed expressions about the constants; an `init`
action evaluated in the empty environment; a `next` action evaluated with the current state
bound to `self`; invariants, expressions over `self`; and whether a state without successors
is a failure (`deadlock`, spock's default). Its meaning is Typed TLA's operational semantics:
the transition relation is `evalAction`'s candidate set and an evaluation error is a failure.

`Safe M` is what a spock `ok` on the safety part of a model claims, stated in that semantics
alone. `evA` is a structural copy of `evalAction` (which uses well-founded recursion and does
not reduce in the kernel), and `evA_eq` proves them equal.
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

structure Model where
  assumes : List Expr := []
  init : Action
  next : Action
  invs : List Expr
  deadlock : Bool := true
  /-- The fairness conditions. `Safe` does not speak about them; `Refines` does. -/
  fairness : List Fair := []

namespace Model

def env (s : Val) : ValEnv := ValEnv.extend (fun _ => none) "self" s

def Init (M : Model) (s : Val) : Prop := s ∈ (evalAction (fun _ => none) M.init).1

/-- A step of the action `a` over `self`. -/
def Act (a : Action) (s s' : Val) : Prop := s' ∈ (evalAction (env s) a).1

def Next (M : Model) (s s' : Val) : Prop := s' ∈ (evalAction (env s) M.next).1

/-- Every invariant evaluates to `true` at `s`. -/
def Holds (M : Model) (s : Val) : Prop := ∀ φ ∈ M.invs, eval (env s) φ = .ok (.bool true)

/-- `s` has a successor, when the model checks deadlock. -/
def NotDead (M : Model) (s : Val) : Prop := M.deadlock = true → (evalAction (env s) M.next).1 ≠ []

/-- The facts about a model that no state carries. -/
def Global (M : Model) : Prop :=
  (∀ φ ∈ M.assumes, eval (fun _ => none) φ = .ok (.bool true)) ∧
  (evalAction (fun _ => none) M.init).2 = false ∧ ∃ s, M.Init s

/-- What holds at a reachable state. -/
def Local (M : Model) (s : Val) : Prop :=
  (evalAction (env s) M.next).2 = false ∧ M.Holds s ∧ M.NotDead s

end Model

/-- **The verdict "holds"**: the assumptions hold, `init` does not err and has a state, and
every reachable state steps without error, satisfies every invariant, and (when checked) has
a successor. -/
def Safe (M : Model) : Prop :=
  M.Global ∧ ∀ s, Reachable M.Init M.Next s → M.Local s

mutual
/-- `evalAction` by structural recursion, so that the kernel reduces it. -/
def evA (ρ : ValEnv) : Action → List Val × Bool
  | .ret e => match eval ρ e with
      | .ok v => ([v], false)
      | .err => ([], true)
  | .letAct x e a => match eval ρ e with
      | .ok v => evA (ρ.extend x v) a
      | .err => ([], true)
  | .req cond a => match eval ρ cond with
      | .ok (.bool true) => evA ρ a
      | .ok (.bool false) => ([], false)
      | _ => ([], true)
  | .any bs => evAs ρ bs
  | .oneOf x dom a => match eval ρ dom with
      | .ok (.set xs) => evalAction.evalOneOfList (fun v => evA (ρ.extend x v) a) (sortVals xs)
      | _ => ([], true)
def evAs (ρ : ValEnv) : List Action → List Val × Bool
  | [] => ([], false)
  | a :: rest => let r₁ := evA ρ a; let r₂ := evAs ρ rest; (r₁.1 ++ r₂.1, r₁.2 || r₂.2)
end

mutual
theorem evA_eq : ∀ (a : Action) (ρ : ValEnv), evA ρ a = evalAction ρ a
  | .ret e, ρ => by simp only [evA, evalAction]; cases eval ρ e <;> rfl
  | .letAct x e a, ρ => by
    simp only [evA, evalAction]; cases eval ρ e <;> simp [evA_eq a]
  | .req c a, ρ => by
    simp only [evA, evalAction, evA_eq a]
    cases eval ρ c with
    | err => rfl
    | ok v => cases v <;> first | rfl | (rename_i b; cases b <;> rfl)
  | .any bs, ρ => by simp only [evA]; exact evAs_eq bs ρ
  | .oneOf x d a, ρ => by
    simp only [evA, evalAction]
    have : (fun v => evA (ρ.extend x v) a) = (fun v => evalAction (ρ.extend x v) a) :=
      funext fun v => evA_eq a _
    rw [this]
    cases eval ρ d with
    | err => rfl
    | ok v => cases v <;> rfl
theorem evAs_eq : ∀ (bs : List Action) (ρ : ValEnv), evAs ρ bs = evalAction ρ (.any bs)
  | [], ρ => by simp [evAs, evalAction]
  | a :: rest, ρ => by simp only [evAs, evalAction, evA_eq a, evAs_eq rest]
end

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
