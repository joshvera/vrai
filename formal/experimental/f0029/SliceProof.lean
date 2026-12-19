import Slice

namespace F0029.Slice
open TypedTLA

-- The independent source language gains explicit Nat boundaries and the
-- two sequence forms used for contextual inference. No checker or core here.
deriving instance DecidableEq for Term

inductive Input : Shape → Type where
  | base (k : Kind) (e : Term) : Input (.scalar k)
  | asNat : Input (.scalar .int) → Input (.scalar .int)
  | bind (x : String) : Input (.scalar k) → Input t → Input t
  | branch : Input (.scalar .bool) → Input t → Input t → Input t
  | nil : Input .seqInt
  | one : Input (.scalar .int) → Input .seqInt
  deriving DecidableEq

def Meaning : Shape → Type
  | .scalar _ => Value
  | .seqInt => List Value

def Input.eval (ρ : Scope Value) : Input t → Option (Meaning t)
  | .base _ e => observe ρ e
  | .asNat a => Destination.nat.meet (a.eval ρ)
  | .bind x a b => do b.eval (put ρ x (← a.eval ρ))
  | .branch g a b => do
    let .bool yes ← g.eval ρ | none
    if yes then a.eval ρ else b.eval ρ
  | .nil => some []
  | .one v => do return [← v.eval ρ]

def Plan.source : Plan t → Input t
  | .num z => .base .int (.num z)
  | .flag b => .base .bool (.flag b)
  | .read x k => .base k (.name x)
  | .narrow v => .asNat v.source
  | .bind x a b => .bind x a.source b.source
  | .branch g a b => .branch g.source a.source b.source
  | .nil => .nil
  | .one a => .one a.source

def outcome : (t : Shape) → Option (Meaning t) → EvalRes
  | .scalar _, r => result r
  | .seqInt, none => .err
  | .seqInt, some xs => .ok (.seq (xs.map encode))

def coreType : Shape → Ty
  | .scalar k => layout k
  | .seqInt => .seq .int

def Plan.Scoped (Γ : Scope Kind) : Plan t → Prop
  | .read x k => Γ x = some k
  | @Plan.bind k _ x a b => a.Scoped Γ ∧ b.Scoped (put Γ x k)
  | .branch g a b => g.Scoped Γ ∧ a.Scoped Γ ∧ b.Scoped Γ
  | .narrow a | .one a => a.Scoped Γ
  | _ => True

theorem Plan.typed (p : Plan t) (ok : p.Scoped Γ) :
    HasType (liftScope layout Γ) p.emit (coreType t) := by
  induction p generalizing Γ with
  | num => exact .intLit
  | flag => exact .boolLit
  | read x k =>
    change Γ x = some k at ok
    exact .var (by simp [liftScope, ok, coreType])
  | nil => exact .seqEmpty
  | one _ ih => exact .seqSingle (ih ok)
  | bind x a b ha hb =>
    obtain ⟨left, right⟩ := ok
    have th := hb right
    rw [lift_put] at th
    exact .letIn (ha left) th
  | branch _ _ _ hg ha hb =>
    obtain ⟨g, a, b⟩ := ok
    exact .ite (hg g) (ha a) (hb b)
  | narrow _ ih =>
    have read : HasType (TyEnv.extend (liftScope layout Γ) "n" .int) (.var "n") .int :=
      .var (by simp [TyEnv.extend])
    exact .letIn (ih ok) (.ite (.le .intLit read) read (.choose .setEmpty .boolLit))

-- Instantiate the already proved conversion on a variable whose lookup
-- returns precisely the child's result, including failure.
theorem narrowResult (ρ : Scope Value) (e : Expr) (v : Option Value)
    (h : evalM cfg FnEnv.empty (liftScope encode ρ) e = result v) :
    evalM cfg FnEnv.empty (liftScope encode ρ) (Mark.narrow.emit e) =
      result (Destination.nat.meet v) := by
  let w : Evidence (fun _ => some .int) (.name "n") .int := .localVar rfl
  have prev := (Mark.narrow.correct w).2 (fun _ => v)
  change evalM cfg FnEnv.empty (liftScope encode (fun _ => v))
    (Mark.narrow.emit (.var "n")) = result (Destination.nat.meet v) at prev
  rw [Mark.emit, evalM, h]
  rw [Mark.emit, evalM, show evalM cfg FnEnv.empty (liftScope encode (fun _ => v))
      (.var "n") = result v from Evidence.preserves w (fun _ => v)] at prev
  cases v with
  | none => rfl
  | some val =>
    simpa [result, evalM, ValEnv.extend] using prev

theorem Plan.preserves (p : Plan t) (ρ : Scope Value) :
    evalM cfg FnEnv.empty (liftScope encode ρ) p.emit = outcome t (p.source.eval ρ) := by
  induction p generalizing ρ with
  | num z => exact (Evidence.num (Γ := empty) (z := z)).preserves ρ
  | flag b => exact (Evidence.flag (Γ := empty) (b := b)).preserves ρ
  | read x k =>
    let v : Evidence (fun _ => some k) (.name x) k := .localVar rfl
    exact v.preserves ρ
  | nil => rfl
  | one v ih =>
    rw [emit, evalM, ih, source, Input.eval]
    cases v.source.eval ρ <;> rfl
  | narrow v ih => exact narrowResult ρ v.emit (v.source.eval ρ) (ih ρ)
  | @bind k u x a b ha hb =>
    rw [emit, evalM, ha, source, Input.eval]
    cases a.source.eval ρ with
    | none => cases u <;> rfl
    | some v =>
      have eq := hb (put ρ x v)
      rw [lift_put encode ρ x v] at eq
      exact eq
  | @branch u g a b hg ha hb =>
    rw [emit, evalM, hg, source, Input.eval]
    cases g.source.eval ρ with
    | none => cases u <;> rfl
    | some v =>
      cases v with
      | bool yes => cases yes
                    · exact hb ρ
                    · exact ha ρ
      | _ => cases u <;> rfl

#print axioms Plan.typed
#print axioms Plan.preserves
end F0029.Slice
