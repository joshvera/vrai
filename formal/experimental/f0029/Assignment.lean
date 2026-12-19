import Source

/-! A declaration with an Int-valued initializer, an explicit destination
and a body. Nat constrains assignment. Reads have the widened Int type. -/
namespace F0029

inductive Destination where
  | int | nat

structure Assignment where
  name : String
  dst : Destination
  rhs : Term
  body : Term

def Assignment.Valid (Γ : Scope Kind) (s : Assignment) (t : Kind) : Prop :=
  F0029.Valid Γ s.rhs .int ∧ F0029.Valid (put Γ s.name .int) s.body t

/-- Convert once, after evaluating the entire RHS in the old scope. -/
def Destination.meet : Destination → Option Value → Option Value
  | .int, v => v
  | .nat, some (.int z) => if z < 0 then none else some (.int z)
  | .nat, _ => none

def Assignment.observe (s : Assignment) (ρ : Scope Value) : Option Value := do
  let v ← s.dst.meet (F0029.observe ρ s.rhs)
  F0029.observe (put ρ s.name v) s.body

end F0029
