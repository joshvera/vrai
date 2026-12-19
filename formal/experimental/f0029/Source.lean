/-!
F0029. An untyped expression fragment with a fixed declaration environment.
Window has two Int fields in order (lo, hi). The only free function is
positive(x : Int) : Bool = 0 < x. Paths in value position are lexical.
This specification is independent of both elaboration and TypedTLA.
-/
namespace F0029

inductive Term where
  | num (z : Int)
  | flag (b : Bool)
  | name (x : String)
  | bind (x : String) (rhs body : Term)
  | window (lo hi : Term)
  | field (base : Term) (key : String)
  | call (fn : String) (arg : Term)
  | branch (test yes no : Term)

inductive Kind where
  | int | bool | window
  deriving DecidableEq, Repr

abbrev Scope (α : Type) := String → Option α

def put (ρ : Scope α) (x : String) (a : α) : Scope α :=
  fun y => if y = x then some a else ρ y

def empty : Scope α := fun _ => none

/-- Declarative source typing. Both arms are required even for a literal guard. -/
inductive Valid : Scope Kind → Term → Kind → Prop where
  | num : Valid Γ (.num z) .int
  | flag : Valid Γ (.flag b) .bool
  | name : Γ x = some t → Valid Γ (.name x) t
  | bind : Valid Γ a u → Valid (put Γ x u) b t → Valid Γ (.bind x a b) t
  | window : Valid Γ a .int → Valid Γ b .int → Valid Γ (.window a b) .window
  | lo : Valid Γ e .window → Valid Γ (.field e "lo") .int
  | hi : Valid Γ e .window → Valid Γ (.field e "hi") .int
  | positive : Valid Γ e .int → Valid Γ (.call "positive" e) .bool
  | branch : Valid Γ c .bool → Valid Γ a t → Valid Γ b t → Valid Γ (.branch c a b) t

inductive Value where
  | int (z : Int)
  | bool (b : Bool)
  | window (lo hi : Value)
  deriving DecidableEq, Repr

/-- None is a runtime fault. Reading an unbound variable is also a fault.
The checker has no role in evaluating a program. -/
def observe (ρ : Scope Value) : Term → Option Value
  | .num z => if -2^63 ≤ z ∧ z < 2^63 then some (.int z) else none
  | .flag b => some (.bool b)
  | .name x => ρ x
  | .bind x a b => do
    let v ← observe ρ a
    observe (put ρ x v) b
  | .window a b => do return .window (← observe ρ a) (← observe ρ b)
  | .field e key => do
    let .window lo hi ← observe ρ e | none
    if key = "lo" then some lo else if key = "hi" then some hi else none
  | .call fn e => do
    let .int z ← observe ρ e | none
    if fn = "positive" then some (.bool (decide (z > 0))) else none
  | .branch c a b => do
    let .bool yes ← observe ρ c | none
    if yes then observe ρ a else observe ρ b

end F0029
