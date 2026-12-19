import Extension

namespace F0029.Slice

inductive Shape where
  | scalar (k : Kind)
  | seqInt
  deriving DecidableEq, Repr

-- Int and Nat have the same core representation. The checker keeps the
-- exact Surface types and the conversion decision at each visit.
inductive Plan : Shape → Type where
  | num (z : Int) : Plan (.scalar .int)
  | flag (b : Bool) : Plan (.scalar .bool)
  | read (x : String) (k : Kind) : Plan (.scalar k)
  | narrow : Plan (.scalar .int) → Plan (.scalar .int)
  | bind (x : String) : Plan (.scalar k) → Plan t → Plan t
  | branch : Plan (.scalar .bool) → Plan t → Plan t → Plan t
  | nil : Plan .seqInt
  | one : Plan (.scalar .int) → Plan .seqInt

abbrev Packed := Σ t, Plan t

def getPlan (t : Shape) (r : Option Packed) : Option (Plan t) := do
  let ⟨u, p⟩ ← r
  if h : u = t then some (h ▸ p) else none

def bindPlan (x : String) (a b : Option Packed) : Option Packed := do
  let ⟨.scalar _, v⟩ ← a | none
  let ⟨_, body⟩ ← b
  return ⟨_, .bind x v body⟩

def joinPlan (g a b : Option Packed) : Option Packed := do
  let guard ← getPlan (.scalar .bool) g
  let ⟨t, yes⟩ ← a
  let no ← getPlan t b
  return ⟨_, .branch guard yes no⟩

def Plan.emit : Plan t → TypedTLA.Expr
  | .num z => .intLit z
  | .flag b => .boolLit b
  | .read x _ => .var x
  | .narrow a => Mark.narrow.emit a.emit
  | .bind x a b => .letIn x a.emit b.emit
  | .branch g a b => .ite g.emit a.emit b.emit
  | .nil => .seqEmpty
  | .one v => .seqSingle v.emit

end F0029.Slice
