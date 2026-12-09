import Pipeline.Search
import Pipeline.Tree

/-!
# Writing a state set out as Lean source

`emit name M` runs `search` and returns a Lean definition `name : List Val` of the states, for
a kernel-checked theorem file. The emitter is untrusted: the theorem checks whatever it wrote.
-/

namespace Pipeline

open TypedTLA

partial def toLean : Val → String
  | .bool b => s!".bool {b}"
  | .int n => if n < 0 then s!".int ({n})" else s!".int {n}"
  | .atom a => s!".atom {a}"
  | .pair a b => s!".pair ({toLean a}) ({toLean b})"
  | .inl v => s!".inl ({toLean v})"
  | .inr v => s!".inr ({toLean v})"
  | .set xs => ".set [" ++ ", ".intercalate (xs.map toLean) ++ "]"
  | .map es => ".map [" ++ ", ".intercalate (es.map fun (k, v) => s!"({toLean k}, {toLean v})") ++ "]"
  | .seq xs => ".seq [" ++ ", ".intercalate (xs.map toLean) ++ "]"
  | .bv .. => "sorry /- bitvectors are not emitted -/"

def emit (name : String) (M : Model) (limit : Nat := 1000000) : Except String String := do
  let S ← search M limit
  let body := ",\n  ".intercalate (S.map toLean)
  return s!"def {name} : List TypedTLA.Val := [\n  {body}]\n"

partial def treeToLean : VTree → String
  | .leaf => ".leaf"
  | .node l x r => s!"(.node {treeToLean l} ({toLean x}) {treeToLean r})"

/-- The reachable states as a search tree, ordered by `Val.cmp` and balanced. -/
def emitTree (name : String) (M : Model) (limit : Nat := 1000000) : Except String String := do
  let S ← searchSorted M limit
  return s!"def {name} : Pipeline.VTree :=\n  {treeToLean (VTree.ofList S)}\n"

end Pipeline
