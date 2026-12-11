import TypedTLA

/-!
# The front end's limits

The mode a translated model runs in and the bounds on what a binder enumerates. They are shared
by the translator (`Surface/Tr`) and the checks that compare it with spock.
-/

namespace Pipeline.Surface

/-- The depth of recursive functions: spock's (`SpockIR.maxDepth`; `Surface/Diff.lean` checks
that the two are equal). A deeper call errs, so a verdict about the model excludes it. -/
def recDepth : Nat := 100000

/-- The mode of an elaborated model: checked 64-bit integers, as spock's engine, and spock's
recursion depth. -/
def elabCfg : TypedTLA.Cfg := { ints := .checked64, fuel := recDepth }

/-- The sublists of a list. -/
def subsets {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => let r := subsets xs; r ++ r.map (x :: ·)

/-- The most elements of a type whose subsets a binder may range over. -/
def maxPowerset : Nat := 8

/-- The most values of a tuple, struct or variant type a binder may range over. -/
def maxTyVals : Nat := 4096

end Pipeline.Surface
