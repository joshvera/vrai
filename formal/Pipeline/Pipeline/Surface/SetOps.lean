import Pipeline.Layout

/-!
# Set operations Typed TLA does not have, by recursion

Typed TLA has no cardinality, no union of a set of sets, no powerset and no set of maps.
Each is a `letRec` here (M9) that takes one element out of its argument with `choose` (the
least, in Typed TLA's order of values) and recurses on the rest, so it is defined for a set of
any element type, of any size up to the model's recursion depth. The result does not depend on
the order: each is a function of the set.

`elab` uses these where it cannot write the operation out over the values of the element type
(`Elab.lean`, `tyDom`): the element type is not enumerable (`Int`, a sequence, a struct), or
has too many subsets.

The names are not identifiers of a `.spock` file, so no local has them.
-/

namespace Pipeline.Surface.Sets

open TypedTLA

private def one (x : Var) : Expr := .setInsert (.var x) .setEmpty

/-- `letRec f a (if a = {} then base else let x = choose a; step x (a \ {x})) (f s)`. -/
private def fold (f : Var) (base : Expr) (step : Var → Expr → Expr) (s : Expr) : Expr :=
  let (a, x) := (f ++ ".s", f ++ ".x")
  .letRec f a
    (.ite (.eq (.var a) .setEmpty) base
      (.letIn x (.choose x (.var a) (.boolLit true)) (step x (.setDiff (.var a) (one x)))))
    (.call f s)

/-- The number of elements of the set `s`. -/
def card (s : Expr) : Expr :=
  fold "set.len" (.intLit 0) (fun _ rest => .add (.intLit 1) (.call "set.len" rest)) s

/-- The union of the sets in the set `ss`. -/
def bigUnion (ss : Expr) : Expr :=
  fold "set.flatten" .setEmpty (fun x rest => .setUnion (.var x) (.call "set.flatten" rest)) ss

/-- The set of the subsets of the set `s`. -/
def powerset (s : Expr) : Expr :=
  let (r, y) := ("set.subsets.r", "set.subsets.y")
  fold "set.subsets" (.setInsert .setEmpty .setEmpty)
    (fun x rest => .letIn r (.call "set.subsets" rest)
      (.setUnion (.var r) (.comp y (.var r) (.boolLit true) (.setInsert (.var x) (.var y))))) s

/-- The set of the maps from the set `d` to the set `r`: every map whose keys are exactly `d`
and whose values are in `r`. One key at a time: the maps of the other keys, each extended
with each value of `r`. -/
def maps (d r : Expr) : Expr :=
  let (rng, rest, m, k) := ("maps.r", "maps.rest", "maps.m", "maps.k")
  .letIn rng r
    (fold "maps" (.setInsert .mapEmpty .setEmpty)
      (fun x others => .letIn k (.var x) (.letIn rest (.call "maps" others)
        (fold "maps.each" .setEmpty
          (fun v vs => .setUnion
            (.comp m (.var rest) (.boolLit true) (.mapUpdate (.var m) (.var k) (.var v)))
            (.call "maps.each" vs))
          (.var rng)))) d)

end Pipeline.Surface.Sets
