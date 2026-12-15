import Pipeline.Surface.Tr.FragmentBoolFormula

/-! # Experimental F0019 / #248, branching Boolean expressions

The index bounds recursion by height. The recording list is in reverse
execution order because saveBools folds from the right.
-/

namespace Pipeline.Surface.Tr.Fragment
open _root_.Surface _root_.Surface.Check

inductive BoolTree : _root_.Surface.Expr → List Span → Nat → Prop where
  | lit (b : Bool) (sp : Span) : BoolTree (.mk (.bool b) sp) [sp] 1
  | neg {e ps n} (sp : Span) (child : BoolTree e ps n) :
      BoolTree (.mk (.unary .not e) sp) (sp :: ps) (n+1)
  | group {e ps n} (sp outer : Span) (child : BoolTree e ps n) :
      BoolTree (.mk (.block (.mk [] e outer)) sp) (sp :: ps) (n+1)
  | equal {l r ls rs a b} (sp : Span) (left : BoolTree l ls a) (right : BoolTree r rs b) :
      BoolTree (.mk (.binary .eq l r) sp) (sp :: (rs ++ ls)) (max a b + 1)

theorem BoolTree.formula {e ps n} (tree : BoolTree e ps n) : BoolFormula e ps ps n := by
  induction tree with
  | lit => exact .lit _ _
  | neg _ _ ih => exact .neg _ ih
  | group _ _ _ ih => exact .group _ _ ih
  | equal _ _ _ il ir => exact .equal _ il ir

namespace BoolTree
variable {e : _root_.Surface.Expr} {ps : List Span} {n : Nat}

theorem inside (tree : BoolTree e ps n) {outer} (ok : Syntax.Located outer e) :
    ∀ p ∈ ps, Syntax.Inside outer p := by
  exact (tree.formula.inside ok).1

theorem closed (tree : BoolTree e ps n) (d : Nat) : needsContext d e = false := by
  exact tree.formula.closed d

theorem bound (tree : BoolTree e ps n) {s method d env action want t}
    (typed : expr s method d env action want e = some t) : n ≤ d ∧ t.ty = .bool := by
  exact tree.formula.bound typed

end BoolTree
end Pipeline.Surface.Tr.Fragment
