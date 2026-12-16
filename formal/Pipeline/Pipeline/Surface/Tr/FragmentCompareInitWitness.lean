import Pipeline.Surface.Tr.FragmentCompareInit
import Pipeline.Surface.Tr.FragmentFormulaWitness

/-! # Experimental F0019 / #248, comparison bindings, visit order and scope restoration -/

namespace Pipeline.Surface.Tr.Fragment.Witness.CompareInit
open _root_.Surface LocalTail
open Compare (graphWith stepWith)
open FormulaGuard (outer outerMarks)
open Sorted (comparisons formulas)

def inner (name next tail : String) :=
  let value := Expr.mk (.binary .lt (ref name 160) (.mk (.int 2) ⟨161,162⟩)) ⟨160,162⟩
  let t := {InnerGuard.binding false "y" with value}
  let v := Expr.mk (.block (.mk [t.stmt,(SeriesGuard.next next).stmt]
    (ref "u" 165) ⟨157,167⟩)) ⟨157,167⟩
  InnerGuard.initGuard (.mk (.binary .add v (.mk (.int 1) ⟨167,168⟩)) ⟨157,168⟩) tail

/-- A literal on the left makes the checker visit the name first. -/
def test (rev : Bool) (name : String) : SExpr :=
  let l := if rev then Expr.mk (.int 2) ⟨156,157⟩ else ref name 156
  let r := if rev then ref name 158 else Expr.mk (.int 2) ⟨158,159⟩
  .mk (.binary .lt l r) ⟨156,159⟩

/-- Both comparisons see the original integer y. The inner Boolean y
expires before the sibling. The outer Boolean y survives into the guard. -/
def twice (tail : SExpr) (sibling : String) : SExpr :=
  let b : Sequential.Binding := ⟨ident "y" 155,⟨155,156⟩,⟨155,156⟩,test true "y",⟨155,160⟩⟩
  let l := Expr.mk (.block (.mk [b.stmt] tail ⟨154,162⟩)) ⟨154,162⟩
  .mk (.binary .lt l (ref sibling 162)) ⟨154,163⟩

def one : SExpr := .mk (.int 1) ⟨160,161⟩

inductive Case where
  | nested | left | right | double

def guards : Case → List SStmt
  | .nested => inner "y" "y" "z"
  | .left => outer false (test false "y") "y" "x"
  | .right => outer false (test true "y") "y" "x"
  | .double => outer false (twice one "y") "y" "x"

def graph (k : Case) := graphWith (guards k)

theorem valid (k : Case) : ∃ src, Valid (graph k) "demo" src := by
  simp only [← bounded_iff,← Option.isSome_iff_exists]
  cases k <;> decide +kernel

theorem missed (k : Case) : formulas.scanner.analyze ⟨180,184⟩ (guards k) = none := by
  cases k <;> rfl

theorem outside (k : Case) : ¬ formulas.scanner.family.Coverage (graph k) := by
  intro cov
  have shape : (stepWith (guards k)).2.body =
      .mk (guards k) (.mk .selfValue ⟨180,184⟩) ⟨112,233⟩ := rfl
  have active : ¬ Guarded.Prior (stepWith (guards k)) := by
    cases k <;> exact Guarded.outside rfl shape
  obtain ⟨_,_,_,_,body,forms⟩ :=
    (cov _ (.head _) (stepWith (guards k)) (.tail _ (.head _))).resolve_left active
  cases shape.symm.trans body
  cases k <;> obtain ⟨_,_,_,eq,run⟩ := forms _ (.head _) <;> cases eq <;> contradiction

def marks : Case → Writes
  | .nested => RhsGuard.marksAt 170 "z"
    ⟨[(⟨157,168⟩,.number),(⟨167,168⟩,.number),(⟨157,167⟩,.number),(⟨165,166⟩,.number),
      (⟨164,165⟩,.number),(⟨160,162⟩,.flag),(⟨161,162⟩,.number),(⟨160,161⟩,.number)],
      [(⟨165,166⟩,"u"),(⟨164,165⟩,"y"),(⟨160,161⟩,"y")]⟩
  | .left => outerMarks
    ⟨[(⟨156,159⟩,.flag),(⟨158,159⟩,.number),(⟨156,157⟩,.number),(⟨149,150⟩,.number)],
      [(⟨156,157⟩,"y")]⟩
  | .right => outerMarks
    ⟨[(⟨156,159⟩,.flag),(⟨156,157⟩,.number),(⟨158,159⟩,.number),(⟨149,150⟩,.number)],
      [(⟨158,159⟩,"y")]⟩
  | .double => outerMarks
    ⟨[(⟨154,163⟩,.flag),(⟨162,163⟩,.number),(⟨154,162⟩,.number),(⟨160,161⟩,.number),
      (⟨156,159⟩,.flag),(⟨156,157⟩,.number),(⟨158,159⟩,.number),(⟨149,150⟩,.number)],
      [(⟨162,163⟩,"y"),(⟨158,159⟩,"y")]⟩

theorem order (k : Case) : comparisons.scanner.analyze ⟨180,184⟩ (guards k) = some (marks k) := by
  cases k <;> rfl

theorem second_layer :
    (Sorted.layers 1).scanner.analyze ⟨180,184⟩ (guards .double) = none ∧
    (Sorted.layers 2).scanner.analyze ⟨180,184⟩ (guards .double) = some (marks .double) :=
  ⟨rfl,rfl⟩

inductive Bad where
  | self | future | wrong | copy | leak | right | oldSort | shadow | sibling

def invalid : Bad → List SStmt
  | .self => inner "t" "y" "z"
  | .future => inner "z" "y" "z"
  | .wrong => inner "x" "y" "z"
  | .copy => inner "y" "t" "z"
  | .leak => inner "y" "y" "u"
  | .right => outer false (test true "x") "y" "x"
  | .oldSort => outer false (test false "y") "y" "y"
  | .shadow => outer false (twice (ref "y" 160) "y") "y" "x"
  | .sibling => outer false (twice one "x") "y" "x"

theorem rejected (k : Bad) :
    wellFormed (graphWith (invalid k)) ∧ (read (graphWith (invalid k)) "demo").isNone ∧
    comparisons.scanner.analyze ⟨180,184⟩ (invalid k) = none := by
  cases k <;> exact ⟨by decide +kernel,by decide +kernel,rfl⟩

end Pipeline.Surface.Tr.Fragment.Witness.CompareInit
