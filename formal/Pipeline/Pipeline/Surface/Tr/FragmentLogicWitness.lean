import Pipeline.Surface.Tr.FragmentLogicInit
import Pipeline.Surface.Tr.FragmentCompareInitWitness

/-! # Experimental F0019 / #248, lexical comparisons inside Boolean formulas -/

namespace Pipeline.Surface.Tr.Fragment.Witness.LogicInit
open _root_.Surface LocalTail
open Compare (graphWith stepWith)
open FormulaGuard (outer outerMarks)
open Sorted (logical comparisons)

def innerWith (op : _root_.Surface.BinaryOp) (name next tail : String) :=
  let cmp := Expr.mk (.binary op (ref name 161) (.mk (.int 2) ⟨162,163⟩)) ⟨161,163⟩
  let t := {InnerGuard.binding false "y" with value := .mk (.unary .not cmp) ⟨160,163⟩}
  let v := Expr.mk (.block (.mk [t.stmt,(SeriesGuard.next next).stmt]
    (ref "u" 165) ⟨157,167⟩)) ⟨157,167⟩
  InnerGuard.initGuard (.mk (.binary .add v (.mk (.int 1) ⟨167,168⟩)) ⟨157,168⟩) tail

def inner (name next tail : String) := innerWith .lt name next tail

/-- The left conjunction has no root write. Its left comparison still
writes its own root, after visiting the right operand first. -/
def chainWith (op : _root_.Surface.BinaryOp) (localFlag : String) : SExpr :=
  let l := Expr.mk (.binary op (.mk (.int 2) ⟨154,155⟩) (ref "y" 155)) ⟨154,156⟩
  let r := Expr.mk (.binary .lt (ref "y" 161) (.mk (.int 2) ⟨162,163⟩)) ⟨161,163⟩
  .mk (.binary .and (.mk (.binary .and l (ref localFlag 157)) ⟨154,158⟩)
    (.mk (.unary .not r) ⟨160,163⟩)) ⟨154,163⟩

def chain (localFlag : String) : SExpr := chainWith .lt localFlag

/-- The grouped Boolean name None asks for context even as a lexical
hit. Both orders check the comparison before the group. -/
def equalityWith (op : _root_.Surface.BinaryOp) (rev : Bool) (name : String) : List SStmt :=
  let first : Sequential.Binding :=
    ⟨ident "None" 130,⟨130,134⟩,⟨130,134⟩,FlagGuard.literal.value,⟨127,140⟩⟩
  let p := if rev then 154 else 157
  let q := if rev then 161 else 154
  let g := Expr.mk (.block (.mk [] (ref name (p+1)) ⟨p,p+6⟩)) ⟨p,p+6⟩
  let c := Expr.mk (.binary op (ref "y" q) (.mk (.int 2) ⟨q+1,q+2⟩)) ⟨q,q+2⟩
  let rhs := Expr.mk (.binary .eq (if rev then g else c) (if rev then c else g)) ⟨154,163⟩
  let y : Sequential.Binding := ⟨ident "y" 152,⟨152,153⟩,⟨152,153⟩,rhs,⟨151,164⟩⟩
  let x : Sequential.Binding := ⟨ident "x" 165,⟨165,166⟩,⟨165,166⟩,.mk (.int 1) ⟨167,168⟩,⟨164,169⟩⟩
  [.require (.mk (.block (.mk [first.stmt,(BlendGuard.second "y").stmt,y.stmt,x.stmt]
    (LeafGuard.pair 170 "y" "x") ⟨125,178⟩)) ⟨125,178⟩) ⟨116,179⟩]

def equality (rev : Bool) (name : String) : List SStmt := equalityWith .lt rev name

inductive Case where
  | nested | flat | left | right

def guards : Case → List SStmt
  | .nested => inner "y" "y" "z"
  | .flat => outer false (chain "x") "y" "x"
  | .left => equality false "None"
  | .right => equality true "None"

def graph (k : Case) := graphWith (guards k)

theorem valid (k : Case) : ∃ src, Valid (graph k) "demo" src := by
  simp only [← bounded_iff,← Option.isSome_iff_exists]
  cases k <;> decide +kernel

theorem missed (k : Case) : comparisons.scanner.analyze ⟨180,184⟩ (guards k) = none := by
  cases k <;> rfl

theorem outside (k : Case) : ¬ comparisons.scanner.family.Coverage (graph k) := by
  intro cov
  have shape : (stepWith (guards k)).2.body =
      .mk (guards k) (.mk .selfValue ⟨180,184⟩) ⟨112,233⟩ := rfl
  have active : ¬ Guarded.Prior (stepWith (guards k)) := by
    cases k <;> exact Guarded.outside rfl shape
  obtain ⟨_,_,_,_,body,forms⟩ :=
    (cov _ (.head _) (stepWith (guards k)) (.tail _ (.head _))).resolve_left active
  cases shape.symm.trans body
  cases k <;> obtain ⟨_,_,_,eq,run⟩ := forms _ (.head _) <;> cases eq <;> contradiction

def equalMarks (p q : Nat) : Writes :=
  outerMarks ⟨[(⟨154,163⟩,.flag),(⟨p,p+6⟩,.flag),(⟨p+1,p+5⟩,.flag),
    (⟨q,q+2⟩,.flag),(⟨q+1,q+2⟩,.number),(⟨q,q+1⟩,.number),(⟨149,150⟩,.number)],
    [(⟨p+1,p+5⟩,"None"),(⟨q,q+1⟩,"y")]⟩

def marks : Case → Writes
  | .nested => RhsGuard.marksAt 170 "z"
    ⟨[(⟨157,168⟩,.number),(⟨167,168⟩,.number),(⟨157,167⟩,.number),(⟨165,166⟩,.number),
      (⟨164,165⟩,.number),(⟨160,163⟩,.flag),(⟨161,163⟩,.flag),(⟨162,163⟩,.number),(⟨161,162⟩,.number)],
      [(⟨165,166⟩,"u"),(⟨164,165⟩,"y"),(⟨161,162⟩,"y")]⟩
  | .flat => outerMarks
    ⟨[(⟨154,163⟩,.flag),(⟨160,163⟩,.flag),(⟨161,163⟩,.flag),(⟨162,163⟩,.number),(⟨161,162⟩,.number),
      (⟨157,158⟩,.flag),(⟨154,156⟩,.flag),(⟨154,155⟩,.number),(⟨155,156⟩,.number),(⟨149,150⟩,.number)],
      [(⟨161,162⟩,"y"),(⟨157,158⟩,"x"),(⟨155,156⟩,"y")]⟩
  | .left => equalMarks 157 154
  | .right => equalMarks 154 161

theorem order (k : Case) : logical.scanner.analyze ⟨180,184⟩ (guards k) = some (marks k) := by
  cases k <;> rfl

inductive Bad where
  | self | future | wrong | copy | leak | flat | oldSort | left | right

def invalid : Bad → List SStmt
  | .self => inner "t" "y" "z"
  | .future => inner "z" "y" "z"
  | .wrong => inner "x" "y" "z"
  | .copy => inner "y" "t" "z"
  | .leak => inner "y" "y" "u"
  | .flat => outer false (chain "y") "y" "x"
  | .oldSort => outer false (chain "x") "y" "y"
  | .left => equality false "y"
  | .right => equality true "x"

theorem rejected (k : Bad) :
    wellFormed (graphWith (invalid k)) ∧ (read (graphWith (invalid k)) "demo").isNone ∧
    logical.scanner.analyze ⟨180,184⟩ (invalid k) = none := by
  cases k <;> exact ⟨by decide +kernel,by decide +kernel,rfl⟩

end Pipeline.Surface.Tr.Fragment.Witness.LogicInit
