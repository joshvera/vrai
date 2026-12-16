import Pipeline.Surface.Tr.FragmentFormulaExtension
import Pipeline.Surface.Tr.FragmentSortedWitness

/-! # Experimental F0019 / #248, incoming Boolean scope and exact initializer reads -/

namespace Pipeline.Surface.Tr.Fragment.Witness.FormulaGuard
open _root_.Surface LocalTail
open Compare (graphWith fileWith stepWith)
open Sorted (formulas)

def inner (name next tail : String) :=
  let t := {InnerGuard.binding false "y" with value := .mk (.unary .not (ref name 161)) ⟨160,162⟩}
  let v := Expr.mk (.block (.mk [t.stmt,(SeriesGuard.next next).stmt]
    (ref "u" 165) ⟨157,167⟩)) ⟨157,167⟩
  InnerGuard.initGuard (.mk (.binary .add v (.mk (.int 1) ⟨167,168⟩)) ⟨157,168⟩) tail

def chain (name : String) : SExpr :=
  .mk (.binary .and (LinkGuard.both 155)
    (.mk (.unary .not (ref name 161)) ⟨160,162⟩)) ⟨155,162⟩

/-- The RHS reads the old y. A grouped local named None on the left
makes the checker visit y first, even though both names are lexical. -/
def equality (rev : Bool) (name : String) : SExpr :=
  let group := fun p => Expr.mk (.block (.mk [] (ref "None" (p+1)) ⟨p,p+6⟩)) ⟨p,p+6⟩
  let l := if rev then group 155 else ref name 155
  let r := if rev then ref name 162 else group 157
  .mk (.unary .not (.mk (.binary .eq l r) ⟨155,163⟩)) ⟨154,163⟩

def outer (eqCase : Bool) (rhs : SExpr) (flag num : String) : List SStmt :=
  let first : Sequential.Binding := if eqCase then
    ⟨ident "None" 130,⟨130,134⟩,⟨130,134⟩,FlagGuard.literal.value,⟨127,140⟩⟩
    else FlagGuard.literal
  let second := if eqCase then {BlendGuard.second "y" with value := .mk (.bool true) ⟨149,150⟩}
    else BlendGuard.second "y"
  let y : Sequential.Binding := ⟨ident "y" 152,⟨152,153⟩,⟨152,153⟩,rhs,⟨151,164⟩⟩
  let x : Sequential.Binding := ⟨ident "x" 165,⟨165,166⟩,⟨165,166⟩,.mk (.int 1) ⟨167,168⟩,⟨164,169⟩⟩
  [.require (.mk (.block (.mk [first.stmt,second.stmt,y.stmt,x.stmt]
    (LeafGuard.pair 170 flag num) ⟨125,178⟩)) ⟨125,178⟩) ⟨116,179⟩]

inductive Case where
  | nested | shadow | equal (rev : Bool)

def guards : Case → List SStmt
  | .nested => inner "x" "y" "z"
  | .shadow => outer false (chain "x") "y" "x"
  | .equal rev => outer true (equality rev "y") "y" "x"

def graph (k : Case) := graphWith (guards k)

theorem valid (k : Case) : ∃ src, Valid (graph k) "demo" src := by
  simp only [← bounded_iff,← Option.isSome_iff_exists]
  cases k with
  | equal rev => cases rev <;> decide +kernel
  | _ => decide +kernel

theorem missed (k : Case) : Sorted.scanner.analyze ⟨180,184⟩ (guards k) = none := by
  cases k with
  | equal rev => cases rev <;> rfl
  | _ => rfl

theorem outside (k : Case) : ¬ Sorted.scanner.family.Coverage (graph k) := by
  intro cov
  have shape : (stepWith (guards k)).2.body =
      .mk (guards k) (.mk .selfValue ⟨180,184⟩) ⟨112,233⟩ := rfl
  have active : ¬ Guarded.Prior (stepWith (guards k)) := by
    cases k <;> exact Guarded.outside rfl shape
  obtain ⟨_,_,_,_,body,forms⟩ :=
    (cov _ (.head _) (stepWith (guards k)) (.tail _ (.head _))).resolve_left active
  cases shape.symm.trans body
  cases k with
  | equal rev =>
    cases rev <;> obtain ⟨_,_,_,eq,run⟩ := forms _ (.head _) <;> cases eq <;> contradiction
  | _ => obtain ⟨_,_,_,eq,run⟩ := forms _ (.head _); cases eq; contradiction

def outerMarks (u : Writes) : Writes :=
  ⟨[(⟨180,184⟩,.state),(⟨125,178⟩,.flag),(⟨170,175⟩,.flag),(⟨172,175⟩,.flag),
    (⟨174,175⟩,.number),(⟨172,173⟩,.number),(⟨170,171⟩,.flag),(⟨167,168⟩,.number)] ++
    u.types ++ [(⟨135,139⟩,.flag)],[(⟨172,173⟩,"x"),(⟨170,171⟩,"y")] ++ u.names⟩

def marks : Case → Writes
  | .nested => RhsGuard.marksAt 170 "z"
    ⟨[(⟨157,168⟩,.number),(⟨167,168⟩,.number),(⟨157,167⟩,.number),(⟨165,166⟩,.number),
      (⟨164,165⟩,.number),(⟨160,162⟩,.flag),(⟨161,162⟩,.flag)],
      [(⟨165,166⟩,"u"),(⟨164,165⟩,"y"),(⟨161,162⟩,"x")]⟩
  | .shadow => outerMarks
    ⟨[(⟨155,162⟩,.flag),(⟨160,162⟩,.flag),(⟨161,162⟩,.flag),(⟨157,158⟩,.flag),
      (⟨155,156⟩,.flag),(⟨149,150⟩,.number)],
      [(⟨161,162⟩,"x"),(⟨157,158⟩,"x"),(⟨155,156⟩,"x")]⟩
  | .equal rev =>
    let p := if rev then 155 else 157
    let y := if rev then 162 else 155
    outerMarks ⟨[(⟨154,163⟩,.flag),(⟨155,163⟩,.flag),(⟨p,p+6⟩,.flag),
      (⟨p+1,p+5⟩,.flag),(⟨y,y+1⟩,.flag),(⟨149,150⟩,.flag)],
      [(⟨p+1,p+5⟩,"None"),(⟨y,y+1⟩,"y")]⟩

theorem order (k : Case) : formulas.scanner.analyze ⟨180,184⟩ (guards k) = some (marks k) := by
  cases k with
  | equal rev => cases rev <;> rfl
  | _ => rfl

inductive Bad where
  | self | future | integer | boolTail | leak | oldSort | stale | wrong | absent

def invalid : Bad → List SStmt
  | .self => inner "t" "y" "z"
  | .future => inner "z" "y" "z"
  | .integer => inner "y" "y" "z"
  | .boolTail => inner "x" "t" "z"
  | .leak => inner "x" "y" "u"
  | .oldSort => outer false (chain "y") "y" "x"
  | .stale => outer false (chain "x") "x" "x"
  | .wrong => outer false (chain "x") "y" "y"
  | .absent => outer true (equality true "x") "y" "x"

theorem rejected (k : Bad) :
    wellFormed (graphWith (invalid k)) ∧ (read (graphWith (invalid k)) "demo").isNone ∧
    formulas.scanner.analyze ⟨180,184⟩ (invalid k) = none := by
  cases k <;> exact ⟨by decide +kernel,by decide +kernel,rfl⟩

end Pipeline.Surface.Tr.Fragment.Witness.FormulaGuard
