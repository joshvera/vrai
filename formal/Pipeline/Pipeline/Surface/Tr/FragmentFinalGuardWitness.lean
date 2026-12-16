import Pipeline.Surface.Tr.FragmentFinalGuard
import Pipeline.Surface.Tr.FragmentEqualityWitness

/-! # Experimental F0019 / #248, typed final guards after cross-sort shadowing -/

namespace Pipeline.Surface.Tr.Fragment.Witness.FinalGuard
open _root_.Surface LocalTail
open Compare (graphWith stepWith)
open Sorted (equalities)

/-- The initializer sees the original integer y. The final expression
sees Boolean y and integer x, each shadowing the opposite sort. -/
def block (name : String) (tail : SExpr) : List SStmt :=
  let rhs := Expr.mk (.binary .eq (ref name 156) (.mk (.int 2) ⟨158,159⟩)) ⟨156,159⟩
  let y : Sequential.Binding := ⟨ident "y" 152,⟨152,153⟩,⟨152,153⟩,rhs,⟨151,164⟩⟩
  let x : Sequential.Binding := ⟨ident "x" 165,⟨165,166⟩,⟨165,166⟩,.mk (.int 1) ⟨167,168⟩,⟨164,169⟩⟩
  [.require (.mk (.block (.mk [FlagGuard.literal.stmt,(BlendGuard.second "y").stmt,
    y.stmt,x.stmt] tail ⟨125,178⟩)) ⟨125,178⟩) ⟨116,179⟩]

inductive Case where
  | pair | flip | flat | boolean

def tail (k : Case) (flag num : String) : SExpr :=
  let lhs := Expr.mk (.binary .eq (.mk (.int 2) ⟨170,171⟩) (ref num 171)) ⟨170,172⟩
  let link := Expr.mk (.binary .and lhs (ref flag 172)) ⟨170,173⟩
  let rhs := Expr.mk (.binary .eq (ref num 172) (.mk (.int 2) ⟨174,175⟩)) ⟨172,175⟩
  match k with
  | .pair => .mk (.binary .and (ref flag 170) rhs) ⟨170,175⟩
  | .flip => link
  | .flat =>
    let more := Expr.mk (.binary .lt (ref num 175) (.mk (.int 2) ⟨176,177⟩)) ⟨175,177⟩
    .mk (.binary .and link (.mk (.unary .not more) ⟨174,177⟩)) ⟨170,177⟩
  | .boolean => .mk (.binary .eq (ref flag 170) (.mk (.unary .not rhs) ⟨171,175⟩)) ⟨170,175⟩

def guards (k : Case) := block "y" (tail k "y" "x")

def graph (k : Case) := graphWith (guards k)

theorem valid (k : Case) : ∃ src, Valid (graph k) "demo" src := by
  simp only [← bounded_iff,← Option.isSome_iff_exists]
  cases k <;> decide +kernel

theorem missed (k : Case) : equalities.scanner.analyze ⟨180,184⟩ (guards k) = none := by
  cases k <;> rfl

theorem outside (k : Case) : ¬ equalities.scanner.family.Coverage (graph k) := by
  intro cov
  have shape : (stepWith (guards k)).2.body =
      .mk (guards k) (.mk .selfValue ⟨180,184⟩) ⟨112,233⟩ := rfl
  have active : ¬ Guarded.Prior (stepWith (guards k)) := by
    cases k <;> exact Guarded.outside rfl shape
  obtain ⟨_,_,_,_,body,forms⟩ :=
    (cov _ (.head _) (stepWith (guards k)) (.tail _ (.head _))).resolve_left active
  cases shape.symm.trans body
  cases k <;> obtain ⟨_,_,_,eq,run⟩ := forms _ (.head _) <;> cases eq <;> contradiction

/-- A direct guard records its root. The same conjunction under a
longer left chain omits that root but keeps its right-first comparison. -/
def marks (k : Case) : Writes :=
  let link : Writes := ⟨[(⟨172,173⟩,.flag),(⟨170,172⟩,.flag),(⟨170,171⟩,.number),
    (⟨171,172⟩,.number)],[(⟨172,173⟩,"y"),(⟨171,172⟩,"x")]⟩
  let result : Writes := match k with
    | .pair => ⟨[(⟨170,175⟩,.flag),(⟨172,175⟩,.flag),(⟨174,175⟩,.number),(⟨172,173⟩,.number),
        (⟨170,171⟩,.flag)],[(⟨172,173⟩,"x"),(⟨170,171⟩,"y")]⟩
    | .flip => link.mark ⟨170,173⟩ .flag
    | .flat => ⟨[(⟨170,177⟩,.flag),(⟨174,177⟩,.flag),(⟨175,177⟩,.flag),(⟨176,177⟩,.number),
        (⟨175,176⟩,.number)] ++ link.types,[(⟨175,176⟩,"x")] ++ link.names⟩
    | .boolean => ⟨[(⟨170,175⟩,.flag),(⟨171,175⟩,.flag),(⟨172,175⟩,.flag),(⟨174,175⟩,.number),
        (⟨172,173⟩,.number),(⟨170,171⟩,.flag)],[(⟨172,173⟩,"x"),(⟨170,171⟩,"y")]⟩
  ⟨[(⟨180,184⟩,.state),(⟨125,178⟩,.flag)] ++ result.types ++
    [(⟨167,168⟩,.number),(⟨156,159⟩,.flag),(⟨158,159⟩,.number),(⟨156,157⟩,.number),
      (⟨149,150⟩,.number),(⟨135,139⟩,.flag)],result.names ++ [(⟨156,157⟩,"y")]⟩

theorem order (k : Case) :
    equalities.finalScanner.analyze ⟨180,184⟩ (guards k) = some (marks k) := by
  cases k <;> rfl

inductive Bad where
  | early | missing | oldInt | oldFlag | flip | flat | boolean | integer

def invalid : Bad → List SStmt
  | .early => block "x" (tail .pair "y" "x")
  | .missing => block "y" (tail .pair "y" "z")
  | .oldInt => block "y" (tail .pair "y" "y")
  | .oldFlag => block "y" (tail .pair "x" "x")
  | .flip => block "y" (tail .flip "y" "y")
  | .flat => block "y" (tail .flat "x" "x")
  | .boolean => block "y" (tail .boolean "x" "x")
  | .integer => block "y" (ref "x" 170)

theorem rejected (k : Bad) :
    wellFormed (graphWith (invalid k)) ∧ (read (graphWith (invalid k)) "demo").isNone ∧
    equalities.finalScanner.analyze ⟨180,184⟩ (invalid k) = none := by
  cases k <;> exact ⟨by decide +kernel,by decide +kernel,rfl⟩

end Pipeline.Surface.Tr.Fragment.Witness.FinalGuard
