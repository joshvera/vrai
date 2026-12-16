import Pipeline.Surface.Tr.FragmentAnnOpsWitness

/-! # Experimental F0019 / #248, annotated operands and sibling restoration -/

namespace Pipeline.Surface.Tr.Fragment.Witness.AnnCmp
open _root_.Surface LocalTail
open Compare (graphWith stepWith)
open NestedAnn (bind)

inductive Case where
  | neg | forward | reverse | restore

/-- In neg the outer y remains numeric until the initializer returns.
In forward the right operand gets the sibling type. A left literal
instead visits the block first. In restore the left block hides the
integer y behind a flag, then the right block reads the integer again. -/
def sequence (k : Case) (outer inner src sibling : String) : List SStmt :=
  let initial := [FlagGuard.literal.stmt,(BlendGuard.second "y").stmt]
  let (more,tail) := match k with
    | .neg =>
      let b := bind "t" inner 157 163 (ref src 162)
      let lhs := Expr.mk (.block (.mk [b] (ref "t" 163) ⟨157,165⟩)) ⟨157,165⟩
      let cmp := Expr.mk (.binary .eq lhs (.mk (.int 2) ⟨165,166⟩)) ⟨157,166⟩
      let y := bind "y" outer 151 166 (.mk (.unary .not cmp) ⟨156,166⟩)
      let x : Sequential.Binding := ⟨ident "x" 166,⟨166,167⟩,⟨166,167⟩,.mk (.int 1) ⟨167,168⟩,⟨166,169⟩⟩
      ([y,x.stmt],FinalGuard.tail .pair "y" sibling)
    | _ =>
      let b := bind "t" inner 161 167 (ref src 166)
      let rhs := Expr.mk (.block (.mk [b] (ref "t" 167) ⟨161,169⟩)) ⟨161,169⟩
      let lhs := match k with
        | .restore =>
          let shadow := bind "y" outer 151 158 (ref sibling 157)
          Expr.mk (.block (.mk [shadow] (.mk (.int 1) ⟨158,159⟩) ⟨151,160⟩)) ⟨151,160⟩
        | .reverse => Expr.mk (.int 2) ⟨151,152⟩
        | _ => ref sibling 151
      let op := match k with | .restore => _root_.Surface.BinaryOp.lt | _ => .eq
      ([],Expr.mk (.binary op lhs rhs) ⟨151,169⟩)
  [.require (.mk (.block (.mk (initial ++ more) tail ⟨125,178⟩)) ⟨125,178⟩) ⟨116,179⟩]

def guards (k : Case) := sequence k "Bool" "Int" "y" (match k with | .forward => "y" | _ => "x")

def graph (k : Case) := graphWith (guards k)

theorem valid (k : Case) : ∃ src, Valid (graph k) "demo" src := by
  simp only [← bounded_iff,← Option.isSome_iff_exists]
  cases k <;> decide +kernel

theorem missed (k : Case) : Annotated.Operators.analyze ⟨180,184⟩ (guards k) = none := by
  cases k <;> rfl

theorem outside (k : Case) : ¬ Annotated.Operators.Coverage (graph k) := by
  intro cov
  have shape : (stepWith (guards k)).2.body =
      .mk (guards k) (.mk .selfValue ⟨180,184⟩) ⟨112,233⟩ := rfl
  have active : ¬ Guarded.Prior (stepWith (guards k)) := by
    cases k <;> exact Guarded.outside rfl shape
  obtain ⟨_,_,_,_,body,forms⟩ :=
    (cov _ (.head _) (stepWith (guards k)) (.tail _ (.head _))).resolve_left active
  cases shape.symm.trans body
  cases k <;> obtain ⟨_,_,_,eq,run⟩ := forms _ (.head _) <;> cases eq <;> contradiction

def marks (k : Case) : Writes :=
  let rhs : Writes := ⟨[(⟨161,169⟩,.number),(⟨167,168⟩,.number),(⟨166,167⟩,.number)],
    [(⟨167,168⟩,"t"),(⟨166,167⟩,"y")]⟩
  let part : Writes := match k with
    | .neg => ⟨[(⟨170,175⟩,.flag),(⟨172,175⟩,.flag),(⟨174,175⟩,.number),(⟨172,173⟩,.number),
        (⟨170,171⟩,.flag),(⟨167,168⟩,.number),(⟨156,166⟩,.flag),(⟨157,166⟩,.flag),
        (⟨165,166⟩,.number),(⟨157,165⟩,.number),(⟨163,164⟩,.number),(⟨162,163⟩,.number)],
        [(⟨172,173⟩,"x"),(⟨170,171⟩,"y"),(⟨163,164⟩,"t"),(⟨162,163⟩,"y")]⟩
    | .forward => ⟨(⟨151,169⟩,.flag) :: rhs.types ++ [(⟨151,152⟩,.number)],
        rhs.names ++ [(⟨151,152⟩,"y")]⟩
    | .reverse => ⟨[(⟨151,169⟩,.flag),(⟨151,152⟩,.number)] ++ rhs.types,rhs.names⟩
    | .restore => ⟨(⟨151,169⟩,.flag) :: rhs.types ++
        [(⟨151,160⟩,.number),(⟨158,159⟩,.number),(⟨157,158⟩,.flag)],rhs.names ++ [(⟨157,158⟩,"x")]⟩
  ⟨[(⟨180,184⟩,.state),(⟨125,178⟩,.flag)] ++ part.types ++
    [(⟨149,150⟩,.number),(⟨135,139⟩,.flag)],part.names⟩

theorem order (k : Case) : Annotated.analyze ⟨180,184⟩ (guards k) = some (marks k) := by
  cases k <;> rfl

inductive Bad where
  | outer | inner | self | leak | stale | sibling | wrong | escape

def invalid : Bad → List SStmt
  | .outer => sequence .neg "Int" "Int" "y" "x"
  | .inner => sequence .neg "Bool" "Bool" "y" "x"
  | .self => sequence .neg "Bool" "Int" "t" "x"
  | .leak => sequence .neg "Bool" "Int" "y" "t"
  | .stale => sequence .neg "Bool" "Int" "y" "y"
  | .sibling => sequence .restore "Bool" "Int" "y" "y"
  | .wrong => sequence .forward "Bool" "Int" "y" "x"
  | .escape => sequence .forward "Bool" "Int" "y" "t"

theorem rejected (k : Bad) :
    wellFormed (graphWith (invalid k)) ∧ (read (graphWith (invalid k)) "demo").isNone ∧
    Annotated.analyze ⟨180,184⟩ (invalid k) = none := by
  cases k <;> exact ⟨by decide +kernel,by decide +kernel,rfl⟩

end Pipeline.Surface.Tr.Fragment.Witness.AnnCmp
