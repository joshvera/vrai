import Pipeline.Surface.Tr.FragmentAnnCmpWitness

/-! # Experimental F0019 / #248, arithmetic over annotated blocks -/

namespace Pipeline.Surface.Tr.Fragment.Witness.AnnArith
open _root_.Surface LocalTail
open Compare (graphWith stepWith)
open NestedAnn (bind)

inductive Case where
  | neg | sum | diff | restore

/-- In neg the previous integer y supplies the annotated operand.
The flat chains hide y in the middle block and read it again on the
right. Addition starts at the literal, subtraction starts at the
block. In restore a grouped difference is the right side of equality. -/
def sequence (k : Case) (outer inner src sibling : String) : List SStmt :=
  let initial := [FlagGuard.literal.stmt,(BlendGuard.second "y").stmt]
  let (more,tail) := match k with
    | .neg =>
      let b := bind "t" inner 157 163 (ref src 162)
      let lhs := Expr.mk (.block (.mk [b] (ref "t" 163) ⟨157,165⟩)) ⟨157,165⟩
      let sum := Expr.mk (.binary .add lhs (.mk (.int 1) ⟨165,166⟩)) ⟨157,166⟩
      let cmp := Expr.mk (.binary .eq sum (.mk (.int 2) ⟨166,167⟩)) ⟨157,167⟩
      let y := bind "y" outer 151 167 (.mk (.unary .not cmp) ⟨156,167⟩)
      let x : Sequential.Binding := ⟨ident "x" 167,⟨167,168⟩,⟨167,168⟩,.mk (.int 1) ⟨168,169⟩,⟨167,169⟩⟩
      ([y,x.stmt],FinalGuard.tail .pair "y" sibling)
    | _ =>
      let shadow := bind "y" outer 153 160 (ref sibling 159)
      let mid := Expr.mk (.block (.mk [shadow] (.mk (.int 1) ⟨160,161⟩) ⟨153,162⟩)) ⟨153,162⟩
      let two := Expr.mk (.int 2) ⟨151,152⟩
      match k with
      | .restore =>
        let sub := Expr.mk (.binary .sub mid (ref src 163)) ⟨153,164⟩
        let group := Expr.mk (.block (.mk [] sub ⟨152,165⟩)) ⟨152,165⟩
        ([],Expr.mk (.binary .eq two group) ⟨151,165⟩)
      | _ =>
        let op := match k with | .sum => _root_.Surface.BinaryOp.add | _ => .sub
        let b := bind "t" inner 163 169 (ref src 168)
        let rhs := Expr.mk (.block (.mk [b] (ref "t" 169) ⟨163,171⟩)) ⟨163,171⟩
        let lhs := Expr.mk (.binary op two mid) ⟨151,162⟩
        let chain := Expr.mk (.binary op lhs rhs) ⟨151,171⟩
        ([],Expr.mk (.binary .lt chain (.mk (.int 2) ⟨172,173⟩)) ⟨151,173⟩)
  [.require (.mk (.block (.mk (initial ++ more) tail ⟨125,178⟩)) ⟨125,178⟩) ⟨116,179⟩]

def guards (k : Case) := sequence k "Bool" "Int" "y" "x"

def graph (k : Case) := graphWith (guards k)

theorem valid (k : Case) : ∃ src, Valid (graph k) "demo" src := by
  simp only [← bounded_iff,← Option.isSome_iff_exists]
  cases k <;> decide +kernel

theorem missed (k : Case) : Annotated.Comparisons.analyze ⟨180,184⟩ (guards k) = none := by
  cases k <;> rfl

theorem outside (k : Case) : ¬ Annotated.Comparisons.Coverage (graph k) := by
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
  let mid : Writes := ⟨[(⟨153,162⟩,.number),(⟨160,161⟩,.number),(⟨159,160⟩,.flag)],[(⟨159,160⟩,"x")]⟩
  let part : Writes := match k with
    | .neg => ⟨[(⟨170,175⟩,.flag),(⟨172,175⟩,.flag),(⟨174,175⟩,.number),(⟨172,173⟩,.number),
        (⟨170,171⟩,.flag),(⟨168,169⟩,.number),(⟨156,167⟩,.flag),(⟨157,167⟩,.flag),
        (⟨166,167⟩,.number),(⟨157,166⟩,.number),(⟨165,166⟩,.number),(⟨157,165⟩,.number),
        (⟨163,164⟩,.number),(⟨162,163⟩,.number)],
        [(⟨172,173⟩,"x"),(⟨170,171⟩,"y"),(⟨163,164⟩,"t"),(⟨162,163⟩,"y")]⟩
    | .restore => ⟨[(⟨151,165⟩,.flag),(⟨151,152⟩,.number),(⟨152,165⟩,.number),
        (⟨153,164⟩,.number),(⟨163,164⟩,.number)] ++ mid.types,(⟨163,164⟩,"y") :: mid.names⟩
    | _ =>
      let first := match k with
        | .sum => mid.types ++ [(⟨151,152⟩,.number)]
        | _ => (⟨151,152⟩,.number) :: mid.types
      ⟨[(⟨151,173⟩,.flag),(⟨172,173⟩,.number),(⟨151,171⟩,.number),
        (⟨163,171⟩,.number),(⟨169,170⟩,.number),(⟨168,169⟩,.number)] ++ first,
        [(⟨169,170⟩,"t"),(⟨168,169⟩,"y")] ++ mid.names⟩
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
  | .wrong => sequence .diff "Bool" "Int" "x" "x"
  | .escape => sequence .sum "Bool" "Int" "y" "t"

theorem rejected (k : Bad) :
    wellFormed (graphWith (invalid k)) ∧ (read (graphWith (invalid k)) "demo").isNone ∧
    Annotated.analyze ⟨180,184⟩ (invalid k) = none := by
  cases k <;> exact ⟨by decide +kernel,by decide +kernel,rfl⟩

end Pipeline.Surface.Tr.Fragment.Witness.AnnArith
