import Pipeline.Surface.Tr.FragmentNestedAnnWitness

/-! # Experimental F0019 / #248, operators across annotated lexical boundaries -/

namespace Pipeline.Surface.Tr.Fragment.Witness.AnnOps
open _root_.Surface LocalTail
open Compare (graphWith stepWith)
open NestedAnn (bind)

inductive Case where
  | neg | flat | forward | reverse

/-- In neg, y is still an integer throughout its Boolean initializer.
The flattened left chain must pop the integer x before either sibling.
In the last pair, a Boolean local spelled None reverses checker order
without reversing the operands of the translated equality. -/
def sequence (k : Case) (outer inner src sibling : String) : List SStmt :=
  let first := match k with
    | .reverse => {FlagGuard.literal with binder := ident "None" 130, lhs := ⟨130,134⟩, pat := ⟨130,134⟩}
    | _ => FlagGuard.literal
  let initial := [first.stmt,(BlendGuard.second "y").stmt]
  let (more,tail) := match k with
    | .neg =>
      let b := bind "t" inner 157 163 (ref src 162)
      let cmp := Expr.mk (.binary .eq (ref "t" 163) (.mk (.int 2) ⟨164,165⟩)) ⟨163,165⟩
      let rhs := Expr.mk (.block (.mk [b] cmp ⟨157,166⟩)) ⟨157,166⟩
      let y := bind "y" outer 151 166 (.mk (.unary .not rhs) ⟨156,166⟩)
      let x : Sequential.Binding := ⟨ident "x" 166,⟨166,167⟩,⟨166,167⟩,.mk (.int 1) ⟨167,168⟩,⟨166,169⟩⟩
      ([y,x.stmt],FinalGuard.tail .pair "y" sibling)
    | .flat =>
      let b := bind "x" inner 152 158 (ref src 157)
      let cmp := Expr.mk (.binary .eq (.mk (.int 2) ⟨158,159⟩) (ref "x" 159)) ⟨158,160⟩
      let lhs := Expr.mk (.block (.mk [b] cmp ⟨152,161⟩)) ⟨152,161⟩
      let chain := Expr.mk (.binary .and lhs (ref sibling 162)) ⟨152,163⟩
      ([],Expr.mk (.binary .and chain (ref sibling 164)) ⟨152,165⟩)
    | .forward | .reverse =>
      let b := bind "x" inner 157 163 (ref src 162)
      let cmp := Expr.mk (.binary .eq (.mk (.int 2) ⟨163,164⟩) (ref "x" 164)) ⟨163,165⟩
      let rhs := Expr.mk (.block (.mk [b] cmp ⟨157,166⟩)) ⟨157,166⟩
      let group := Expr.mk (.block (.mk [] rhs ⟨156,167⟩)) ⟨156,167⟩
      ([],Expr.mk (.binary .eq (ref sibling 151) group) ⟨151,167⟩)
  [.require (.mk (.block (.mk (initial ++ more) tail ⟨125,178⟩)) ⟨125,178⟩) ⟨116,179⟩]

def guards : Case → List SStmt
  | .reverse => sequence .reverse "Bool" "Int" "y" "None"
  | k => sequence k "Bool" "Int" "y" "x"

def graph (k : Case) := graphWith (guards k)

theorem valid (k : Case) : ∃ src, Valid (graph k) "demo" src := by
  simp only [← bounded_iff,← Option.isSome_iff_exists]
  cases k <;> decide +kernel

theorem missed (k : Case) : Annotated.Blocks.analyze ⟨180,184⟩ (guards k) = none := by
  cases k <;> rfl

theorem outside (k : Case) : ¬ Annotated.Blocks.Coverage (graph k) := by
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
  let inner : Writes := ⟨[(⟨156,167⟩,.flag),(⟨157,166⟩,.flag),(⟨163,165⟩,.flag),
    (⟨163,164⟩,.number),(⟨164,165⟩,.number),(⟨162,163⟩,.number)],
    [(⟨164,165⟩,"x"),(⟨162,163⟩,"y")]⟩
  let part : Writes := match k with
    | .neg => ⟨[(⟨170,175⟩,.flag),(⟨172,175⟩,.flag),(⟨174,175⟩,.number),(⟨172,173⟩,.number),
        (⟨170,171⟩,.flag),(⟨167,168⟩,.number),(⟨156,166⟩,.flag),(⟨157,166⟩,.flag),
        (⟨163,165⟩,.flag),(⟨164,165⟩,.number),(⟨163,164⟩,.number),(⟨162,163⟩,.number)],
        [(⟨172,173⟩,"x"),(⟨170,171⟩,"y"),(⟨163,164⟩,"t"),(⟨162,163⟩,"y")]⟩
    | .flat => ⟨[(⟨152,165⟩,.flag),(⟨164,165⟩,.flag),(⟨162,163⟩,.flag),(⟨152,161⟩,.flag),
        (⟨158,160⟩,.flag),(⟨158,159⟩,.number),(⟨159,160⟩,.number),(⟨157,158⟩,.number)],
        [(⟨164,165⟩,"x"),(⟨162,163⟩,"x"),(⟨159,160⟩,"x"),(⟨157,158⟩,"y")]⟩
    | .forward => ⟨(⟨151,167⟩,.flag) :: inner.types ++ [(⟨151,152⟩,.flag)],
        inner.names ++ [(⟨151,152⟩,"x")]⟩
    | .reverse => ⟨[(⟨151,167⟩,.flag),(⟨151,155⟩,.flag)] ++ inner.types,
        (⟨151,155⟩,"None") :: inner.names⟩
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
  | .sibling => sequence .flat "Bool" "Int" "y" "y"
  | .wrong => sequence .forward "Bool" "Int" "x" "x"
  | .escape => sequence .reverse "Bool" "Int" "y" "x"

theorem rejected (k : Bad) :
    wellFormed (graphWith (invalid k)) ∧ (read (graphWith (invalid k)) "demo").isNone ∧
    Annotated.analyze ⟨180,184⟩ (invalid k) = none := by
  cases k <;> exact ⟨by decide +kernel,by decide +kernel,rfl⟩

end Pipeline.Surface.Tr.Fragment.Witness.AnnOps
