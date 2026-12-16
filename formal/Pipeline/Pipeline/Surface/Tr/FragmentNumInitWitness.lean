import Pipeline.Surface.Tr.FragmentAnnArithWitness

/-! # Experimental F0019 / #248, arithmetic in typed initializers -/

namespace Pipeline.Surface.Tr.Fragment.Witness.NumInit
open _root_.Surface LocalTail
open Compare (graphWith stepWith)
open NestedAnn (bind)

inductive Case where
  | sum | shadow | nested | rebind

/-- The sum initializes z directly or inside another annotated let.
In shadow the inferred y uses the old y twice. The inner integer x
must disappear before the Boolean tail. In rebind the new integer x
uses the old Boolean x, then the restored integer y. -/
def sequence (k : Case) (outer inner src sibling : String) : List SStmt :=
  let initial := [FlagGuard.literal.stmt,(BlendGuard.second "y").stmt]
  let (binding,tail) := match k with
    | .shadow =>
      let b := bind "x" inner 157 163 (ref src 162)
      let mid := Expr.mk (.block (.mk [b] (ref "x" 163) ⟨157,165⟩)) ⟨157,165⟩
      let left := Expr.mk (.binary .sub (.mk (.int 2) ⟨156,157⟩) mid) ⟨156,165⟩
      let diff := Expr.mk (.binary .sub left (ref sibling 165)) ⟨156,166⟩
      (ScopedInit.bind "y" 151 166 diff, FinalGuard.tail .pair "x" "y")
    | .rebind =>
      let b := bind "y" inner 157 163 (ref src 162)
      let mid := Expr.mk (.block (.mk [b] (.mk (.int 1) ⟨163,164⟩) ⟨157,165⟩)) ⟨157,165⟩
      let sum := Expr.mk (.binary .add mid (ref sibling 165)) ⟨157,166⟩
      (bind "x" outer 151 166 sum, Expr.mk (.binary .eq (ref "x" 172)
        (.mk (.int 2) ⟨174,175⟩)) ⟨172,175⟩)
    | _ =>
      let offset := match k with | .nested => 5 | _ => 0
      let b := bind "t" inner (157+offset) (163+offset) (ref src (162+offset))
      let lhs := Expr.mk (.block (.mk [b] (ref "t" (163+offset))
        ⟨157+offset,165+offset⟩)) ⟨157+offset,165+offset⟩
      let sum := Expr.mk (.binary .add lhs (.mk (.int 1) ⟨165+offset,166+offset⟩))
        ⟨157+offset,166+offset⟩
      let rhs := match k with
        | .nested => Expr.mk (.block (.mk [bind "y" "Int" 157 171 sum]
            (ref "y" 171) ⟨157,173⟩)) ⟨157,173⟩
        | _ => sum
      (bind "z" outer 151 rhs.sp.hi rhs, match k with
        | .nested => Expr.mk (.binary .eq (ref sibling 174) (.mk (.int 2) ⟨175,176⟩)) ⟨174,176⟩
        | _ => FinalGuard.tail .pair "x" sibling)
  [.require (.mk (.block (.mk (initial ++ [binding]) tail ⟨125,178⟩)) ⟨125,178⟩) ⟨116,179⟩]

def guards (k : Case) := match k with
  | .shadow => sequence k "Int" "Int" "y" "y"
  | .rebind => sequence k "Int" "Bool" "x" "y"
  | _ => sequence k "Int" "Int" "y" "z"

def graph (k : Case) := graphWith (guards k)

theorem valid (k : Case) : ∃ src, Valid (graph k) "demo" src := by
  simp only [← bounded_iff,← Option.isSome_iff_exists]
  cases k <;> decide +kernel

theorem missed (k : Case) : Annotated.ArithmeticGuards.analyze ⟨180,184⟩ (guards k) = none := by
  cases k <;> rfl

theorem outside (k : Case) : ¬ Annotated.ArithmeticGuards.Coverage (graph k) := by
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
  let part : Writes := match k with
    | .sum => ⟨[(⟨170,175⟩,.flag),(⟨172,175⟩,.flag),(⟨174,175⟩,.number),(⟨172,173⟩,.number),
        (⟨170,171⟩,.flag),(⟨157,166⟩,.number),(⟨165,166⟩,.number),(⟨157,165⟩,.number),
        (⟨163,164⟩,.number),(⟨162,163⟩,.number)],
        [(⟨172,173⟩,"z"),(⟨170,171⟩,"x"),(⟨163,164⟩,"t"),(⟨162,163⟩,"y")]⟩
    | .shadow => ⟨[(⟨170,175⟩,.flag),(⟨172,175⟩,.flag),(⟨174,175⟩,.number),(⟨172,173⟩,.number),
        (⟨170,171⟩,.flag),(⟨156,166⟩,.number),(⟨165,166⟩,.number),(⟨156,157⟩,.number),
        (⟨157,165⟩,.number),(⟨163,164⟩,.number),(⟨162,163⟩,.number)],
        [(⟨172,173⟩,"y"),(⟨170,171⟩,"x"),(⟨165,166⟩,"y"),(⟨163,164⟩,"x"),(⟨162,163⟩,"y")]⟩
    | .nested => ⟨[(⟨174,176⟩,.flag),(⟨175,176⟩,.number),(⟨174,175⟩,.number),
        (⟨157,173⟩,.number),(⟨171,172⟩,.number),(⟨162,171⟩,.number),(⟨170,171⟩,.number),
        (⟨162,170⟩,.number),(⟨168,169⟩,.number),(⟨167,168⟩,.number)],
        [(⟨174,175⟩,"z"),(⟨171,172⟩,"y"),(⟨168,169⟩,"t"),(⟨167,168⟩,"y")]⟩
    | .rebind => ⟨[(⟨172,175⟩,.flag),(⟨174,175⟩,.number),(⟨172,173⟩,.number),
        (⟨157,166⟩,.number),(⟨165,166⟩,.number),(⟨157,165⟩,.number),(⟨163,164⟩,.number),
        (⟨162,163⟩,.flag)],[(⟨172,173⟩,"x"),(⟨165,166⟩,"y"),(⟨162,163⟩,"x")]⟩
  ⟨[(⟨180,184⟩,.state),(⟨125,178⟩,.flag)] ++ part.types ++
    [(⟨149,150⟩,.number),(⟨135,139⟩,.flag)],part.names⟩

theorem order (k : Case) : Annotated.analyze ⟨180,184⟩ (guards k) = some (marks k) := by
  cases k <;> rfl

inductive Bad where
  | outer | inner | self | leak | stale | sibling | wrong | escape

def invalid : Bad → List SStmt
  | .outer => sequence .sum "Bool" "Int" "y" "z"
  | .inner => sequence .sum "Int" "Bool" "y" "z"
  | .self => sequence .sum "Int" "Int" "z" "z"
  | .leak => sequence .sum "Int" "Int" "y" "t"
  | .stale => sequence .shadow "Int" "Int" "y" "x"
  | .sibling => sequence .rebind "Int" "Bool" "x" "x"
  | .wrong => sequence .rebind "Int" "Bool" "y" "y"
  | .escape => sequence .nested "Int" "Int" "y" "t"

theorem rejected (k : Bad) :
    wellFormed (graphWith (invalid k)) ∧ (read (graphWith (invalid k)) "demo").isNone ∧
    Annotated.analyze ⟨180,184⟩ (invalid k) = none := by
  cases k <;> exact ⟨by decide +kernel,by decide +kernel,rfl⟩

end Pipeline.Surface.Tr.Fragment.Witness.NumInit
