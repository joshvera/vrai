import Pipeline.Surface.Tr.FragmentAnnotatedWitness

/-! # Experimental F0019 / #248, annotations inside annotated initializers -/

namespace Pipeline.Surface.Tr.Fragment.Witness.NestedAnn
open _root_.Surface LocalTail
open Compare (graphWith stepWith)

inductive Case where
  | copy | restore | deep

def bind (name ann : String) (start stop : Nat) (rhs : SExpr) : SStmt :=
  .let_ (.mk (.path (path name start)) ⟨start,start+1⟩)
    (some (ty ann (start+1))) rhs ⟨start,stop⟩

/-- The new y is out of scope throughout its own initializer. In
restore the inner x shadows a flag, which must reappear in the tail.
In deep a numeric block contains a Boolean block, then the equality
outside both blocks reads the original integer y. -/
def sequence (k : Case) (outer inner src sibling : String) : List SStmt :=
  let initial := [FlagGuard.literal.stmt,(BlendGuard.second "y").stmt]
  let (more,tail) := match k with
    | .copy =>
      let b := bind "t" inner 156 162 (ref src 161)
      let cmp := Expr.mk (.binary .eq (ref "t" 162) (.mk (.int 2) ⟨163,164⟩)) ⟨162,164⟩
      let rhs := Expr.mk (.block (.mk [b] cmp ⟨156,165⟩)) ⟨156,165⟩
      let x : Sequential.Binding := ⟨ident "x" 165,⟨165,166⟩,⟨165,166⟩,.mk (.int 1) ⟨167,168⟩,⟨165,169⟩⟩
      ([bind "y" outer 151 165 rhs,x.stmt],FinalGuard.tail .pair "y" sibling)
    | .restore =>
      let b := bind "x" inner 156 162 (ref src 161)
      let cmp := Expr.mk (.binary .eq (.mk (.int 2) ⟨162,163⟩) (ref "x" 163)) ⟨162,164⟩
      let rhs := Expr.mk (.block (.mk [b] cmp ⟨156,165⟩)) ⟨156,165⟩
      ([bind "y" outer 151 165 rhs],Expr.mk (.binary .and (ref sibling 170) (ref "y" 172)) ⟨170,173⟩)
    | .deep =>
      let b := bind "t" "Int" 161 166 (ref src 165)
      let cmp := Expr.mk (.binary .eq (.mk (.int 2) ⟨166,167⟩) (ref "t" 167)) ⟨166,168⟩
      let y := bind "y" inner 156 169 (.mk (.block (.mk [b] cmp ⟨161,169⟩)) ⟨161,169⟩)
      let rhs := Expr.mk (.block (.mk [y] (.mk (.int 1) ⟨169,170⟩) ⟨155,171⟩)) ⟨155,171⟩
      ([bind "x" outer 151 171 rhs],Expr.mk (.binary .eq (ref "x" 172) (ref sibling 174)) ⟨172,175⟩)
  [.require (.mk (.block (.mk (initial ++ more) tail ⟨125,178⟩)) ⟨125,178⟩) ⟨116,179⟩]

def guards : Case → List SStmt
  | .deep => sequence .deep "Int" "Bool" "y" "y"
  | k => sequence k "Bool" "Int" "y" "x"

def graph (k : Case) := graphWith (guards k)

theorem valid (k : Case) : ∃ src, Valid (graph k) "demo" src := by
  simp only [← bounded_iff,← Option.isSome_iff_exists]
  cases k <;> decide +kernel

theorem missed (k : Case) : Annotated.Outer.analyze ⟨180,184⟩ (guards k) = none := by
  cases k <;> rfl

theorem outside (k : Case) : ¬ Annotated.Outer.Coverage (graph k) := by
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
    | .copy => ⟨[(⟨170,175⟩,.flag),(⟨172,175⟩,.flag),(⟨174,175⟩,.number),(⟨172,173⟩,.number),
        (⟨170,171⟩,.flag),(⟨167,168⟩,.number),(⟨156,165⟩,.flag),(⟨162,164⟩,.flag),
        (⟨163,164⟩,.number),(⟨162,163⟩,.number),(⟨161,162⟩,.number)],
        [(⟨172,173⟩,"x"),(⟨170,171⟩,"y"),(⟨162,163⟩,"t"),(⟨161,162⟩,"y")]⟩
    | .restore => ⟨[(⟨170,173⟩,.flag),(⟨172,173⟩,.flag),(⟨170,171⟩,.flag),
        (⟨156,165⟩,.flag),(⟨162,164⟩,.flag),(⟨162,163⟩,.number),(⟨163,164⟩,.number),
        (⟨161,162⟩,.number)],
        [(⟨172,173⟩,"y"),(⟨170,171⟩,"x"),(⟨163,164⟩,"x"),(⟨161,162⟩,"y")]⟩
    | .deep => ⟨[(⟨172,175⟩,.flag),(⟨174,175⟩,.number),(⟨172,173⟩,.number),
        (⟨155,171⟩,.number),(⟨169,170⟩,.number),(⟨161,169⟩,.flag),(⟨166,168⟩,.flag),
        (⟨166,167⟩,.number),(⟨167,168⟩,.number),(⟨165,166⟩,.number)],
        [(⟨174,175⟩,"y"),(⟨172,173⟩,"x"),(⟨167,168⟩,"t"),(⟨165,166⟩,"y")]⟩
  ⟨[(⟨180,184⟩,.state),(⟨125,178⟩,.flag)] ++ part.types ++
    [(⟨149,150⟩,.number),(⟨135,139⟩,.flag)],part.names⟩

theorem order (k : Case) : Annotated.analyze ⟨180,184⟩ (guards k) = some (marks k) := by
  cases k <;> rfl

inductive Bad where
  | outer | inner | self | leak | stale | deepSort | deepRead | deepLeak

def invalid : Bad → List SStmt
  | .outer => sequence .copy "Int" "Int" "y" "x"
  | .inner => sequence .copy "Bool" "Bool" "y" "x"
  | .self => sequence .copy "Bool" "Int" "t" "x"
  | .leak => sequence .copy "Bool" "Int" "y" "t"
  | .stale => sequence .copy "Bool" "Int" "y" "y"
  | .deepSort => sequence .deep "Int" "Int" "y" "y"
  | .deepRead => sequence .deep "Int" "Bool" "x" "y"
  | .deepLeak => sequence .deep "Int" "Bool" "y" "t"

theorem rejected (k : Bad) :
    wellFormed (graphWith (invalid k)) ∧ (read (graphWith (invalid k)) "demo").isNone ∧
    Annotated.analyze ⟨180,184⟩ (invalid k) = none := by
  cases k <;> exact ⟨by decide +kernel,by decide +kernel,rfl⟩

end Pipeline.Surface.Tr.Fragment.Witness.NestedAnn
