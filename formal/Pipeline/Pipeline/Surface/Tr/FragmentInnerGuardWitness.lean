import Pipeline.Surface.Tr.FragmentRhsWitness

/-! # Experimental F0019 / #248, scoped arithmetic in mixed guards -/

namespace Pipeline.Surface.Tr.Fragment.Witness.InnerGuard
open _root_.Surface LocalTail
open Compare (graphWith stepWith)
open BlendGuard (second)
open LocalGuards.Leaves (Plan Coverage)

def name (shadow : Bool) := if shadow then "y" else "t"

def binding (shadow : Bool) (x : String) : Sequential.Binding :=
  ⟨ident (name shadow) 159,⟨159,160⟩,⟨159,160⟩,ref x 161,⟨158,163⟩⟩

def sum (shadow : Bool) (x : String) (right : SExpr) : SExpr :=
  let body := Expr.mk (.block (.mk [(binding shadow x).stmt]
    (ref (name shadow) 164) ⟨157,166⟩)) ⟨157,166⟩
  .mk (.binary .add body right) ⟨157,168⟩

def operand (shadow : Bool) := sum shadow "y"
  (if shadow then ref "y" 167 else .mk (.int 1) ⟨167,168⟩)

def outer (value : SExpr) : Sequential.Binding :=
  ⟨ident "z" 155,⟨155,156⟩,⟨155,156⟩,value,⟨152,169⟩⟩

def initGuard (value : SExpr) (last : String) : List SStmt :=
  [.require (.mk (.block (.mk [FlagGuard.literal.stmt,(second "y").stmt,(outer value).stmt]
    (LeafGuard.pair 170 "x" last) ⟨125,178⟩)) ⟨125,178⟩) ⟨116,179⟩]

def test (value : SExpr) : SExpr := .mk (.binary .lt value (.mk (.int 2) ⟨169,170⟩)) ⟨157,170⟩

/-- The fresh case initializes z with { let t=y; t }+1. In the
comparison case { let y=y; y }+y reads the outer y twice. -/
def guards (shadow : Bool) := if shadow then SideGuard.withTest "x" (test (operand true)) 170 178
  else initGuard (operand false) "z"
def graph (shadow : Bool) := graphWith (guards shadow)
def stepHeader (shadow : Bool) := stepWith (guards shadow)

theorem valid (shadow : Bool) : ∃ src, Valid (graph shadow) "demo" src := by
  simp only [← bounded_iff,← Option.isSome_iff_exists]
  cases shadow <;> decide +kernel

theorem fresh (shadow : Bool) : ¬ Guarded.Prior (stepHeader shadow) := by
  have shape : (stepHeader shadow).2.body =
      .mk (guards shadow) (.mk .selfValue ⟨180,184⟩) ⟨112,233⟩ := rfl
  cases shadow <;> exact Guarded.outside rfl shape

inductive Bad where
  | self | future | sibling | suffix | wrongSort

def invalid (k : Bad) := graphWith (match k with
  | .self => initGuard (sum false "t" (.mk (.int 1) ⟨167,168⟩)) "z"
  | .future => initGuard (sum false "z" (.mk (.int 1) ⟨167,168⟩)) "z"
  | .sibling => initGuard (sum false "y" (ref "t" 167)) "z"
  | .suffix => initGuard (operand false) "t"
  | .wrongSort => SideGuard.withTest "x" (test (sum true "x" (ref "y" 167))) 170 178)

theorem rejected (k : Bad) :
    wellFormed (invalid k) ∧ (read (invalid k) "demo").isNone := by
  cases k <;> decide +kernel

theorem coverage (shadow : Bool) : Coverage (graph shadow) := by
  cases shadow
  · apply LeafGuard.coverNumbers (bs := [second "y",outer (operand false)])
      (l := ref "z" 172) (r := .mk (.int 2) ⟨174,175⟩)
      (Seq.useAt "x" 170) ⟨172,175⟩ ⟨170,175⟩ ⟨125,178⟩ ⟨125,178⟩ ⟨116,179⟩
    rfl
  · apply LeafGuard.coverNumbers (bs := [second "y"])
      (l := operand true) (r := .mk (.int 2) ⟨169,170⟩)
      (Seq.useAt "x" 153) ⟨157,170⟩ ⟨153,170⟩ ⟨125,178⟩ ⟨125,178⟩ ⟨116,179⟩
    rfl

def ordered (shadow : Bool) : Writes :=
  ⟨[(⟨157,168⟩,.number),(⟨167,168⟩,.number),(⟨157,166⟩,.number),
    (⟨164,165⟩,.number),(⟨161,162⟩,.number)],
    (if shadow then [(⟨167,168⟩,"y")] else []) ++ [(⟨164,165⟩,name shadow),(⟨161,162⟩,"y")]⟩

theorem order (shadow : Bool) (d : Nat) :
    ∃ flat, Fusion.Side SideGuard.localsXY (d+3) (operand shadow) (ordered shadow) flat 3 := by
  cases shadow
  · exact ⟨_,.arith _ (.inl rfl) rfl
      (.bind (binding false "y") _ _ rfl (.number (.use (Seq.useAt "y" 161) (by exact .head _)))
        (.number (.use (Seq.useAt "t" 164) (by exact .head _)))) (.number (.lit _ _))⟩
  · exact ⟨_,.arith _ (.inl rfl) rfl
      (.bind (binding true "y") _ _ rfl (.number (.use (Seq.useAt "y" 161) (by exact .head _)))
        (.number (.use (Seq.useAt "y" 164) (by exact .head _))))
      (.number (.use (Seq.useAt "y" 167) (by exact .head _)))⟩

def testWrites : Writes :=
  ⟨[(⟨157,170⟩,.flag),(⟨169,170⟩,.number)] ++ (ordered true).types,(ordered true).names⟩

def marks (shadow : Bool) := if shadow then SideGuard.withMarks testWrites 170 178
  else RhsGuard.marksAt 170 "z" (ordered false)

theorem positions {s h shadow w} (plan : Plan s h ⟨180,184⟩ (guards shadow) w) :
    w = marks shadow := by
  cases shadow
  · obtain ⟨_,tree⟩ := order false 13
    exact RhsGuard.arithmeticMarks (outer (operand false)) 170 (.inl rfl) rfl tree plan
  · obtain ⟨_,tree⟩ := order true 12
    have cmp : Fusion.Formula SideGuard.localsXY (test (operand true)) testWrites testWrites 4 :=
      .wrapped _ (.inl rfl) rfl tree (.number (.lit _ _))
    exact SideGuard.ltMarks (stop := 170) (close := 178) cmp plan

end Pipeline.Surface.Tr.Fragment.Witness.InnerGuard
