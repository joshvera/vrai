import Pipeline.Surface.Tr.FragmentNumInitWitness

/-! # Experimental F0019 / #248, direct Boolean require roots -/

namespace Pipeline.Surface.Tr.Fragment.Witness.RootFlag
open _root_.Surface LocalTail
open Compare (graphWith stepWith)
open NestedAnn (bind)

inductive Case where
  | neg | reverse | flat | suffix

def negate (ss : List SStmt) : List SStmt := match ss with
  | [.require e p] => [.require (.mk (.unary .not e) ⟨124,178⟩) p]
  | _ => []

def left : SExpr :=
  let b := bind "x" "Bool" 121 131 (.mk (.bool true) ⟨127,131⟩)
  .mk (.block (.mk [b] (ref "x" 133) ⟨120,139⟩)) ⟨120,139⟩

def right (op : _root_.Surface.BinaryOp) (ann : String) (value : SExpr) : SExpr :=
  let b := bind "x" ann 151 157 value
  let t := Expr.mk (.binary op (ref "x" 158) (.mk (.int 2) ⟨160,161⟩)) ⟨158,161⟩
  .mk (.block (.mk [b] t ⟨150,170⟩)) ⟨150,170⟩

def num (op : _root_.Surface.BinaryOp) := right op "Int" (.mk (.int 1) ⟨156,157⟩)

def pair (rhs : SExpr) : List SStmt :=
  let first := Expr.mk (.binary .and left (.mk (.bool true) ⟨141,145⟩)) ⟨120,145⟩
  [.require (.mk (.binary .and first rhs) ⟨120,170⟩) ⟨116,171⟩]

def chain (rhs : SExpr) : List SStmt :=
  [.require (.mk (.unary .not left) ⟨119,139⟩) ⟨116,140⟩, .require rhs ⟨142,171⟩,
    .require (.mk (.bool false) ⟨173,178⟩) ⟨172,179⟩]

/-- Negate the previous complete guard. In reverse the checker visits
the right block first. In flat and suffix, unrelated bindings share
a spelling across operands or statements. -/
def guards : Case → List SStmt
  | .neg => negate (NumInit.guards .sum)
  | .reverse => [.require (.mk (.binary .eq (.mk (.int 3) ⟨120,121⟩) (num .add))
      ⟨120,170⟩) ⟨116,171⟩]
  | .flat => pair (num .lt)
  | .suffix => chain (num .lt)

def graph (k : Case) := graphWith (guards k)

theorem valid (k : Case) : ∃ src, Valid (graph k) "demo" src := by
  simp only [← bounded_iff,← Option.isSome_iff_exists]
  cases k <;> decide +kernel

theorem missed (k : Case) : Annotated.TypedGuards.analyze ⟨180,184⟩ (guards k) = none := by
  cases k <;> rfl

theorem outside (k : Case) : ¬ Annotated.TypedGuards.Coverage (graph k) := by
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
  let l : Writes := ⟨[(⟨120,139⟩,.flag),(⟨133,134⟩,.flag),(⟨127,131⟩,.flag)],[(⟨133,134⟩,"x")]⟩
  let r : Writes := ⟨[(⟨150,170⟩,.flag),(⟨158,161⟩,.flag),(⟨160,161⟩,.number),
    (⟨158,159⟩,.number),(⟨156,157⟩,.number)],[(⟨158,159⟩,"x")]⟩
  let body : Writes := match k with
    | .neg =>
      let old := NumInit.marks .sum
      ⟨(⟨124,178⟩,.flag) :: old.types.tail,old.names⟩
    | .reverse => ⟨[(⟨120,170⟩,.flag),(⟨120,121⟩,.number),(⟨150,170⟩,.number),
        (⟨158,161⟩,.number),(⟨160,161⟩,.number),(⟨158,159⟩,.number),(⟨156,157⟩,.number)],r.names⟩
    | .flat => ((l.mark ⟨141,145⟩ .flag).thenWrite r).mark ⟨120,170⟩ .flag
    | .suffix => ((l.mark ⟨119,139⟩ .flag).thenWrite r).mark ⟨173,178⟩ .flag
  body.mark ⟨180,184⟩ .state

theorem order (k : Case) : Annotated.analyze ⟨180,184⟩ (guards k) = some (marks k) := by
  cases k <;> rfl

inductive Bad where
  | number | wrong | annotation | sibling | suffix | premature | escape | shadow

def invalid : Bad → List SStmt
  | .number => [.require (num .add) ⟨116,171⟩]
  | .wrong => pair (num .add)
  | .annotation => chain (right .lt "Bool" (.mk (.int 1) ⟨156,157⟩))
  | .sibling => pair (ref "x" 150)
  | .suffix => chain (ref "x" 150)
  | .premature => negate (NumInit.invalid .self)
  | .escape => negate (NumInit.invalid .leak)
  | .shadow => negate (NumInit.invalid .stale)

theorem rejected (k : Bad) :
    wellFormed (graphWith (invalid k)) ∧ (read (graphWith (invalid k)) "demo").isNone ∧
    Annotated.analyze ⟨180,184⟩ (invalid k) = none := by
  cases k <;> exact ⟨by decide +kernel,by decide +kernel,rfl⟩

end Pipeline.Surface.Tr.Fragment.Witness.RootFlag
