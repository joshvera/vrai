import Pipeline.Surface.Tr.FragmentFinalGuardWitness

/-! # Experimental F0019 / #248, Boolean blocks as operands after typed lets -/

namespace Pipeline.Surface.Tr.Fragment.Witness.ScopedFlag
open _root_.Surface LocalTail
open Compare (graphWith stepWith)
open Sorted (equalities)

inductive Case where
  | right | left | flat | equal

/-- The right block introduces t. The other cases shadow Boolean y
with integer y, check the comparison right first, then read outer y. -/
def nested (k : Case) (binder init use sibling : String) : List SStmt :=
  let p := match k with | .right => 171 | _ => 170
  let b : Sequential.Binding := ⟨ident binder p,⟨p,p+1⟩,⟨p,p+1⟩,ref init (p+1),⟨p,p+2⟩⟩
  let inner := match k with
    | .right => Expr.mk (.binary .eq (ref use 173) (.mk (.int 2) ⟨175,176⟩)) ⟨173,176⟩
    | _ => Expr.mk (.binary .eq (.mk (.int 2) ⟨172,173⟩) (ref use 173)) ⟨172,174⟩
  let q := match k with | .right => 177 | _ => 175
  let more := Expr.mk (.block (.mk [b.stmt] inner ⟨p,q⟩)) ⟨p,q⟩
  let link := Expr.mk (.binary .and more (ref sibling 175)) ⟨170,176⟩
  FinalGuard.block "y" (match k with
    | .right => .mk (.binary .and (ref sibling 170) more) ⟨170,177⟩
    | .left => link
    | .flat => .mk (.binary .and link (ref "y" 176)) ⟨170,177⟩
    | .equal => .mk (.binary .eq more (ref sibling 175)) ⟨170,176⟩)

def guards (k : Case) :=
  let name := match k with | .right => "t" | _ => "y"
  nested k name "x" name "y"

def graph (k : Case) := graphWith (guards k)

theorem valid (k : Case) : ∃ src, Valid (graph k) "demo" src := by
  simp only [← bounded_iff,← Option.isSome_iff_exists]
  cases k <;> decide +kernel

theorem missed (k : Case) : equalities.finalScanner.analyze ⟨180,184⟩ (guards k) = none := by
  cases k <;> rfl

theorem outside (k : Case) : ¬ equalities.finalScanner.family.Coverage (graph k) := by
  intro cov
  have shape : (stepWith (guards k)).2.body =
      .mk (guards k) (.mk .selfValue ⟨180,184⟩) ⟨112,233⟩ := rfl
  have active : ¬ Guarded.Prior (stepWith (guards k)) := by
    cases k <;> exact Guarded.outside rfl shape
  obtain ⟨_,_,_,_,body,forms⟩ :=
    (cov _ (.head _) (stepWith (guards k)) (.tail _ (.head _))).resolve_left active
  cases shape.symm.trans body
  cases k <;> obtain ⟨_,_,_,eq,run⟩ := forms _ (.head _) <;> cases eq <;> contradiction

/-- Flattening skips the intermediate conjunction, never its block.
The two reads of y on either side of the pop have different sorts. -/
def marks (k : Case) : Writes :=
  let left : Writes := ⟨[(⟨175,176⟩,.flag),(⟨170,175⟩,.flag),(⟨172,174⟩,.flag),
    (⟨172,173⟩,.number),(⟨173,174⟩,.number),(⟨171,172⟩,.number)],
    [(⟨175,176⟩,"y"),(⟨173,174⟩,"y"),(⟨171,172⟩,"x")]⟩
  let result : Writes := match k with
    | .right => ⟨[(⟨170,177⟩,.flag),(⟨171,177⟩,.flag),(⟨173,176⟩,.flag),(⟨175,176⟩,.number),
        (⟨173,174⟩,.number),(⟨172,173⟩,.number),(⟨170,171⟩,.flag)],
        [(⟨173,174⟩,"t"),(⟨172,173⟩,"x"),(⟨170,171⟩,"y")]⟩
    | .left | .equal => left.mark ⟨170,176⟩ .flag
    | .flat => ⟨[(⟨170,177⟩,.flag),(⟨176,177⟩,.flag)] ++ left.types,[(⟨176,177⟩,"y")] ++ left.names⟩
  ⟨[(⟨180,184⟩,.state),(⟨125,178⟩,.flag)] ++ result.types ++
    [(⟨167,168⟩,.number),(⟨156,159⟩,.flag),(⟨158,159⟩,.number),(⟨156,157⟩,.number),
      (⟨149,150⟩,.number),(⟨135,139⟩,.flag)],result.names ++ [(⟨156,157⟩,"y")]⟩

theorem order (k : Case) :
    equalities.scopedScanner.analyze ⟨180,184⟩ (guards k) = some (marks k) := by
  cases k <;> rfl

inductive Bad where
  | self | future | wrong | absent | oldSort | leak | flat | equal

def invalid : Bad → List SStmt
  | .self => nested .right "t" "t" "t" "y"
  | .future => nested .right "t" "x" "t" "t"
  | .wrong => nested .right "t" "y" "t" "y"
  | .absent => nested .right "t" "x" "u" "y"
  | .oldSort => nested .left "y" "y" "y" "y"
  | .leak => nested .left "t" "x" "t" "t"
  | .flat => nested .flat "y" "x" "y" "x"
  | .equal => nested .equal "y" "x" "y" "x"

theorem rejected (k : Bad) :
    wellFormed (graphWith (invalid k)) ∧ (read (graphWith (invalid k)) "demo").isNone ∧
    equalities.scopedScanner.analyze ⟨180,184⟩ (invalid k) = none := by
  cases k <;> exact ⟨by decide +kernel,by decide +kernel,rfl⟩

end Pipeline.Surface.Tr.Fragment.Witness.ScopedFlag
