import Pipeline.Surface.Tr.FragmentScopedInit
import Pipeline.Surface.Tr.FragmentScopedFlagWitness

/-! # Experimental F0019 / #248, scoped initializers in both guard walks -/

namespace Pipeline.Surface.Tr.Fragment.Witness.ScopedInit
open _root_.Surface LocalTail
open Compare (graphWith stepWith)
open Sorted (equalities)

inductive Case where
  | copy | restore | deep | tail

def bind (name : String) (p q : Nat) (e : SExpr) : SStmt :=
  Sequential.Binding.stmt ⟨ident name p,⟨p,p+1⟩,⟨p,p+1⟩,e,⟨p,q⟩⟩

/-- Rebind integer y to a Boolean computed in the incoming scope.
In the restore case x is an integer only inside the left operand. -/
def prefixGuard (k : Case) (src inner sibling flag num : String) : List SStmt :=
  let copy := bind "t" 155 157 (ref src 156)
  let cmp := Expr.mk (.binary .eq (ref inner 158) (.mk (.int 2) ⟨160,161⟩)) ⟨158,161⟩
  let rhs := match k with
    | .restore =>
      let rev := Expr.mk (.binary .eq (.mk (.int 2) ⟨158,159⟩) (ref inner 159)) ⟨158,160⟩
      let left := Expr.mk (.block (.mk [bind "x" 155 157 (ref src 156)] rev ⟨154,161⟩)) ⟨154,161⟩
      Expr.mk (.binary .and left (ref sibling 161)) ⟨153,163⟩
    | .deep =>
      let sub := Expr.mk (.block (.mk [copy] cmp ⟨154,162⟩)) ⟨154,162⟩
      Expr.mk (.block (.mk [bind "x" 153 162 sub] (ref sibling 162) ⟨153,164⟩)) ⟨153,164⟩
    | _ => Expr.mk (.block (.mk [copy] cmp ⟨154,163⟩)) ⟨154,163⟩
  let y : Sequential.Binding := ⟨ident "y" 152,⟨152,153⟩,⟨152,153⟩,rhs,⟨151,164⟩⟩
  let x : Sequential.Binding := ⟨ident "x" 165,⟨165,166⟩,⟨165,166⟩,.mk (.int 1) ⟨167,168⟩,⟨164,169⟩⟩
  [.require (.mk (.block (.mk [FlagGuard.literal.stmt,(BlendGuard.second "y").stmt,
    y.stmt,x.stmt] (FinalGuard.tail .pair flag num) ⟨125,178⟩)) ⟨125,178⟩) ⟨116,179⟩]

/-- The same initializer inside a nonempty final Boolean block. -/
def tailGuard (src use : String) : List SStmt :=
  let cmp := Expr.mk (.binary .eq (ref "z" 172) (.mk (.int 2) ⟨173,174⟩)) ⟨172,174⟩
  let rhs := Expr.mk (.block (.mk [bind "z" 170 172 (ref src 171)] cmp ⟨170,175⟩)) ⟨170,175⟩
  FinalGuard.block "y" (.mk (.block (.mk [bind "t" 169 175 rhs] (ref use 175) ⟨169,177⟩)) ⟨169,177⟩)

def guards (k : Case) := match k with
  | .tail => tailGuard "x" "t"
  | .restore => prefixGuard k "y" "x" "x" "y" "x"
  | _ => prefixGuard k "y" "t" "x" "y" "x"

def graph (k : Case) := graphWith (guards k)

theorem valid (k : Case) : ∃ src, Valid (graph k) "demo" src := by
  simp only [← bounded_iff,← Option.isSome_iff_exists]
  cases k <;> decide +kernel

theorem missed (k : Case) : equalities.scopedScanner.analyze ⟨180,184⟩ (guards k) = none := by
  cases k <;> rfl

theorem outside (k : Case) : ¬ equalities.scopedScanner.family.Coverage (graph k) := by
  intro cov
  have shape : (stepWith (guards k)).2.body =
      .mk (guards k) (.mk .selfValue ⟨180,184⟩) ⟨112,233⟩ := rfl
  have active : ¬ Guarded.Prior (stepWith (guards k)) := by
    cases k <;> exact Guarded.outside rfl shape
  obtain ⟨_,_,_,_,body,forms⟩ :=
    (cov _ (.head _) (stepWith (guards k)) (.tail _ (.head _))).resolve_left active
  cases shape.symm.trans body
  cases k <;> obtain ⟨_,_,_,eq,run⟩ := forms _ (.head _) <;> cases eq <;> contradiction

/-- The expected recordings are newest first. In restore the checker
visits x before the literal in 2 == x, then reads the outer Boolean x. -/
def marks (k : Case) : Writes :=
  let inner : Writes := ⟨[(⟨158,161⟩,.flag),(⟨160,161⟩,.number),(⟨158,159⟩,.number),
    (⟨156,157⟩,.number)],[(⟨158,159⟩,"t"),(⟨156,157⟩,"y")]⟩
  let rhs : Writes := match k with
    | .copy => inner.mark ⟨154,163⟩ .flag
    | .restore => ⟨[(⟨153,163⟩,.flag),(⟨161,162⟩,.flag),(⟨154,161⟩,.flag),
        (⟨158,160⟩,.flag),(⟨158,159⟩,.number),(⟨159,160⟩,.number),(⟨156,157⟩,.number)],
        [(⟨161,162⟩,"x"),(⟨159,160⟩,"x"),(⟨156,157⟩,"y")]⟩
    | .deep => ⟨[(⟨153,164⟩,.flag),(⟨162,163⟩,.flag),(⟨154,162⟩,.flag)] ++ inner.types,
        [(⟨162,163⟩,"x")] ++ inner.names⟩
    | .tail => ⟨[(⟨156,159⟩,.flag),(⟨158,159⟩,.number),(⟨156,157⟩,.number)],[(⟨156,157⟩,"y")]⟩
  let last : Writes := match k with
    | .tail => ⟨[(⟨169,177⟩,.flag),(⟨175,176⟩,.flag),(⟨170,175⟩,.flag),(⟨172,174⟩,.flag),
        (⟨173,174⟩,.number),(⟨172,173⟩,.number),(⟨171,172⟩,.number)],
        [(⟨175,176⟩,"t"),(⟨172,173⟩,"z"),(⟨171,172⟩,"x")]⟩
    | _ => ⟨[(⟨170,175⟩,.flag),(⟨172,175⟩,.flag),(⟨174,175⟩,.number),(⟨172,173⟩,.number),
        (⟨170,171⟩,.flag)],[(⟨172,173⟩,"x"),(⟨170,171⟩,"y")]⟩
  ⟨[(⟨180,184⟩,.state),(⟨125,178⟩,.flag)] ++ last.types ++ [(⟨167,168⟩,.number)] ++
    rhs.types ++ [(⟨149,150⟩,.number),(⟨135,139⟩,.flag)],last.names ++ rhs.names⟩

theorem order (k : Case) :
    Sorted.bindingScanner.analyze ⟨180,184⟩ (guards k) = some (marks k) := by
  cases k <;> rfl

inductive Bad where
  | self | wrong | leak | oldSort | sibling | deep | tail | escaped

def invalid : Bad → List SStmt
  | .self => prefixGuard .copy "t" "t" "x" "y" "x"
  | .wrong => prefixGuard .copy "x" "t" "x" "y" "x"
  | .leak => prefixGuard .copy "y" "t" "x" "y" "t"
  | .oldSort => prefixGuard .copy "y" "t" "x" "y" "y"
  | .sibling => prefixGuard .restore "y" "x" "y" "y" "x"
  | .deep => prefixGuard .deep "y" "t" "t" "y" "x"
  | .tail => tailGuard "y" "t"
  | .escaped => tailGuard "x" "z"

theorem rejected (k : Bad) :
    wellFormed (graphWith (invalid k)) ∧ (read (graphWith (invalid k)) "demo").isNone ∧
    Sorted.bindingScanner.analyze ⟨180,184⟩ (invalid k) = none := by
  cases k <;> exact ⟨by decide +kernel,by decide +kernel,rfl⟩

end Pipeline.Surface.Tr.Fragment.Witness.ScopedInit
