import Pipeline.Surface.Tr.FragmentSortedGuard
import Pipeline.Surface.Tr.FragmentSeriesWitness

/-! # Experimental F0019 / #248, cross-sort shadowing inside operands -/

namespace Pipeline.Surface.Tr.Fragment.Witness.SortedGuard
open _root_.Surface LocalTail
open Compare (graphWith fileWith stepWith)
open InnerGuard (initGuard)
open Sorted (scanner)

theorem cover {F : Fragment.Series.Scanner} {ss w} (ok : F.analyze ⟨180,184⟩ ss = some w) :
    F.family.Coverage (graphWith ss) := by
  intro f mem
  obtain rfl : f = fileWith ss := List.mem_singleton.mp mem
  change ∀ h ∈ [FuelCases.item false 0,stepWith ss,FuelCases.item false 2,FuelCases.item false 3], _
  simp only [List.forall_mem_cons,List.not_mem_nil]
  have prev := FuelCases.coverage false (FuelCases.file false) (.head _)
  exact ⟨.inl ((prev _ (.head _)).resolve_right (by rintro ⟨_,_,bad⟩; contradiction)),
    .inr ⟨rfl,ss,⟨180,184⟩,⟨112,233⟩,rfl,Fragment.Series.Scanner.conditions ok⟩,
    .inl ((prev _ (.tail _ (.tail _ (.head _)))).resolve_right (by rintro ⟨bad,_⟩; contradiction)),
    .inl ((prev _ (.tail _ (.tail _ (.tail _ (.head _))))).resolve_right
      (by rintro ⟨bad,_⟩; contradiction)),fun _ bad => bad.elim⟩

def mixed (v : String) (right : SExpr := .mk (.int 1) ⟨167,168⟩) :=
  let t := {InnerGuard.binding false "y" with value := .mk (.bool true) ⟨161,162⟩}
  let body := Expr.mk (.block (.mk [t.stmt,(SeriesGuard.next v).stmt]
    (ref "u" 165) ⟨157,167⟩)) ⟨157,167⟩
  Expr.mk (.binary .add body right) ⟨157,168⟩

/-- The second y reads its Boolean predecessor. Integer x shadows
the outer flag. The sibling must recover the original integer y. -/
def shadow (first tail sibling : String) :=
  let y : Sequential.Binding := ⟨ident "y" 158,⟨158,159⟩,⟨158,159⟩,ref first 159,⟨158,160⟩⟩
  let copy : Sequential.Binding := ⟨ident "y" 160,⟨160,161⟩,⟨160,161⟩,ref "y" 161,⟨160,162⟩⟩
  let x : Sequential.Binding := ⟨ident "x" 162,⟨162,163⟩,⟨162,163⟩,.mk (.int 1) ⟨163,164⟩,⟨162,164⟩⟩
  let body := Expr.mk (.block (.mk [y.stmt,copy.stmt,x.stmt]
    (ref tail 165) ⟨157,167⟩)) ⟨157,167⟩
  Expr.mk (.binary .add body (ref sibling 167)) ⟨157,168⟩

def guards (k : Bool) := if k then SeriesGuard.comparison (shadow "x" "x" "y")
  else initGuard (mixed "y") "z"

def graph (k : Bool) := graphWith (guards k)

theorem valid (k : Bool) : ∃ src, Valid (graph k) "demo" src := by
  simp only [← bounded_iff,← Option.isSome_iff_exists]
  cases k <;> decide +kernel

theorem missed (k : Bool) : Fragment.Series.analyze ⟨180,184⟩ (guards k) = none := by
  cases k <;> rfl

theorem outside (k : Bool) : ¬ Fragment.Series.family.Coverage (graph k) := by
  intro cov
  have shape : (stepWith (guards k)).2.body =
      .mk (guards k) (.mk .selfValue ⟨180,184⟩) ⟨112,233⟩ := rfl
  have active : ¬ Guarded.Prior (stepWith (guards k)) := by
    cases k <;> exact Guarded.outside rfl shape
  obtain ⟨_,_,_,_,body,forms⟩ :=
    (cov _ (.head _) (stepWith (guards k)) (.tail _ (.head _))).resolve_left active
  cases shape.symm.trans body
  cases k <;> obtain ⟨_,_,_,eq,run⟩ := forms _ (.head _) <;> cases eq <;> contradiction

def marks (k : Bool) : Writes :=
  if k then SideGuard.withMarks
    ⟨[(⟨155,168⟩,.flag),(⟨157,168⟩,.number),(⟨167,168⟩,.number),(⟨157,167⟩,.number),
      (⟨165,166⟩,.number),(⟨163,164⟩,.number),(⟨161,162⟩,.flag),(⟨159,160⟩,.flag),
      (⟨155,156⟩,.number)],[(⟨167,168⟩,"y"),(⟨165,166⟩,"x"),(⟨161,162⟩,"y"),
      (⟨159,160⟩,"x"),(⟨155,156⟩,"y")]⟩ 168 178
  else RhsGuard.marksAt 170 "z"
    ⟨[(⟨157,168⟩,.number),(⟨167,168⟩,.number),(⟨157,167⟩,.number),(⟨165,166⟩,.number),
      (⟨164,165⟩,.number),(⟨161,162⟩,.flag)],[(⟨165,166⟩,"u"),(⟨164,165⟩,"y")]⟩

theorem order (k : Bool) : scanner.analyze ⟨180,184⟩ (guards k) = some (marks k) := by
  cases k <;> rfl

inductive Bad where
  | future | self | boolTail | sibling | suffix | hidden | stale | missing

def invalid : Bad → List SStmt
  | .future => initGuard (mixed "z") "z"
  | .self => initGuard (mixed "u") "z"
  | .boolTail => initGuard (mixed "t") "z"
  | .sibling => initGuard (mixed "y" (ref "u" 167)) "z"
  | .suffix => initGuard (mixed "y") "u"
  | .hidden => SeriesGuard.comparison (shadow "x" "y" "y")
  | .stale => SeriesGuard.comparison (shadow "x" "x" "x")
  | .missing => SeriesGuard.comparison (shadow "t" "x" "y")

theorem rejected (k : Bad) :
    wellFormed (graphWith (invalid k)) ∧ (read (graphWith (invalid k)) "demo").isNone ∧
    scanner.analyze ⟨180,184⟩ (invalid k) = none := by
  cases k <;> exact ⟨by decide +kernel,by decide +kernel,rfl⟩

end Pipeline.Surface.Tr.Fragment.Witness.SortedGuard
