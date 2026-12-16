import Pipeline.Surface.Tr.FragmentAnnotatedTerms
import Pipeline.Surface.Tr.FragmentScopedInitWitness

/-! # Experimental F0019 / #248, annotations across cross-sort rebinding -/

namespace Pipeline.Surface.Tr.Fragment.Witness.AnnotatedGuard
open _root_.Surface LocalTail
open Compare (graphWith fileWith stepWith)
open Sorted (bindingScanner)

inductive Case where
  | copy | restore

/-- In both cases the annotated Boolean initializer reads integer y.
In the second case a local integer x shadows the flag only in the left
operand. The sibling needs the restored flag. -/
def sequence (k : Case) (first second src sibling num : String) : List SStmt :=
  let b := BlendGuard.second "y"
  let before := match k with
    | .copy => b.stmt
    | .restore => Annotated.stmt {b with value := .mk (.int 1) ⟨150,151⟩} (some (ty first 146))
  let rhs := match k with
    | .copy =>
      let inner := ScopedInit.bind "t" 156 158 (ref src 157)
      let cmp := Expr.mk (.binary .eq (ref "t" 158) (.mk (.int 2) ⟨160,161⟩)) ⟨158,161⟩
      Expr.mk (.block (.mk [inner] cmp ⟨156,163⟩)) ⟨156,163⟩
    | .restore =>
      let inner := ScopedInit.bind "x" 156 158 (ref src 157)
      let cmp := Expr.mk (.binary .eq (.mk (.int 2) ⟨158,159⟩) (ref "x" 159)) ⟨158,160⟩
      let lhs := Expr.mk (.block (.mk [inner] cmp ⟨156,161⟩)) ⟨156,161⟩
      Expr.mk (.binary .and lhs (ref sibling 161)) ⟨156,163⟩
  let y : SStmt := .let_ (.mk (.path (path "y" 151)) ⟨151,152⟩) (some (ty second 152)) rhs ⟨151,164⟩
  let x : Sequential.Binding := ⟨ident "x" 165,⟨165,166⟩,⟨165,166⟩,.mk (.int 1) ⟨167,168⟩,⟨164,169⟩⟩
  [.require (.mk (.block (.mk [FlagGuard.literal.stmt,before,y,x.stmt]
    (FinalGuard.tail .pair "y" num) ⟨125,178⟩)) ⟨125,178⟩) ⟨116,179⟩]

def guards (k : Case) := sequence k "Int" "Bool" "y" "x" "x"
def graph (k : Case) := graphWith (guards k)

theorem valid (k : Case) : ∃ src, Valid (graph k) "demo" src := by
  simp only [← bounded_iff,← Option.isSome_iff_exists]
  cases k <;> decide +kernel

theorem missed (k : Case) : bindingScanner.analyze ⟨180,184⟩ (guards k) = none := by
  cases k <;> rfl

theorem outside (k : Case) : ¬ bindingScanner.family.Coverage (graph k) := by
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
  let rhs : Writes := match k with
    | .copy => ⟨[(⟨156,163⟩,.flag),(⟨158,161⟩,.flag),(⟨160,161⟩,.number),(⟨158,159⟩,.number),
        (⟨157,158⟩,.number)],[(⟨158,159⟩,"t"),(⟨157,158⟩,"y")]⟩
    | .restore => ⟨[(⟨156,163⟩,.flag),(⟨161,162⟩,.flag),(⟨156,161⟩,.flag),
        (⟨158,160⟩,.flag),(⟨158,159⟩,.number),(⟨159,160⟩,.number),(⟨157,158⟩,.number)],
        [(⟨161,162⟩,"x"),(⟨159,160⟩,"x"),(⟨157,158⟩,"y")]⟩
  let first : Span := match k with
    | .copy => ⟨149,150⟩
    | .restore => ⟨150,151⟩
  ⟨[(⟨180,184⟩,.state),(⟨125,178⟩,.flag),(⟨170,175⟩,.flag),(⟨172,175⟩,.flag),
    (⟨174,175⟩,.number),(⟨172,173⟩,.number),(⟨170,171⟩,.flag),(⟨167,168⟩,.number)] ++
    rhs.types ++ [(first,.number),(⟨135,139⟩,.flag)],
    [(⟨172,173⟩,"x"),(⟨170,171⟩,"y")] ++ rhs.names⟩

theorem order (k : Case) : Annotated.analyze ⟨180,184⟩ (guards k) = some (marks k) := by
  cases k <;> rfl

inductive Bad where
  | expectedInt | expectedBool | self | leak | oldSort | sibling

def invalid : Bad → List SStmt
  | .expectedInt => sequence .copy "Int" "Int" "y" "x" "x"
  | .expectedBool => sequence .restore "Bool" "Bool" "y" "x" "x"
  | .self => sequence .copy "Int" "Bool" "t" "x" "x"
  | .leak => sequence .copy "Int" "Bool" "y" "x" "t"
  | .oldSort => sequence .copy "Int" "Bool" "y" "x" "y"
  | .sibling => sequence .restore "Int" "Bool" "y" "y" "x"

theorem rejected (k : Bad) :
    wellFormed (graphWith (invalid k)) ∧ (read (graphWith (invalid k)) "demo").isNone ∧
    Annotated.analyze ⟨180,184⟩ (invalid k) = none := by
  cases k <;> exact ⟨by decide +kernel,by decide +kernel,rfl⟩

theorem cover {ss w} (ok : Annotated.analyze ⟨180,184⟩ ss = some w) :
    Annotated.Coverage (graphWith ss) := by
  intro f mem
  obtain rfl : f = fileWith ss := List.mem_singleton.mp mem
  change ∀ h ∈ [FuelCases.item false 0,stepWith ss,FuelCases.item false 2,FuelCases.item false 3], _
  simp only [List.forall_mem_cons,List.not_mem_nil]
  have prev := FuelCases.coverage false (FuelCases.file false) (.head _)
  exact ⟨.inl ((prev _ (.head _)).resolve_right (by rintro ⟨_,_,bad⟩; contradiction)),
    .inr ⟨rfl,ss,⟨180,184⟩,⟨112,233⟩,rfl,Annotated.conditions ok⟩,
    .inl ((prev _ (.tail _ (.tail _ (.head _)))).resolve_right (by rintro ⟨bad,_⟩; contradiction)),
    .inl ((prev _ (.tail _ (.tail _ (.tail _ (.head _))))).resolve_right
      (by rintro ⟨bad,_⟩; contradiction)),fun _ bad => bad.elim⟩

end Pipeline.Surface.Tr.Fragment.Witness.AnnotatedGuard
