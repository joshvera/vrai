import Pipeline.Surface.Tr.FragmentSeriesPlan
import Pipeline.Surface.Tr.FragmentInnerGuardWitness

/-! # Experimental F0019 / #248, two inner lets in both operand contexts -/

namespace Pipeline.Surface.Tr.Fragment
open _root_.Surface LocalTail

namespace Series

/-- Compute the exact final recording from the raw require list. -/
def analyze (sp : Span) : List SStmt → Option Writes
  | [] => some ⟨[(sp,.state)],[]⟩
  | .require c _ :: ss => do
    let a ← inspect c
    return a.marks.thenWrite (← analyze sp ss)
  | _ => none

theorem conditions {sp ss w} (ok : analyze sp ss = some w) : Conditions ss := by
  induction ss generalizing w with
  | nil => simp [Conditions]
  | cons st ss ih =>
    cases st <;> try contradiction
    simp only [analyze,Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at ok
    obtain ⟨_,head,_,tail,_⟩ := ok
    exact List.forall_mem_cons.mpr ⟨⟨_,_,_,rfl,head⟩,ih tail⟩

theorem Plan.exact {sp ss w} (p : Plan sp ss w) : analyze sp ss = some w := by
  induction p with
  | done => rfl
  | guard ok _ ih => simp [analyze,ok,ih]

end Series

namespace Witness.SeriesGuard
open Compare (graphWith fileWith stepWith)
open InnerGuard (initGuard)
open Series (analyze)

theorem cover {ss w} (ok : analyze ⟨180,184⟩ ss = some w) :
    Series.family.Coverage (graphWith ss) := by
  intro f mem
  obtain rfl : f = fileWith ss := List.mem_singleton.mp mem
  change ∀ h ∈ [FuelCases.item false 0,stepWith ss,FuelCases.item false 2,FuelCases.item false 3], _
  simp only [List.forall_mem_cons,List.not_mem_nil]
  have prev := FuelCases.coverage false (FuelCases.file false) (.head _)
  exact ⟨.inl ((prev _ (.head _)).resolve_right (by rintro ⟨_,_,bad⟩; contradiction)),
    .inr ⟨rfl,ss,⟨180,184⟩,⟨112,233⟩,rfl,Series.conditions ok⟩,
    .inl ((prev _ (.tail _ (.tail _ (.head _)))).resolve_right (by rintro ⟨bad,_⟩; contradiction)),
    .inl ((prev _ (.tail _ (.tail _ (.tail _ (.head _))))).resolve_right
      (by rintro ⟨bad,_⟩; contradiction)),fun _ bad => bad.elim⟩

def next (v : String) : Sequential.Binding :=
  ⟨ident "u" 163,⟨163,164⟩,⟨163,164⟩,ref v 164,⟨163,165⟩⟩

def freshSum (v : String) (right : SExpr := .mk (.int 1) ⟨167,168⟩) : SExpr :=
  let t := InnerGuard.binding false "y"
  let body := Expr.mk (.block (.mk [t.stmt,(next v).stmt] (ref "u" 165) ⟨157,167⟩)) ⟨157,167⟩
  .mk (.binary .add body right) ⟨157,168⟩

/-- The first y reads the outer y through an empty group. Rebinding
x hides a Boolean only inside the left child of addition. -/
def shadowSum (init sibling : String) : SExpr :=
  let y : Sequential.Binding := ⟨ident "y" 159,⟨159,160⟩,⟨159,160⟩,
    SideGuard.wrap (ref init 161) ⟨160,163⟩,⟨158,163⟩⟩
  let x := {next "y" with binder := ident "x" 163}
  let body := Expr.mk (.block (.mk [y.stmt,x.stmt] (ref "x" 165) ⟨157,167⟩)) ⟨157,167⟩
  .mk (.binary .add body (ref sibling 167)) ⟨157,168⟩

def comparison (e : SExpr) :=
  SideGuard.withTest "x" (.mk (.binary .lt (ref "y" 155) e) ⟨155,168⟩) 168 178

def guards (shadow : Bool) := if shadow then comparison (shadowSum "y" "y")
  else initGuard (freshSum "t") "z"

def graph (shadow : Bool) := graphWith (guards shadow)

theorem valid (shadow : Bool) : ∃ src, Valid (graph shadow) "demo" src := by
  simp only [← bounded_iff,← Option.isSome_iff_exists]
  cases shadow <;> decide +kernel

def marks (shadow : Bool) : Writes :=
  if shadow then SideGuard.withMarks
    ⟨[(⟨155,168⟩,.flag),(⟨157,168⟩,.number),(⟨167,168⟩,.number),(⟨157,167⟩,.number),
      (⟨165,166⟩,.number),(⟨164,165⟩,.number),(⟨160,163⟩,.number),(⟨161,162⟩,.number),
      (⟨155,156⟩,.number)],[(⟨167,168⟩,"y"),(⟨165,166⟩,"x"),(⟨164,165⟩,"y"),
      (⟨161,162⟩,"y"),(⟨155,156⟩,"y")]⟩ 168 178
  else RhsGuard.marksAt 170 "z"
    ⟨[(⟨157,168⟩,.number),(⟨167,168⟩,.number),(⟨157,167⟩,.number),(⟨165,166⟩,.number),
      (⟨164,165⟩,.number),(⟨161,162⟩,.number)],[(⟨165,166⟩,"u"),(⟨164,165⟩,"t"),(⟨161,162⟩,"y")]⟩

theorem order (shadow : Bool) : analyze ⟨180,184⟩ (guards shadow) = some (marks shadow) := by
  cases shadow <;> rfl

theorem missed :
    Fusion.arithmetic SideGuard.localsXY 16 (freshSum "t") = false ∧
    Fusion.arithmetic SideGuard.localsXY 15 (shadowSum "y" "y") = false := ⟨rfl,rfl⟩

inductive Bad where
  | future | self | sibling | suffix | wrongInit | stale

def invalid : Bad → List SStmt
  | .future => initGuard (freshSum "z") "z"
  | .self => initGuard (freshSum "u") "z"
  | .sibling => initGuard (freshSum "t" (ref "u" 167)) "z"
  | .suffix => initGuard (freshSum "t") "u"
  | .wrongInit => comparison (shadowSum "x" "y")
  | .stale => comparison (shadowSum "y" "x")

theorem rejected (k : Bad) :
    wellFormed (graphWith (invalid k)) ∧ (read (graphWith (invalid k)) "demo").isNone ∧
    analyze ⟨180,184⟩ (invalid k) = none := by
  cases k <;> exact ⟨by decide +kernel,by decide +kernel,rfl⟩

end Witness.SeriesGuard
end Pipeline.Surface.Tr.Fragment
