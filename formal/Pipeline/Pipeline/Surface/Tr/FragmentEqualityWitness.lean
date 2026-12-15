import Pipeline.Surface.Tr.FragmentEqualityInit
import Pipeline.Surface.Tr.FragmentLogicWitness

/-! # Experimental F0019 / #248, compare integer equality against the prior less-than traces -/

namespace Pipeline.Surface.Tr.Fragment.Witness.EqualityInit
open _root_.Surface LocalTail
open Compare (graphWith stepWith)
open FormulaGuard (outer)
open LogicInit (Case Bad marks innerWith chainWith equalityWith)
open Sorted (equalities logical)

/-- Only the numeric test changes. The outer equality still compares
Booleans. The flattened conjunction keeps its other less-than leaf. -/
def guards : Case → List SStmt
  | .nested => innerWith .eq "y" "y" "z"
  | .flat => outer false (chainWith .eq "x") "y" "x"
  | .left => equalityWith .eq false "None"
  | .right => equalityWith .eq true "None"

def graph (k : Case) := graphWith (guards k)

theorem valid (k : Case) : ∃ src, Valid (graph k) "demo" src := by
  simp only [← bounded_iff,← Option.isSome_iff_exists]
  cases k <;> decide +kernel

theorem missed (k : Case) : logical.scanner.analyze ⟨180,184⟩ (guards k) = none := by
  cases k <;> rfl

theorem outside (k : Case) : ¬ logical.scanner.family.Coverage (graph k) := by
  intro cov
  have shape : (stepWith (guards k)).2.body =
      .mk (guards k) (.mk .selfValue ⟨180,184⟩) ⟨112,233⟩ := rfl
  have active : ¬ Guarded.Prior (stepWith (guards k)) := by
    cases k <;> exact Guarded.outside rfl shape
  obtain ⟨_,_,_,_,body,forms⟩ :=
    (cov _ (.head _) (stepWith (guards k)) (.tail _ (.head _))).resolve_left active
  cases shape.symm.trans body
  cases k <;> obtain ⟨_,_,_,eq,run⟩ := forms _ (.head _) <;> cases eq <;> contradiction

/-- Reuse exactly the previous recording lists, including right-first
numeric checking and the missing flattened conjunction root. -/
theorem order (k : Case) : equalities.scanner.analyze ⟨180,184⟩ (guards k) = some (marks k) := by
  cases k <;> rfl

def invalid : Bad → List SStmt
  | .self => innerWith .eq "t" "y" "z"
  | .future => innerWith .eq "z" "y" "z"
  | .wrong => innerWith .eq "x" "y" "z"
  | .copy => innerWith .eq "y" "t" "z"
  | .leak => innerWith .eq "y" "y" "u"
  | .flat => outer false (chainWith .eq "y") "y" "x"
  | .oldSort => outer false (chainWith .eq "x") "y" "y"
  | .left => equalityWith .eq false "y"
  | .right => equalityWith .eq true "x"

theorem rejected (k : Bad) :
    wellFormed (graphWith (invalid k)) ∧ (read (graphWith (invalid k)) "demo").isNone ∧
    equalities.scanner.analyze ⟨180,184⟩ (invalid k) = none := by
  cases k <;> exact ⟨by decide +kernel,by decide +kernel,rfl⟩

end Pipeline.Surface.Tr.Fragment.Witness.EqualityInit
