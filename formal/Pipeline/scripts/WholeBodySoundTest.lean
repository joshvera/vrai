import Lean.CoreM
import Lean.Util.CollectAxioms
import Pipeline.Surface.Tr.Whole.Records.BodyStmtFamily
import Pipeline.Surface.Tr.Whole.Records.Layout

/-! F0019, #440. Exercise the existing layout family and check the
ordered request identity against the actual input predicate. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodySound
open _root_.Surface
open Whole2 (Ref)
open BodyLimits (RequestRoots)

/-- The mixed and counter layout proofs already supply the first projection. -/
theorem withLayouts
    (mutualIH : ∀ {p : Input} {rs : RequestRoots p.st}, Layout p → Selected p rs →
      BodyStmt.LetLookups rs ∧ BodyStmt.RhsChildren rs .empty ∧
      BodyStmt.ValueChildren rs .empty ∧ BodyStmt.ActionLetChildren rs (Alg.act .empty p.S) ∧
      BodyStmt.ActionChildren rs (Alg.act .empty p.S) (Out.top p.S)) :
    Sound (checkedBodies Layout) := by
  apply checkedSoundOf recordingAtEntry Layout.sound
  intro p rs layout selected
  obtain ⟨laws,rhs,value,binding,action⟩ := mutualIH layout selected
  exact BodyStmt.children selected.selected laws rhs value binding action

/-- Use the expression induction at every ordinary return, including
struct construction. The statement obligations contain no predicate tail,
scrutinee translation, translated guard pattern or enclosing step. -/
theorem withFamilyLayouts
    (families : ∀ {p : Input} {rs : RequestRoots p.st}, Layout p → Selected p rs →
      Expressions rs ∧ BodyStmt.LetLookups rs ∧ BodyStmt.RhsChildren rs .empty ∧
      (∀ e v z, BodyStmt.ResultStorage rs (checkDepth-1) (some .bool) e v z .bool) ∧
      BodyStmt.ActionLetChildren rs (Alg.act .empty p.S) ∧ BodyStmt.GuardStorage rs ∧
      BodyStmt.PendingChildren rs p.S) :
    Sound (checkedBodies Layout) := by
  apply familySound checkedModes Layout.sound
  intro p rs layout selected
  obtain ⟨expr,laws,rhs,result,binding,read,step⟩ := families layout selected
  exact ⟨expr,BodyStmt.remainder selected.selected expr laws rhs
    (fun e v z => BodyStmt.ResultStorage.read (result e v z))
    binding (BodyStmt.GuardStorage.read read) step⟩

/-- Static checking admits extra literals. A suffix in that mode cannot
be reached from any selected recording, even after a successful head. -/
theorem noStaticSuffix {g model st} {b : Check.St} {rs : RequestRoots st} {tail step d ss n Γ c}
    (hc : Check.checkModel g model true = .ok st) (selected : BodyLimits.roots st = .ok rs)
    (wide : b.staticOnly = true) : ¬ BodyStmt.StmtPath rs tail step d b ss n Γ c := by
  intro path
  have ordinary := checkedModes.onPath ⟨g,model,hc⟩ selected path
  rw [wide] at ordinary
  contradiction

/-- Changing only a path span must fail, even for two occurrences of the
same declaration. A key lookup or unordered membership would lose this. -/
theorem rejectMovedTest {p : Input} {rs : RequestRoots p.st} {r : Ref} {q} {i : Nat}
    (input : p.predicates[i]? = some r) (selected : rs.tests[i]? = some q)
    (changed : r.pathSpan ≠ q.val.site) : ¬ InputFor p rs := by
  intro h
  obtain ⟨a,hit,same⟩ := h.occurrence input
  obtain rfl := Option.some.inj (hit.symm.trans selected)
  exact changed (congrArg BodyLimits.Root.site same)

/-- A collapsed duplicate is also a different request list. -/
theorem rejectMissingTest {p : Input} {rs : RequestRoots p.st} {r : Ref} {i : Nat}
    (input : p.predicates[i]? = some r) (missing : rs.tests[i]? = none) :
    ¬ InputFor p rs := by
  intro h
  obtain ⟨_,hit,_⟩ := h.occurrence input
  rw [missing] at hit
  contradiction

private def audited : List Lean.Name := [
  ``BodyLimits.scanRoom, ``dispatch, ``rootLookup, ``start, ``site, ``actionStart, ``valueStart, ``predicateArity,
  ``actionBlock, ``predicateBlock, ``InputFor.occurrence, ``InputFor.tables, ``casesOfInput,
  ``BodyHistory.Pass.modesAt, ``BodyStmt.headEffect, ``checkedModes, ``noStaticSuffix,
  ``BodyStmt.valueBindings, ``BodyStmt.actionLets, ``BodyStmt.guardCases, ``BodyStmt.remainder,
  ``withFamilyLayouts, ``initial, ``next, ``test, ``checkedSoundOf, ``translationOrProblem, ``withLayouts, ``rejectMovedTest, ``rejectMissingTest]

#eval show Lean.CoreM Unit from do
  for name in audited do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
  IO.println s!"Verified {audited.length} checked body soundness axiom reports"

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodySound
