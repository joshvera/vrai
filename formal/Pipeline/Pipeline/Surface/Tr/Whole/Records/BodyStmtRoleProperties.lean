import Pipeline.Surface.Tr.Whole.Records.BodyStmtRoleOperators
import Pipeline.Surface.Tr.Whole.Records.BodyRecordModel

/-! F0019, #440. Property selection uses either inline syntax or a
registered body. Both routes check formulas in a temporary body and
preserve the recorded intervals when returning to the caller. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed.Model
open _root_.Surface
open _root_.Surface.Check (M St)
open BodyHistory BodyHistory.Slots BodyHistory.RecordingFrame

variable {c : Cx} {sp : Span} {j : Nat}

theorem Walk.withBody {α} {work : M α} {inner : Check.Body} (body : Walk c sp j work) :
    Walk c sp j (Check.withBody inner work) := by
  refine ⟨fun bit r => Pass.Safe.withBody (body.effect bit r),?_⟩
  intro b x z run nd reg
  simp only [Check.withBody,StateT.run_bind,StateT.run_get,StateT.run_modify,
    pure_bind,StateT.run_pure] at run
  obtain ⟨⟨_,_⟩,call,last⟩ := bindResult run
  cases last
  have localReg : Registry c sp {b with body := inner} :=
    ⟨⟨reg.log.ledger,reg.log.signatures,reg.log.previous⟩,reg.bodies⟩
  have inside := body.steps (Pass.uncatch call (fun _ => ⟨_,rfl⟩)) nd localReg
  exact (Alias.replaceBody inner).trans (inside.trans (Alias.replaceBody b.body))

open BodyHistory.Pass in
theorem propertyAt {e : SExpr} (tables : Tables (site c sp) c.st)
    (src : Good ((site c sp).home j) e) (ty count) :
    Walk c sp j (BodyRecords.propertyAt e ty count) := by
  unfold BodyRecords.propertyAt
  apply Walk.withBody
  split
  · apply Walk.read (by checker_effect)
    intro s reg
    apply Walk.bind (Walk.qualify _)
    intro key
    split
    · rename_i item flag u found
      have source := Good.blockTail (reg.bodies _ _ _ _ found)
      apply Walk.bind
      · apply Walk.inUnit
        split
        · exact fair tables checkDepth ty u _ 0 source
        · exact temporalAt tables checkDepth ty u _ 0 false none source
      intro _; exact Walk.ret _
    all_goals exact Walk.fail
  · apply Walk.bind (temporalAt tables checkDepth ty j e 0 false none src)
    intro _; exact Walk.ret _

theorem properties {v : SExpr} (tables : Tables (site c sp) c.st)
    (src : Good ((site c sp).home j) v) (ty info) :
    Walk c sp j (BodyRecords.propertyLoop v ty info) := by
  unfold BodyRecords.propertyLoop
  apply Walk.loop
  intro e mem acc
  apply Walk.bind (propertyAt tables (Good.listOf src e mem) ty acc.properties.length)
  rintro ⟨name,formula⟩
  dsimp only
  split
  · exact Walk.impossible (by intro _ _ _ run; contradiction)
  split
  all_goals repeat' first | exact Walk.ret _ | exact Walk.impossible (by intro _ _ _ run; contradiction) | split

theorem fairnessItems {settings : Slots.Entries}
    (src : Good ((site c sp).home j) settings) :
    Good ((site c sp).home j) (((settings.lookup "fairness").map Check.listOf).getD []) :=
  Good.getD (Good.optionMap (Good.lookup src) (fun _ good => Good.listOf good)) Good.nil

theorem fairnessLoop {settings : Slots.Entries} (tables : Tables (site c sp) c.st)
    (src : Good ((site c sp).home j) settings) (ty) :
    Walk c sp j (forIn (((settings.lookup "fairness").map Check.listOf).getD [])
      PUnit.unit fun e _ => do
        Check.withBody (Check.freshBody .formula) (Check.fairnessIn e ty 0)
        pure (.yield PUnit.unit)) := by
  apply Walk.loop
  intro e mem _
  apply Walk.bind (Walk.withBody (fairness tables checkDepth ty j e 0 (fairnessItems src e mem)))
  intro _; exact Walk.ret _

theorem fairnessList {settings : Slots.Entries} (tables : Tables (site c sp) c.st)
    (src : Good ((site c sp).home j) settings) (ty) :
    Walk c sp j (do
      for e in ((settings.lookup "fairness").map Check.listOf).getD [] do
        Check.withBody (Check.freshBody .formula) (Check.fairnessIn e ty 0)) := by
  apply Walk.bind (fairnessLoop tables src ty)
  intro _; exact Walk.ret _

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed.Model
