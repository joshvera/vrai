import Pipeline.Surface.Tr.Whole.Records.BodyDispatch
import Pipeline.Surface.Tr.Whole.Records.BodyStmtAction
import Pipeline.Surface.Tr.Whole.Records.BodyStmtReads
import Pipeline.Surface.Tr.Whole.Records.BodyStmtNames

/-! F0019, #440. Derive the two premises of the statement entry proof
from the same completed run. No target layout is needed for lookup or
for replay of the recording input. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records
open _root_.Surface
open BodyHistory (History)
open BodyLimits (RequestRoots roots)

variable {g : Graph} {m : String} {st : Check.St} {rs : RequestRoots st}

namespace BodySound

/-- Recording starts with resolution and survives every visit up to and
including the parameter setup for this block. No selection is required. -/
theorem recordingAtEntry : RecordingAtEntry := by
  intro g m st w i p pos
  apply BodyHistory.Pass.recordAt pos
  rw [BodyHistory.recordingStartOfStable (w := w) (BodyHistory.resolvedInputStability w)]
  rfl

/-- The selector supplies the table even before a model frame is built.
Use the predicate at its requested index, including repeated keys. -/
theorem selectedTables (selected : roots st = .ok rs) : Tables rs := by
  obtain ⟨initial,next,tests⟩ := BodyLimits.roots_installed selected
  intro step r c req
  cases step with
  | true =>
    rcases req with ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩
    · exact initial
    · exact next
  | false =>
    obtain ⟨⟨i,p,hit,rfl⟩,_⟩ := req
    exact tests p (List.mem_of_getElem? hit)

end BodySound

namespace BodyStmt

/-- The law quantifies over selected requests. No additional table,
visit, signature preservation or arity assumption is needed. -/
theorem checkedRootLookup (w : History g m st) : RootLookup w := by
  intro rs step r c sig selected req found
  exact BodySound.rootLookup w selected (BodySound.selectedTables selected) selected req found

/-- The recording input is canonical even on a run without selected roots. -/
theorem replayInput (w : History g m st) : w.source = BodyEntry.recordingStart st :=
  BodyHistory.recordingStartOfStable (w := w) (BodyHistory.resolvedInputStability w)

/-- A successful check and selection supply both entry modes at the
same checker state for every requested occurrence. Only the scope of
a state argument needs the target layout and variable. -/
theorem selectedEntries (hc : Check.checkModel g m true = .ok st)
    (selected : roots st = .ok rs) :
    ∀ {step r c}, BodyEntry.Requested rs step r c →
      ∃ b, BodyEntry.Entry rs step r b c (.graph g m) ∧ BodyEntry.Entry rs step r b c ∧
        ∀ Γ, StateBinding rs r c Γ → BodyEntry.Scope b Γ c := by
  obtain ⟨w,entries⟩ := checkedRoot hc selected
  intro step r c req
  obtain ⟨b,graph,replay,scope⟩ := entries (checkedRootLookup w) req
  exact ⟨b,graph,replay (replayInput w),scope⟩

end BodyStmt
end Pipeline.Surface.Tr.Fragment.Whole.Records
