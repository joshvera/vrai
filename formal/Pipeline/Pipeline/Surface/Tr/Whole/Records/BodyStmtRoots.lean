import Pipeline.Surface.Tr.Whole.Records.BodyStmtChildren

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

/-- The committed start has recording enabled even before we know
whether this declaration takes a state parameter. -/
theorem committedRecording {key start} (w : History g m st)
    (entry : BodyEntry.CommittedEntry st key start) : start.record = true := by
  by_cases hit : ∃ v ∈ w.visits, BodyHistory.dispatched key v = true
  · obtain ⟨_,_,pos,_,same⟩ := BodyEntry.committedOfSource w (replayInput w) hit
    rw [BodyEntry.entryUnique entry same]
    exact BodySound.recordingAtEntry pos
  · have missing : w.visits.find? (BodyHistory.dispatched key) = none := by
      cases h : w.visits.find? (BodyHistory.dispatched key) with
      | none => rfl
      | some v => exact False.elim (hit ⟨v,List.mem_of_find?_eq_some h,List.find?_some h⟩)
    have run := w.trace
    rw [BodyHistory.history,w.input,BodyHistory.okBind] at run
    have read := entry.atEntry
    simp only [BodyEntry.entryAt,BodyEntry.Recording.input,← replayInput w,BodyHistory.pick,
      run,BodyHistory.okBind,missing] at read
    contradiction

/-- Both kinds of statement head preserve the two checker modes.
For a value binding the annotation, RHS and pattern run in order. -/
theorem headEffect {step : Bool} {d stmt b u}
    (head : (if step then Check.stepStmtAt d stmt else binding d stmt).run b = .ok ((),u)) :
    BodyHistory.Pass.Effect true b u := by
  cases step with
  | true => exact ((BodyHistory.Pass.step d).stepStmtAt stmt).run head
  | false =>
    cases valueHead head with
    | value read expr pat _ _ =>
      have safe := BodyHistory.Pass.step d
      exact ((annotationEffect read).trans ((safe.exprAt _ _).run expr)).trans
        ((safe.letPatternAt _ _ _).run pat)

/-- No recording hypothesis on any intermediate frame. Even the
unframed path starts at the committed block and uses checked heads. -/
theorem StmtPath.recording {tail step d b xs n Γ c}
    (hc : Check.checkModel g m true = .ok st)
    (path : StmtPath rs tail step d b xs n Γ c) : b.record = true := by
  obtain ⟨w⟩ := BodyHistory.checkedHistory hc
  induction path with
  | root entry _ =>
    obtain ⟨_,_,committed,_,_,_,_,enter,_⟩ := entry.block
    have flag := committedRecording w committed
    cases enter
    exact flag
  | suffix _ head _ ih => exact (headEffect head).record.trans ih

end BodyStmt
end Pipeline.Surface.Tr.Fragment.Whole.Records
