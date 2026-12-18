import Pipeline.Surface.Tr.Whole.Records.BodyRecursiveSite

/-! F0019, #440. Once a resolution names a final callable signature,
the committed declaration supplies the body, and all parameter and
result types refer only to allocated layout rows. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open BodyHistory.Index (Good recorded)
open BodyLimits (ScanCx RequestRoots roots)
variable {g : Graph} {m : String} {c : ScanCx} {rs : RequestRoots c.st}
  {key : String} {sig : BodyHistory.Signature}

theorem Requirements.InvokeGap.noSignature (gap : InvokeGap c key)
    (hc : Check.checkModel g m true = .ok c.st) (selected : roots c.st = .ok rs)
    (found : BodyHistory.signature (c.st.callables.get? key) = some sig) : False := by
  obtain ⟨history⟩ := BodyHistory.checkedHistory hc
  cases gap with
  | item absent =>
    obtain ⟨_,_,visit,same⟩ := BodyHistory.callableCoverage history selected found
    have item := (BodyHistory.declarationPreservation selected visit).item
    rw [same,absent] at item
    contradiction
  | signature absent =>
    unfold BodyHistory.signature at found
    split at found
    · exact (absent _ _).1 (by assumption)
    · exact (absent _ _).2 (by assumption)
    contradiction
  | @layout params result t action call mem why =>
    have inv := recorded history
    have good := Good.unsome (Good.rewrite call (inv.callables key))
    have types : Good (BodyHistory.Index.extent c.st) params ∧
        Good (BodyHistory.Index.extent c.st) result := by
      cases action
      · exact Good.fn good
      exact Good.action good
    rcases why with fault | ⟨bad,_⟩
    · refine fault.allocated inv.types ?_ rfl
      rcases List.mem_cons.mp mem with rfl | tail
      · exact types.2
      exact types.1 _ tail
    contradiction

theorem Requirements.CallGap.unresolved {site loc} (gap : CallGap c site loc)
    (hc : Check.checkModel g m true = .ok c.st) (selected : roots c.st = .ok rs) :
    (∃ name, BodyLimits.resolved c site = some (.fn name) ∧
      BodyHistory.signature (c.st.callables.get? name) = none ∧ loc = site) ∨
    ∃ t i, BodyLimits.resolved c site = some (.ctor t i) ∧ (BodyLimits.ctors c t)[i]? = none := by
  cases gap with
  | ctor read absent => exact .inr ⟨_,_,read,absent⟩
  | @invoke name read why =>
    refine .inl ⟨_,read,?_,rfl⟩
    cases found : BodyHistory.signature (c.st.callables.get? name) with
    | none => rfl
    | some => exact (why.noSignature hc selected found).elim

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
