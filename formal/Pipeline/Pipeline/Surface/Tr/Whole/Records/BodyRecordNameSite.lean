import Pipeline.Surface.Tr.Whole.Records.BodyRecordModel

/-! F0019, #440. Protect both branches of a name lookup at the same
recorded body and the same source occurrence. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
open _root_.Surface
open _root_.Surface.Check (St)
open BodyHistory BodyHistory.Slots BodyLimits.Occurrence

variable {g : Graph} {model : String} {st : St} {w : History g model st}
  {rs : BodyLimits.RequestRoots st} {i : Nat} {q : BodyHistory.Block} {sp : Span}

/-- The ordinary and specialized tables differ only in the owner of
the address. The input state fixes the mode for either check. -/
def KeepsName (q : BodyHistory.Block) (sp : Span) : Prop :=
  ∀ (k : FocusAt true), (k.key = (ordinaryName q.start.cur sp).key ∨
    k.key = (specializedName q q.start.cur sp).key) →
    ∀ z, (checkBlock q.sig q.item).run q.start = .ok ((),z) →
      State k q.start → State k z

/-- Use the job at this index for the ordinary fallback too. A queued
job still needs the occurrence charge to exclude direct writers. -/
theorem recordedAbsent (selected : BodyLimits.roots st = .ok rs) (pos : At w i q)
    (cost : ByRole.Cost sp (bodySites q.item) 1 .resolution) (keep : KeepsName q sp) :
    st.monoRes.get? (q.key,q.start.cur,sp.lo,sp.hi) = none ∧
    st.resAt.get? (q.start.cur,sp.lo,sp.hi) = none := by
  refine ⟨specializedAbsent selected pos (keep _ (.inr rfl)),?_⟩
  obtain ⟨v,idx,hit⟩ := Option.bind_eq_some_iff.mp pos.position
  obtain ⟨p⟩ := phases w
  have unit := (BodyExpr.Registry.blockMode hit).1
  rw [unit]
  apply ordinaryAbsent p selected (List.mem_of_getElem? idx) hit cost
  intro _
  exact keep _ (.inl (by rw [unit]; rfl))

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
