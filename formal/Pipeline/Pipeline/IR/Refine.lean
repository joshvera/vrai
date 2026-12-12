import Pipeline.IR.Live
import Pipeline.RefineVerify

/-!
# Refinement through the IR

`verifyRefineIR M A f` lowers the model `M` with the mapping `f` as a function of the state
(`fnAt`), and the spec
`A`, each to a `spock_ir` program whose `model.fair` lists its fairness conditions. It searches
the model's IR states, computes the hints on them (`View.hints`: the mapping's values, the
enabledness of the spec's conditions, the ranks), and runs the refinement check of
`Pipeline/Refine.lean` on the two contexts' views: every answer the check reads is the
reference evaluator's (`successors`, `runAction` of a fairness action, `callFn` of the
mapping), on IR values.

`verifyRefineIR_sound` gives `ClosedRefines M A f`, the statement `verifyRefineK` proves. It
is `View.closedRefines` at `R s x := Canon s ∧ enc s = x`: `refines_rep` and `fair_exit` are
not proved again. An IR error anywhere fails the check.
-/

namespace Pipeline.IR

open TypedTLA
open SpockIR (Ctx)

/-- The fairness entries of a context that lowers `M` with its fairness are `M`'s conditions. -/
theorem view_fair {M : Model} {c : Ctx} (hL : LowersFair M c) :
    (view c).FairSound enc Canon M.Fairness := by
  refine ⟨by simp [view, hL.length, Model.Fairness], fun i a o ha ho => ?_⟩
  simp only [Model.Fairness, view, List.getElem?_map, Option.map_eq_some_iff] at ha ho
  obtain ⟨b, hb, rfl⟩ := ha
  obtain ⟨o', ho', rfl⟩ := ho
  obtain ⟨hst, hact⟩ := hL.fair i b o' hb ho'
  exact ⟨hst, fun s l hs h => (hact hs (toOption_some h)).lists⟩


/-- **Lower, search, compute the hints and check refinement**, in one closed term, on IR
values. `frame` is the number of locals of a frame, `fuel` bounds the search's depth, and a
model or spec of more than `cap` nodes is rejected. -/
def verifyRefineIR (M A : Model) (f : Expr) (frame : Nat := 32) (fuel : Nat := 1000)
    (cap : Nat := lowerCap) : Bool :=
  match lowerWithin A frame [] cap with
  | some PA =>
    onIR M [f] frame fuel cap fun c t =>
      let mapv := fnVal c (fnAt M [f] 0)
      (view c).refineOK (view (ctxOf PA)) mapv t ((view c).hints (view (ctxOf PA)) mapv t.toList)
  | none => false

/-- **The refinement verdict through the IR is a verdict about the Typed TLA models.** -/
theorem verifyRefineIR_sound {M A : Model} {f : Expr} {frame fuel cap : Nat}
    (h : verifyRefineIR M A f frame fuel cap = true) : ClosedRefines M A f := by
  unfold verifyRefineIR at h
  split at h
  · next PA hPA =>
    obtain ⟨c, t, hL, hf, hT, hR⟩ := onIR_sound h
    have hA := lowerModel_fair (lowerWithin_some hPA)
    exact View.closedRefines (checkIR_sound hL.lowers hT) (view_sound hL.lowers) (view_fair hL)
      (view_sound hA.lowers) (view_fair hA) (fun _ _ hs hu => fnVal_sound (hf 0 f rfl) hs hu)
      (checkIR_closed hL.lowers hT) hR
  · cases h

/-- The IR's `init` and `next` answer only where the reference evaluator does not err, and
then the Typed TLA ones do not err either (`Listed`). -/
theorem view_nextOk {A : Model} {c : Ctx} (hL : Lowers A c) : NextOk (view c) enc Canon A :=
  ⟨fun _ h => (hL.init (toOption_some h)).1, fun _ _ hu h => (hL.next hu (toOption_some h)).1⟩

/-- **The IR route proves `ImagesOk` too.** -/
theorem verifyRefineIR_imagesOk {M A : Model} {f : Expr} {frame fuel cap : Nat}
    (h : verifyRefineIR M A f frame fuel cap = true) : ImagesOk M A f := by
  unfold verifyRefineIR at h
  split at h
  · next PA hPA =>
    obtain ⟨c, t, hL, hf, hT, hR⟩ := onIR_sound h
    have hA := lowerModel_fair (lowerWithin_some hPA)
    exact View.imagesOk cmpS_exact (view_nextOk hA.lowers)
      (fun _ _ hs hu => fnVal_sound (hf 0 f rfl) hs hu) (checkIR_closed hL.lowers hT) hR
  · cases h

end Pipeline.IR
