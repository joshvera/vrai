import Pipeline.Surface.Tr.Whole.Records.BodySlotAssignments
/-! F0019, #440. Follow the recording owner through ordinary jobs. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Index
open _root_.Surface
open _root_.Surface.Check (St M)
open BodyHistory (bindRun)

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

variable {k : Extent}

def JobOK (k : Extent) : Job → Prop
  | .ordinary .. => True
  | .instanceOf mb => Good k mb

def Snapshot (v : Visit) : Prop :=
  State (extent v.before) v.before ∧ JobOK (extent v.before) v.job

instance : Bound Visit := ⟨fun _ => Snapshot, fun _ a => a⟩

theorem signatureTypes {v : Option Check.Callable} {sig : Signature}
    (valid : Good k v) (h : signature v = some sig) : Good k sig.params ∧ Good k sig.result := by
  unfold signature at h
  split at h <;> try contradiction
  · cases h; exact (Good.fn (Good.unsome valid))
  · cases h; exact (Good.action (Good.unsome valid))

theorem bodyParams {sig : Signature} {o} (ps : Good k sig.params)
    (own : Good k o) (f : FnItem) : Safe k (parameters f sig o) := by
  obtain ⟨params,a,r⟩ := sig
  dsimp only at ps
  unfold parameters
  checker_index

/-- Ordinary calls only reset within and synthetic. Use the actual
schedule's exit mode when discharging the remaining inMono bit. -/
private theorem directVisit {s t : St} {u h}
    (ok : State (extent s) s) (done : (Job.ordinary u h).check.run s = .ok ((),t))
    (off : t.inMono = false) : State (extent t) t := by
  obtain ⟨o,i,f⟩ := h
  obtain ⟨endSt,run,rfl⟩ := Pass.inUnitEffect (i := u) (f := Check.defineCallable o i f)
    (s := s) (t := t) (a := ()) done
  change (Job.ordinary u (o,i,f)).definition.run _ = _ at run
  rw [dispatch_eq,dispatch] at run
  obtain ⟨name,b,key,tail⟩ := bindRun run
  have localOk : State (extent s) {s with cur := u} := by checker_index
  have read : Safe (extent s) (Job.ordinary u (o,i,f)).key := by
    simp only [Job.key]; checker_index
  have before := (read (s := {s with cur := u}) (Extent.refl _) localOk key).2.1
  rw [StateT.run_bind,StateT.run_get,pure_bind] at tail
  dsimp only at tail
  cases sig : signature (b.callables.get? name) with
  | none =>
    rw [sig] at tail
    cases tail
    change State (extent endSt) _
    checker_index
  | some a =>
    rw [sig] at tail
    obtain ⟨ps,result⟩ := signatureTypes (before.callables name) sig
    unfold call at tail
    obtain ⟨value,y,owner,rest⟩ := bindRun tail
    have checkOwner : Safe (extent b) (Job.ordinary u (o,i,f)).owner := by
      simp only [Job.owner]; checker_index
    obtain ⟨le,hy,own⟩ := checkOwner (Extent.refl _) before owner
    obtain ⟨args,r,pars,body⟩ := bindRun rest
    obtain ⟨more,hr,valid⟩ := bodyParams (Bound.more le ps) own _ (Extent.refl _) hy pars
    have retTy := Bound.more more (Bound.more le result)
    have selfTy := Bound.more more own
    rw [StateT.run_bind,StateT.run_modify,pure_bind] at body
    obtain ⟨⟨⟩,z,inside,clear⟩ := bindRun body
    have marked : State (extent r) ((Job.ordinary u (o,i,f)).mark name r) := by
      simp only [Job.mark]; checker_index
    have block : Safe (extent r) (Check.withSelfTy value (Check.withBody args (checkBlock a f))) := by
      unfold checkBlock
      checker_index
    have after := (block (s := (Job.ordinary u (o,i,f)).mark name r) (Extent.refl _) marked inside).2.1
    cases clear
    change z.inMono = false at off
    change State (extent z) _
    cases after
    constructor <;> first | assumption | exact Owned.quiet off rfl

/-- Reserve an inactive address in a unit past all the header jobs.
Only the mode projection of the existing slot proof is used here. -/
def watch (limit : Nat) : Slots.Address := ⟨limit,some "",⟨0,0⟩,none,none⟩

theorem initialMode {g m st} {w : History g m st} (p : Phases w) :
    Slots.Rest (watch p.declared.units.size) p.declared := by
  let a := Slots.quiet (watch p.declared.units.size)
  refine BodyLayout.ConstantRows.setupAway (a := a) p ?_ ?_
  · rw [recordingStartOfStable (w := w) (resolvedInputStability w)]
    refine ⟨Slots.Tables.inactive _ (fun _ h => nomatch h.2),rfl,?_,.free,fun _ h => nomatch h⟩
    exact ⟨by simp [BodyEntry.recordingStart]; rfl,by simp [BodyEntry.recordingStart]⟩
  · intro _ _ _ _ _
    exact Or.inr fun h => nomatch h.2

private theorem directHeaders {s t : St} {u hs limit xs}
    (run : (headers u hs).run s = .ok (xs,t)) (lt : u < limit)
    (ok : State (extent s) s) (mode : Slots.Rest (watch limit) s) :
    State (extent t) t ∧ Slots.Rest (watch limit) t ∧ ∀ v ∈ xs, Snapshot v := by
  unfold headers at run
  induction hs generalizing s xs with
  | nil => rw [List.mapM_nil] at run; cases run; exact ⟨ok,mode,by simp⟩
  | cons h hs ih =>
    rw [List.mapM_cons] at run
    obtain ⟨v,b,one,rest⟩ := bindRun run
    obtain ⟨vs,c,more,last⟩ := bindRun rest
    cases last
    unfold BodyHistory.visit at one
    rw [StateT.run_bind,StateT.run_get,pure_bind] at one
    obtain ⟨⟨⟩,z,done,last⟩ := bindRun one
    cases last
    have next := Slots.preserveWhen (v := ⟨.ordinary u h,s,b⟩) done mode
      (fun _ _ => .free) (fun q _ => .inl fun live => by
        have eq := live.1
        rw [Slots.modeUnit] at eq
        exact False.elim (Nat.ne_of_lt lt eq))
    obtain ⟨endOk,endMode,members⟩ := ih more (directVisit ok done next.instance_) next
    exact ⟨endOk,endMode,by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | later
      · exact ⟨ok,True.intro⟩
      · exact members v later⟩

theorem directIndices {s t : St} {us limit xs}
    (run : (ordinary us).run s = .ok (xs,t)) (bound : ∀ u ∈ us, u < limit)
    (ok : State (extent s) s) (mode : Slots.Rest (watch limit) s) :
    State (extent t) t ∧ ∀ v ∈ xs, Snapshot v := by
  induction us generalizing s xs with
  | nil => rw [ordinary] at run; cases run; exact ⟨ok,by simp⟩
  | cons u us ih =>
    rw [ordinary,StateT.run_bind,Pass.localItems,okBind] at run
    obtain ⟨vs,c,one,h⟩ := bindRun run
    obtain ⟨more,d,rest,last⟩ := bindRun h
    cases last
    obtain ⟨valid,quiet,here⟩ := directHeaders one (bound _ (.head _)) ok mode
    obtain ⟨final,later⟩ := ih rest (fun j m => bound j (.tail _ m)) valid quiet
    exact ⟨final,List.forall_mem_append.mpr ⟨here,later⟩⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Index
