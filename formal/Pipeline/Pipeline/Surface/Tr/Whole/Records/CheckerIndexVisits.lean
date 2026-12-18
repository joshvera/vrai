import Pipeline.Surface.Tr.Whole.Records.CheckerIndexModel
/-! Every visit inherits the allocation bound from its actual predecessor,
including instances enqueued by another body or by model lowering. -/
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

theorem Safe.visit (j : Job) (good : JobOK k j) : Safe k (visit j) := by
  intro s h hs v t run
  unfold BodyHistory.visit at run
  rw [StateT.run_bind,StateT.run_get,pure_bind] at run
  obtain ⟨⟨⟩,z,check,last⟩ := bindRun run
  cases last
  have ok : Safe k j.check := by
    cases j with
    | ordinary u hd => obtain ⟨o,i,f⟩ := hd; simp only [Job.check]; checker_index
    | instanceOf mb =>
      change Good k mb at good
      simp only [Job.check]; checker_index
  obtain ⟨le,valid,_⟩ := ok h hs check
  refine ⟨le,valid,hs,?_⟩
  cases j with
  | ordinary => trivial
  | instanceOf mb => exact Bound.more h (show Good k mb from good)

theorem Safe.headers u hs : Safe k (headers u hs) := by
  unfold BodyHistory.headers
  apply listMap
  · exact allList fun _ => ⟨fun _ _ => trivial,fun _ _ => trivial,trivial⟩
  intro a m _ _
  exact Safe.visit (k := m) (.ordinary u a) True.intro

theorem Safe.ordinary us : Safe k (ordinary us) := by
  induction us generalizing k <;> rw [ordinary] <;> checker_index

theorem Safe.queue d : Safe k (queue d) := by
  induction d generalizing k with
  | zero => rw [queue]; checker_index
  | succ d ih =>
    rw [queue]
    apply read
    intro s h hs
    split
    · rename_i mb ms e
      obtain ⟨head,tail⟩ := Good.uncons (Good.rewrite e hs.pending)
      apply seqUnit
      · checker_index
      intro _
      apply seq (Safe.visit (k := extent s) (.instanceOf mb) head)
      intro v m le ok
      exact seq ih (fun vs j l more => ret (Good.cons (Bound.more l ok) more))
    · checker_index

theorem Safe.declarations : Safe k declarations := by
  unfold BodyHistory.declarations
  checker_index

theorem recordingInitial (st : St) :
    State (extent (BodyEntry.recordingStart st)) (BodyEntry.recordingStart st) := by
  constructor
  all_goals first
    | rfl
    | exact Good.nil
    | exact Good.none
    | exact Good.fresh
    | exact Good.toArray Good.nil
    | (intro k; simp only [BodyEntry.recordingStart,Std.HashMap.get?_empty]; exact Good.none)
    | (intro k v hit; simp [BodyEntry.recordingStart] at hit)

private theorem checkedIndices {g m st} (w : History g m st) :
    State (extent st) st ∧ ∀ v ∈ w.visits, Snapshot v := by
  obtain ⟨p⟩ := phases w
  have start : State (extent w.source) w.source := by
    rw [recordingStartOfStable (w := w) (resolvedInputStability w)]
    exact recordingInitial st
  obtain ⟨_,hs,_⟩ := Safe.declarations (Extent.refl _) start p.setup
  obtain ⟨_,ht,jobs⟩ := Safe.ordinary _ (Extent.refl _) hs p.calls
  obtain ⟨_,hu,early⟩ := Safe.queue _ (Extent.refl _) ht p.first
  have model : Safe (extent p.defined) (Check.inUnit 0 (Check.lowerModel false)) := by
    checker_index
  obtain ⟨_,hv,_⟩ := model (Extent.refl _) hu p.model
  obtain ⟨_,endState,late⟩ := Safe.queue _ (Extent.refl _) hv p.second
  constructor
  · rw [w.output,p.finished]
    cases endState
    constructor <;> assumption
  rw [p.visits]
  exact List.forall_mem_append.mpr ⟨List.forall_mem_append.mpr ⟨jobs,early⟩,late⟩

/-- The final recording includes all types allocated while draining the
second queue, including the field types of generic instances. -/
theorem recorded {g m st} (w : History g m st) : State (extent st) st :=
  (checkedIndices w).1

theorem snapshots {g m st} (w : History g m st) : ∀ v ∈ w.visits, Snapshot v :=
  (checkedIndices w).2

theorem typeHome {g m st} {i : Nat} {d : Check.TypeDef} (w : History g m st) (slot : st.types[i]? = some d) :
    ∃ u, st.typeUnits[i]? = some u := by
  have size : st.types.size = st.typeUnits.size := (recorded w).homes
  have inRange : i < st.types.size := (Array.getElem?_eq_some_iff.mp slot).choose
  rw [size] at inRange
  exact ⟨_,Array.getElem?_eq_getElem inRange⟩

private theorem signatureTypes {v : Option Check.Callable} {sig : Signature}
    (valid : Good k v) (h : signature v = some sig) : Good k sig.params ∧ Good k sig.result := by
  unfold signature at h
  split at h <;> try contradiction
  · cases h; exact (Good.fn (Good.unsome valid))
  · cases h; exact (Good.action (Good.unsome valid))

private theorem bodyParams {sig : Signature} {o} (ps : Good k sig.params)
    (own : Good k o) (f : FnItem) : Safe k (parameters f sig o) := by
  obtain ⟨params,a,r⟩ := sig
  dsimp only at ps
  unfold parameters
  checker_index

theorem signatureAt {g model st} {w : History g model st} {i p} (atBlock : At w i p) :
    State (extent p.start) p.start ∧ Good (extent p.start) p.sig.result := by
  obtain ⟨v,hit,pos⟩ := Option.bind_eq_some_iff.mp atBlock.position
  obtain ⟨start,job⟩ := snapshots w v (List.mem_of_getElem? hit)
  have localOk : State (extent v.before) (v.job.localState v.before) := by
    cases eq : v.job with
    | ordinary =>
      simp only [Job.localState]
      checker_index
    | instanceOf mb =>
      rw [eq] at job
      change Good (extent v.before) mb at job
      simp only [Job.localState]
      checker_index
  have same : extent v.before = extent (v.job.localState v.before) := by
    cases v.job <;> rfl
  have keyOk : Safe (extent v.before) v.job.key := by
    cases v.job <;> simp only [Job.key] <;> checker_index
  unfold blockAt lookup at pos
  cases key : v.job.key.run (v.job.localState v.before) with
  | error => rw [key] at pos; contradiction
  | ok pair =>
    obtain ⟨name,b⟩ := pair
    obtain ⟨le,hs,_⟩ := keyOk (by rw [← same]; exact Extent.refl _) (same ▸ localOk) key
    simp only [key,okBind] at pos
    cases sig : signature (b.callables.get? name) with
    | none => rw [sig] at pos; contradiction
    | some a =>
      rw [sig] at pos
      change (enter v.job name a b).toOption = some p at pos
      unfold enter at pos
      obtain ⟨args,res⟩ := signatureTypes (hs.callables name) sig
      have owner : Safe (extent b) v.job.owner := by
        cases eq : v.job with
        | ordinary => simp only [Job.owner]; checker_index
        | instanceOf mb =>
          rw [eq] at job
          change Good (extent v.before) mb at job
          simp only [Job.owner]; checker_index
      cases o : v.job.owner.run b with
      | error => rw [o] at pos; contradiction
      | ok pair =>
        obtain ⟨value,u⟩ := pair
        obtain ⟨le',hu,own⟩ := owner (Extent.refl _) hs o
        simp only [o,okBind] at pos
        cases body : (parameters v.job.item a value).run u with
        | error => rw [body] at pos; contradiction
        | ok pair =>
          obtain ⟨result,z⟩ := pair
          obtain ⟨more,hz,valid⟩ := bodyParams (Bound.more le' args) own _
            (Extent.refl _) hu body
          simp only [body,okBind] at pos
          cases pos
          have finalOwner := Bound.more more own
          have resultTy := Bound.more more (Bound.more le' res)
          cases v.job <;> simp only [Job.mark] <;> refine ⟨?_,resultTy⟩ <;>
            change State (extent z) _ <;> checker_index

theorem stateAt {g model st} {w : History g model st} {i p} (atBlock : At w i p) :
    State (extent p.start) p.start := (signatureAt atBlock).1

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Index
