import Pipeline.Surface.Tr.Whole.Records.CheckerIndexOrdinary
/-! Every visit inherits the allocation bound from its actual predecessor,
including instances enqueued by another body or by model lowering. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Index
open _root_.Surface
open _root_.Surface.Check (St M)
open BodyHistory (bindRun)

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

variable {k : Extent}

theorem Safe.instanceVisit (mb : Check.Pending) (good : Good k mb) :
    Safe k (visit (.instanceOf mb)) := by
  intro s h hs v t run
  unfold BodyHistory.visit at run
  rw [StateT.run_bind,StateT.run_get,pure_bind] at run
  obtain ⟨⟨⟩,z,check,last⟩ := bindRun run
  cases last
  have ok : Safe k (Job.instanceOf mb).check := by
    simp only [Job.check]; checker_index
  obtain ⟨le,valid,_⟩ := ok h hs check
  exact ⟨le,valid,hs,Bound.more h good⟩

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
      apply seq (Safe.instanceVisit (k := extent s) mb head)
      intro v m le ok
      exact seq ih (fun vs j l more => ret (Good.cons (Bound.more l ok) more))
    · checker_index

/-- The index at the exact entry to ordinary header registration. -/
theorem registrationInput {s a b c d : St}
    (types : Check.declareTypes.run (BodyEntry.recordingStart s) = .ok ((),a))
    (consts : (Check.declareConsts false).run a = .ok ((),b))
    (givens : Check.checkGivens.run b = .ok ((),c))
    (defs : Check.defineTypes.run c = .ok ((),d)) : State (extent d) d := by
  obtain ⟨_,ia,_⟩ := Safe.declareTypes (Extent.refl _) (recordingInitial s) types
  obtain ⟨_,ib,_⟩ := Safe.declareConsts _ (Extent.refl _) ia consts
  obtain ⟨_,ic,_⟩ := Safe.checkGivens (Extent.refl _) ib givens
  have owners : Pass.Owners (BodyEntry.recordingStart s) :=
    ⟨rfl,by intro name i hit; simp [BodyEntry.recordingStart] at hit⟩
  exact definitionIndices
    (Pass.definitionFills defs (Pass.beforeDefinition owners types consts givens)).2 ic

/-- The registration environment comes from this recording's type
definitions. No bound or header is recovered from a second body run. -/
theorem Safe.declarations {s t : St}
    (setup : declarations.run (BodyEntry.recordingStart s) = .ok ([],t)) :
    State (extent t) t ∧ HeaderEnv t := by
  unfold BodyHistory.declarations at setup
  obtain ⟨⟨⟩,a,types,h⟩ := bindRun setup
  obtain ⟨⟨⟩,b,consts,h⟩ := bindRun h
  obtain ⟨⟨⟩,c,givens,h⟩ := bindRun h
  obtain ⟨⟨⟩,d,defs,h⟩ := bindRun h
  obtain ⟨⟨⟩,e,calls,h⟩ := bindRun h
  obtain ⟨⟨⟩,f,derived,h⟩ := bindRun h
  obtain ⟨⟨⟩,g,specs,finish⟩ := bindRun h
  have env : HeaderEnv d := by
    have init := Pass.Safe.declareTypes _ (.refl _) types
    have front := (Pass.Safe.checkGivens.progress givens).trans (Pass.Safe.defineTypes _ (.refl _) defs)
    have same := ((init.toEffect.trans (Pass.installConstants consts).1).trans front.toEffect).input
    refine ⟨d,?_,.refl _⟩
    rw [show BodyEntry.recordingStart d = BodyEntry.recordingStart s from sameInput same]
    unfold beforeHeaders
    rw [StateT.run_bind,types,okBind,StateT.run_bind,consts,okBind,StateT.run_bind,givens,okBind]
    exact defs
  have back : Pass.Progress true e t :=
    ((Pass.Safe.declareDerived.progress derived).trans (Pass.Safe.declareSpecs.progress specs)).trans
      (Pass.Safe.defineConsts.progress finish)
  have id' := registrationInput types consts givens defs
  obtain ⟨_,ie⟩ := Safe.declareCallables env id' calls
  obtain ⟨_,if',_⟩ := Safe.declareDerived (Extent.refl _) ie derived
  obtain ⟨_,ig,_⟩ := Safe.declareSpecs (Extent.refl _) if' specs
  obtain ⟨_,it,_⟩ := Safe.defineConsts (Extent.refl _) ig finish
  exact ⟨it,env.later ((Pass.declare calls).after back).trail.env⟩

private theorem checkedIndices {g m st} (w : History g m st) :
    State (extent st) st ∧ HeaderEnv st ∧ ∀ v ∈ w.visits, Snapshot v := by
  obtain ⟨p⟩ := phases w
  have setup := p.setup
  rw [recordingStartOfStable (w := w) (resolvedInputStability w)] at setup
  obtain ⟨hs,env⟩ := Safe.declarations setup
  obtain ⟨ht,jobs⟩ := directIndices p.calls (fun _ h => List.mem_range.mp h) hs (initialMode p)
  obtain ⟨_,hu,early⟩ := Safe.queue _ (Extent.refl _) ht p.first
  have model : Safe (extent p.defined) (Check.inUnit 0 (Check.lowerModel false)) := by
    checker_index
  obtain ⟨_,hv,_⟩ := model (Extent.refl _) hu p.model
  obtain ⟨_,endState,late⟩ := Safe.queue _ (Extent.refl _) hv p.second
  constructor
  · rw [w.output,p.finished]
    cases endState
    constructor <;> assumption
  refine ⟨env.later ((Pass.direct p.calls).effect.toEffect.env.trans (Pass.logs p).1.env),?_⟩
  rw [p.visits]
  exact List.forall_mem_append.mpr ⟨List.forall_mem_append.mpr ⟨jobs,early⟩,late⟩

/-- The final recording includes all types allocated while draining the
second queue, including the field types of generic instances. -/
theorem recorded {g m st} (w : History g m st) : State (extent st) st :=
  (checkedIndices w).1

theorem headerEnv {g m st} (w : History g m st) : HeaderEnv st :=
  (checkedIndices w).2.1

theorem snapshots {g m st} (w : History g m st) : ∀ v ∈ w.visits, Snapshot v :=
  (checkedIndices w).2.2

theorem typeHome {g m st} {i : Nat} {d : Check.TypeDef} (w : History g m st) (slot : st.types[i]? = some d) :
    ∃ u, st.typeUnits[i]? = some u := by
  have size : st.types.size = st.typeUnits.size := (recorded w).homes
  have inRange : i < st.types.size := (Array.getElem?_eq_some_iff.mp slot).choose
  rw [size] at inRange
  exact ⟨_,Array.getElem?_eq_getElem inRange⟩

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
