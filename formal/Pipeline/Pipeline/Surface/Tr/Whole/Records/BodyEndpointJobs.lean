import Pipeline.Surface.Tr.Whole.Records.BodyEndpointRegistered

/-! F0019, #440. Function resolutions during ordinary body checks
and the first queue drain retain a signature. Model lowering can also
resolve temporal formulas, so treat its writes separately. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.NamedDispatch.HeaderName.Lookup
open _root_.Surface
open _root_.Surface.Check (St M)
open BodyHistory
open BodyExpr.Lexical (Keeps seq)

variable {r s t st : St} {g : Graph} {m : String} {hist : History g m st}
local notation "Tracks" => Keeps (Frame r)

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

theorem Safe.block a b : Tracks (Check.block a b) := by
  exact (step checkDepth).blockAt a b

theorem Safe.stepBlock a b : Tracks (Check.stepBlock a b) := by
  exact (step checkDepth).stepBlockAt a b

theorem Safe.builtinHead a : Tracks (Check.builtinHead a) := by unfold Check.builtinHead; signature_effect

theorem Safe.monoImpl a : Tracks (Check.monoImpl a) := by unfold Check.monoImpl; signature_effect

theorem Safe.fnItems : Tracks (Check.fnItems) := by unfold Check.fnItems; signature_effect

theorem Safe.resultParts a : Tracks (Check.resultParts a) := by unfold Check.resultParts; signature_effect

theorem Safe.resultStmt a b : Tracks (Check.resultStmt a b) := by
  have prev := step checkDepth
  unfold Check.resultStmt; signature_effect

theorem Safe.resultBlock a b : Tracks (Check.resultBlock a b) := by unfold Check.resultBlock; signature_effect

theorem Safe.fnBlock a b : Tracks (Check.fnBlock a b) := by unfold Check.fnBlock; signature_effect

theorem Safe.defineCallable a b c : Tracks (Check.defineCallable a b c) := by
  unfold Check.defineCallable; signature_effect

theorem Safe.defineMono a : Tracks (Check.defineMono a) := by unfold Check.defineMono; signature_effect

theorem Safe.job (j : Job) : Tracks j.check := by
  cases j with
  | ordinary u h => obtain ⟨o,i,f⟩ := h; unfold Job.check; signature_effect
  | instanceOf mb => unfold Job.check; signature_effect

theorem Safe.visit (j : Job) : Tracks (visit j) := by
  unfold BodyHistory.visit
  apply BodyExpr.Lexical.read
  intro _ _
  apply seq (Safe.job j)
  intro _
  signature_effect

theorem Safe.headers u hs : Tracks (headers u hs) := by unfold BodyHistory.headers; signature_effect

theorem Safe.ordinary us : Tracks (ordinary us) := by
  induction us <;> rw [BodyHistory.ordinary] <;> signature_effect

theorem Safe.queue (n : Nat) : Tracks (queue n) := by
  induction n <;> rw [BodyHistory.queue] <;> signature_effect

theorem ordinaryBodies {rs : BodyLimits.RequestRoots st} (p : Phases hist)
    (selected : BodyLimits.roots st = .ok rs) : Frame p.declared p.beforeEarly :=
  Safe.ordinary _ (.refl (declared p selected)) p.calls

theorem beforeModel {rs : BodyLimits.RequestRoots st} (p : Phases hist)
    (selected : BodyLimits.roots st = .ok rs) : Frame p.declared p.defined :=
  Safe.queue _ (ordinaryBodies p selected) p.first

variable {rs : BodyLimits.RequestRoots st}

/-- Split at the two model boundaries. The first cut supplies the
getter table for the late queue, the second transports clean reads. -/
theorem schedule (p : Phases hist) :
    Pass.During p.declared p.defined ∧ Pass.During p.defined p.lowered ∧
    Pass.During p.lowered st := by
  have jobs := hist.completed
  rw [p.visits] at jobs
  obtain ⟨early,late⟩ := List.forall_mem_append.mp jobs
  have first := Pass.queueInterval p.first (List.forall_mem_append.mp early).2
  have last := Pass.queueInterval p.second late
  have middle : Pass.Progress true p.defined p.lowered :=
    (show Pass.Safe (Check.inUnit 0 (Check.lowerModel false)) by checker_effect).progress p.model
  refine ⟨(Pass.direct p.calls).effect.during.trans first.total,middle.during,
    last.total.trans ?_⟩
  rw [← p.finished]
  apply (show ∀ z : St, z = {hist.final with effects := st.effects} →
      Pass.During hist.final z from ?_) _ hist.output
  rintro z rfl
  exact ⟨.same rfl rfl rfl rfl rfl rfl rfl,rfl,.same rfl rfl,.same rfl rfl rfl,
    rfl,.same rfl rfl,.same rfl,.same rfl rfl,.same rfl rfl rfl⟩

theorem gettersBetween (p : Phases hist) (selected : BodyLimits.roots st = .ok rs)
    (before : Pass.During p.declared s) (after : Pass.During s st) : SignedGetters s := by
  have distinct := Pass.unique (BodyLimits.roots_distinctDeclarations selected)
  have nd := after.calls.order.sublist.nodup distinct.order
  have start : Pass.Getters p.declared := by
    have uniq := (Pass.direct p.calls).effect.toEffect.trail.unique ((Pass.logs p).1.unique distinct)
    apply (Pass.setupWithGetters p.setup).1 uniq
    rw [recordingStartOfStable (w := hist) (resolvedInputStability hist)]
    simp [Pass.Getters,BodyEntry.recordingStart]
  intro o name key ty row
  obtain ⟨_,fn⟩ := before.getters.valid nd start row
  exact Signed.fn fn

theorem lateGetters (p : Phases hist) (selected : BodyLimits.roots st = .ok rs) :
    SignedGetters p.lowered := by
  obtain ⟨pre,mid,post⟩ := schedule p
  exact gettersBetween p selected (pre.trans mid) post

open Slots in
/-- Before the visit claiming this owner, every specialized slot
under its key is empty. The schedule spends the key only once. -/
theorem beforeOwner (p : Phases hist) (uniq : Pass.Unique st)
    {v q} (mem : v ∈ hist.visits) (hit : blockAt v = some q) :
    Slots.Vacant (some (q.key,none)) v.before := by
  obtain ⟨front,back,eq⟩ := List.append_of_mem mem
  have chain := sequence p
  have keys := visitKeys p uniq
  rw [eq] at chain
  rw [eq,List.map_append,List.map_cons,List.nodup_append] at keys
  have first : Rest (reserve q.key) p.declared := declarationSlots p q.key 0 ⟨0,0⟩
  refine (chain.cut.1.vacant (key := q.key) ?_ first).vacant
  intro j prior
  have old : j ∈ hist.visits := eq.symm ▸ List.mem_append_left _ prior
  refine ⟨hist.completed _ old,?_⟩
  intro other found live
  have same := ((lines p uniq old).block _ found).1.symm.trans
    ((forcedKey live).trans ((lines p uniq mem).block _ hit).1)
  exact keys.2.2 _ (List.mem_map.mpr ⟨j,prior,rfl⟩) _ (.head _) same

/-- A clean specialized name belongs to the unique visit that
populated the slot. Check its whole job, then carry its signature
through all later visits and model lowering. -/
theorem specializedSignature (p : Phases hist) (selected : BodyLimits.roots st = .ok rs)
    {v q site name} (mem : v ∈ hist.visits) (hit : blockAt v = some q)
    (write : Slots.ResolutionWrite v q site)
    (clean : Pass.Uncontested st (some q.key) site)
    (read : st.monoRes.get? (q.key,site) = some (.fn name)) :
    Signed st name := by
  have uniq := Pass.unique (BodyLimits.roots_distinctDeclarations selected)
  obtain ⟨before,after⟩ := (Pass.intervals p).cut v mem
  have ok := hist.completed v mem
  have ready := gettersBetween p selected before
    (((Pass.Safe.job _).progress (b := true) ok).during.trans after)
  have frame := Safe.job v.job (.start ready) ok
  obtain ⟨_,z,run,post⟩ := callableInterval ok hit
  obtain ⟨_,actual,created⟩ := write.created
  cases (Prod.mk.inj (Except.ok.inj (run.symm.trans actual))).2
  obtain ⟨free,final⟩ := after.resolutions (some q.key) site clean
  have written : v.after.monoRes.get? (q.key,site) = some (.fn name) := by
    obtain ⟨r,seen⟩ := Option.ne_none_iff_exists'.mp
      (show z.monoRes.get? (q.key,site) ≠ none from created)
    have saved := (post.resolutions (some q.key) site free).2 r seen
    exact saved.trans ((final r saved).symm.trans read)
  rcases frame.2.2.2 _ _ written with signed | old
  · exact signed.later after.calls uniq.order
  exact nomatch ((beforeOwner p uniq mem hit).owner site).symm.trans old

theorem lateBodies (p : Phases hist) (selected : BodyLimits.roots st = .ok rs) :
    Frame p.lowered st := by
  have last := Safe.queue _ (.start (lateGetters p selected)) p.second
  rw [← p.finished] at last
  apply (show ∀ z : St, z = {hist.final with effects := st.effects} →
      Frame p.lowered z from ?_) _ hist.output
  rintro z rfl
  exact last

/-- A clean final function name with no signature first appeared
during model lowering. No body visit can supply such a name, even
when a queued job enters an ordinary declaration to check a type. -/
theorem modelWrite {site : Pass.NameSite} {name : String}
    (p : Phases hist) (selected : BodyLimits.roots st = .ok rs)
    (clean : Pass.Uncontested st none site)
    (hit : st.resAt.get? site = some (.fn name))
    (missing : signature (st.callables.get? name) = none) :
    p.defined.resAt.get? site = none ∧
    p.lowered.resAt.get? site = some (.fn name) := by
  have lowered := ((lateBodies p selected).1.1 site name hit).resolve_left
    (fun signed => signed missing)
  refine ⟨?_,lowered⟩
  obtain ⟨_,mid,post⟩ := schedule p
  have later := mid.trans post
  cases old : p.defined.resAt.get? site with
  | none => rfl
  | some value =>
    have keep := (later.resolutions none site clean).2 value old
    have found := old.trans (keep.symm.trans hit)
    have signed := ((beforeModel p selected).sound (declared p selected)).1 site name found
    have nd := (Pass.unique (BodyLimits.roots_distinctDeclarations selected)).order
    exact (signed.later later.calls nd missing).elim

theorem memberAtModel {c : BodyLimits.ScanCx} {rs : BodyLimits.RequestRoots c.st}
    {w : History g m c.st} {key x u adj sp loc}
    (p : Phases w) (selected : BodyLimits.roots c.st = .ok rs)
    (bound : p.declared.boundExprs.get? key = some (x,u,adj))
    (clean : BodyLimits.Failure.resolutionClash (endpoint c key u) sp = false)
    (gap : MissingMember (c := c) p key (x,u,adj) sp loc) :
    loc = sp ∧ p.defined.resAt.get? (u,sp.lo,sp.hi) = none ∧
      ∃ name, p.lowered.resAt.get? (u,sp.lo,sp.hi) = some (.fn name) ∧
        signature (c.st.callables.get? name) = none := by
  obtain ⟨same,_,name,hit,missing⟩ := memberAfter p selected bound clean gap
  have free := declarationClean (c := c) p bound clean
  obtain ⟨empty,written⟩ := modelWrite p selected free hit missing
  exact ⟨same,empty,name,written,missing⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.NamedDispatch.HeaderName.Lookup
