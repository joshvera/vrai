import Pipeline.Surface.Tr.Whole.Records.BodyRecordingLoop
import Pipeline.Surface.Tr.Whole.Records.BodySlotSave

/-! F0019, #440. Recording intervals at a scope boundary. A selected
action can change its own slot between entry and exit. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.RecordingFrame
open _root_.Surface
open _root_.Surface.Check (St M)
open Slots (Focus Good Address Mode quiet localMode home)

variable {s t b z st : St} {g : Graph} {m : String} {w : History g m st} {p : Phases w}
  {r : Address} {k : Focus} {policy : Policy} {α : Type} {v : Visit} {q : Block}

theorem Walks.inUnit {u} {f : M α} (ok : Passive policy)
    (inner : Walks policy {k with mode.cur := u} f) :
    Walks policy k (Check.inUnit u f) := by
  intro s x t run h
  obtain ⟨a,call,rfl⟩ := Pass.inUnitEffect run
  have unit : s.cur = k.mode.cur := congrArg Mode.cur h.mode
  have start : Active {k with mode.cur := u} {s with cur := u} := by
    refine ⟨h.sources.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,?_⟩
    change {Mode.ofState s with cur := u} = _
    rw [h.mode]
  obtain ⟨out,walk⟩ := inner call start
  refine ⟨⟨out.sources.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,?_⟩,
    .seq (ok.change (fun c => { c with cur := u }) (fun _ => ⟨rfl,rfl,rfl⟩) s)
      (.seq walk (ok.change (fun c => { c with cur := s.cur }) (fun _ => ⟨rfl,rfl,rfl⟩) a))⟩
  change {Mode.ofState a with cur := s.cur} = _
  rw [out.mode,unit]

theorem Walks.enter (ok : Passive policy) : Walks policy k Check.enter := by
  unfold Check.enter
  apply Walks.edit ok
  · exact fun _ => ⟨rfl,rfl,rfl⟩
  · exact fun _ h => ⟨h.sources.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,h.mode⟩

theorem Walks.leave (ok : Passive policy) : Walks policy k Check.leave := by
  unfold Check.leave
  apply Walks.edit ok
  · exact fun _ => ⟨rfl,rfl,rfl⟩
  · exact fun _ h => ⟨h.sources.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,h.mode⟩

theorem Walks.scope {f : M α} (ok : Passive policy) (inner : Walks policy k f) :
    Walks policy k (Check.scope f) := by
  intro s x t run
  obtain ⟨_,_,first,call,last⟩ := scopeRun run
  exact (Walks.enter ok first).trans ((inner call).trans (Walks.leave ok last))

/-- The run of this very block leaves scope from `z`. The proof of this
boundary depends on the body kind. The surrounding transfer does not. -/
def ExitAt (q : Block) (z : St) : Prop :=
  ∀ {t}, (checkBlock q.sig q.item).run q.start = .ok ((),t) →
    Check.leave.run z = .ok ((),t)

private theorem afterSteps {xs : List SStmt} {tail : SExpr} {pos : Span}
    (action : q.sig.action = true) (body : q.item.body = .mk xs tail pos)
    (enter : Check.enter.run q.start = .ok ((),b))
    (loop : (BodyStmt.steps (checkDepth-1) q.sig.result xs tail).run b = .ok ((),z))
    (run : (checkBlock q.sig q.item).run q.start = .ok ((),t)) :
    Check.leave.run z = .ok ((),t) := by
  simp only [checkBlock,action,↓reduceIte,body] at run
  rw [Check.stepBlock,show checkDepth = (checkDepth-1)+1 from rfl,BodyStmt.stepBlockRun] at run
  obtain ⟨_,_,entered,steps,left⟩ := scopeRun run
  rw [enter] at entered
  cases entered
  rw [loop] at steps
  cases steps
  exact left

/-- Selection pays for the chosen observation before we decide
whether the block writes under that owner. For an ordinary address
the charge must come from a direct job. -/
private theorem Rules.chosenGaps {rs : BodyLimits.RequestRoots st} {site : Span}
    {name : Option String} (rules : Rules policy ⟨home v.job,name,site,none,none⟩)
    (p : Phases w) (selected : BodyLimits.roots st = .ok rs)
    (mem : v ∈ w.visits) (hit : blockAt v = some q)
    (cost : Slots.Cost site (Slots.bodySites q.item) 1)
    (indexed : Slots.generated v.job = true → name = some q.key) :
    Gaps policy (Active (quiet ⟨home v.job,name,site,none,none⟩)) p := by
  have row := Slots.lines p (Pass.unique (BodyLimits.roots_distinctDeclarations selected)) mem
  apply rules.selected p selected rfl
  intro plain
  apply (Slots.chosenFacts row hit cost).2
  apply Bool.eq_false_iff.mpr
  intro gen
  change name = none at plain
  rw [indexed gen] at plain
  contradiction

/-- If the visit records under a different owner, the whole block
is supported, including the selected occurrence at the very same
span. The generated job's ordinary fallback uses Rules.ordinary. -/
theorem Rules.inactive {rs : BodyLimits.RequestRoots st} {site : Span}
    {name : Option String} (rules : Rules policy ⟨home v.job,name,site,none,none⟩)
    (p : Phases w) (selected : BodyLimits.roots st = .ok rs)
    (mem : v ∈ w.visits) (hit : blockAt v = some q)
    (cost : Slots.Cost site (Slots.bodySites q.item) 1)
    (owner : name = none ∨ name = some q.key)
    (indexed : Slots.generated v.job = true → name = some q.key)
    (off : (localMode v.job q.key).owner ≠ name) :
    CommittedInterval policy w.source st := by
  have gaps := rules.chosenGaps p selected mem hit cost indexed
  obtain ⟨start,pre,_,call,post⟩ := gaps.block rules.passive rules.named rules.blocks
    selected mem hit cost rfl owner indexed
  obtain ⟨done,block⟩ := rules.blocks (j := v.job) (q := q) start
    (.inl fun live => (off live.2).elim) call
  exact .seq pre (.seq block (post done))

/-- End the prefix after entry, and start the suffix before leave.
This rule requires no preservation of the observation across the
body. Its input and output are pinned by the checker equations. -/
private theorem Rules.loop {rs : BodyLimits.RequestRoots st} {site : Span}
    {name : Option String}
    (rules : Rules policy r) (p : Phases w)
    (selected : BodyLimits.roots st = .ok rs)
    (mem : v ∈ w.visits) (hit : blockAt v = some q)
    (cost : Slots.Cost site (Slots.bodySites q.item) 1)
    (addr : r = ⟨home v.job,name,site,none,none⟩)
    (owner : name = none ∨ name = some q.key)
    (indexed : Slots.generated v.job = true → name = some q.key)
    (enter : Check.enter.run q.start = .ok ((),b))
    (leave : ExitAt q z) :
    Active ⟨r,localMode v.job q.key⟩ b ∧ CommittedInterval policy w.source b ∧
    (((⟨r,localMode v.job q.key⟩ : Focus).live → Active ⟨r,localMode v.job q.key⟩ z) →
      CommittedInterval policy z st) := by
  subst r
  have gaps := rules.chosenGaps p selected mem hit cost indexed
  obtain ⟨start,pre,finish,call,post⟩ := gaps.block rules.passive rules.named rules.blocks
    selected mem hit cost rfl owner indexed
  have inactive : ¬(⟨⟨home v.job,name,site,none,none⟩,localMode v.job q.key⟩ : Focus).live →
      Active ⟨⟨home v.job,name,site,none,none⟩,localMode v.job q.key⟩ finish := by
    intro off
    exact (rules.blocks (j := v.job) (q := q) start (.inl fun live => (off live).elim) call).1
  have left := leave call
  obtain ⟨inside,first⟩ := Walks.enter rules.passive enter start
  refine ⟨inside,.seq pre first,fun final => ?_⟩
  by_cases live : (⟨⟨home v.job,name,site,none,none⟩,localMode v.job q.key⟩ : Focus).live
  · obtain ⟨done,last⟩ := Walks.leave rules.passive left (final live)
    exact .seq last (post done)
  · have done := inactive live
    cases left
    exact .seq (rules.passive.change
      (fun a => { a with body := {a.body with scopes := a.body.scopes.tail} })
      (fun _ => ⟨rfl,rfl,rfl⟩) z) (post done)

/-- Specialize the scope cut to the checker step loop. -/
theorem Rules.action {rs : BodyLimits.RequestRoots st} {site pos : Span}
    {xs : List SStmt} {tail : SExpr} {name : Option String}
    (rules : Rules policy r) (p : Phases w)
    (selected : BodyLimits.roots st = .ok rs)
    (mem : v ∈ w.visits) (hit : blockAt v = some q)
    (cost : Slots.Cost site (Slots.bodySites q.item) 1)
    (addr : r = ⟨home v.job,name,site,none,none⟩)
    (owner : name = none ∨ name = some q.key)
    (indexed : Slots.generated v.job = true → name = some q.key)
    (action : q.sig.action = true) (body : q.item.body = .mk xs tail pos)
    (enter : Check.enter.run q.start = .ok ((),b))
    (loop : (BodyStmt.steps (checkDepth-1) q.sig.result xs tail).run b = .ok ((),z)) :
    Active ⟨r,localMode v.job q.key⟩ b ∧ CommittedInterval policy w.source b ∧
    (((⟨r,localMode v.job q.key⟩ : Focus).live → Active ⟨r,localMode v.job q.key⟩ z) →
      CommittedInterval policy z st) :=
  rules.loop p selected mem hit cost addr owner indexed enter
    (fun run => afterSteps action body enter loop run)

private theorem activeOfTables (a : Slots.Tables k t) (mode : Mode.ofState t = k.mode) :
    Active k t := by
  refine ⟨⟨a.names,a.consts,a.structs,a.types,?_,?_,a.model,a.specs,
    registeredBodies (key := quiet k.key) a.calls,?_,fun j => (a.files j).2⟩,mode⟩
  · intro name xs hit item mem
    have impl := a.impls name xs hit item mem
    exact ⟨impl.1,fun f member => ⟨(impl.2 f member).1,(impl.2 f member).2.1⟩⟩
  · intro item mem
    have impl := a.builtin item mem
    exact ⟨impl.1,fun f member => ⟨(impl.2 f member).1,(impl.2 f member).2.1⟩⟩
  · intro j x mem
    have ok := (a.files j).1 x mem
    cases x <;> try exact ok
    case impl =>
      have impl := Slots.Good.Item_impl ok
      exact ⟨impl.1,fun f member => ⟨(impl.2 f member).1,(impl.2 f member).2.1⟩⟩

/-- A local slot can supply the source and mode needed by the
recording traversal before the chosen expression is reached. -/
theorem activeOfState (h : Slots.State k t) : Active k t :=
  activeOfTables h.toTables h.mode

/-- Forget the stored type after a successful local slot proof. Only
the signatures of impl methods survive this projection. -/
theorem activeOfSaved {u} (h : Slots.State (Slots.save k u) t) : Active k t :=
  activeOfTables (h.toTables.expect (y := k.key.expected)) h.mode

theorem atBlockOf {i : Nat} (atPos : w.visits[i]? = some v) (hit : blockAt v = some q) :
    At w i q := by
  obtain ⟨_,sig,_,_,found⟩ := checkedAt w atPos
  cases sig with
  | none => rw [hit] at found; contradiction
  | some =>
    obtain ⟨q',visit,_⟩ := found
    have same := visit.position
    rw [atPos,Option.bind_some,hit] at same
    cases same
    exact visit

/-- The committed transfer supplies the slot state at block entry.
Keep it for prefixes that need to resume at a charged expression.
The exit still comes from the very same completed call. -/
theorem loopStates {rs : BodyLimits.RequestRoots st} {i : Nat}
    {e : SExpr} {u : St}
    (p : Phases w) (selected : BodyLimits.roots st = .ok rs)
    (atPos : w.visits[i]? = some v) (hit : blockAt v = some q)
    (cost : Slots.Cost e.sp (Slots.bodySites q.item) 1) (localRun : Slots.Local q e u)
    (enter : Check.enter.run q.start = .ok ((),b))
    (leave : ExitAt q z) :
    let focus := Slots.focus (localMode v.job q.key) e.sp
    Slots.State focus b ∧ b.record = true ∧ Slots.Room e.sp (Slots.bodySites q.item) 1 ∧
      Active focus z := by
  have mem := List.mem_of_getElem? atPos
  have inj := BodyLimits.roots_spanInjective selected
  have uniq := Pass.unique (BodyLimits.roots_distinctDeclarations selected)
  have row := Slots.lines p uniq mem
  have room := Slots.sourceRoom inj row.unit row.source e.sp
  rw [← (row.block _ hit).2.1] at room
  let mode := localMode v.job q.key
  let k := Slots.focus mode e.sp
  have addr (y) : Slots.Tracks (Slots.chosen v q e.sp) st (k.expect y).key := by
    have owner : mode.owner = none ∨ mode.owner = some q.key := by
      unfold mode Mode.owner
      rw [Slots.modeKey]
      split <;> simp
    have a := Slots.tracksChosen (sp := e.sp) row hit _ owner (fun gen => Slots.monoOwner gen) y
    simpa only [k,Slots.focus,Focus.expect,mode,Slots.modeUnit] using a
  obtain ⟨one,spent⟩ := Slots.chosenFacts row hit cost
  have available : k.key.owner = none → 1 ≤ Slots.weight k.key.span (Slots.sourceFns st k.key.unit) := by
    intro off
    have plain : Slots.generated v.job = false := by
      apply Bool.eq_false_iff.mpr
      intro gen
      have bad : k.key.owner = some q.key := (addr none).instanceOwner gen
      rw [off] at bad
      contradiction
    simpa only [k,Slots.focus,mode,Slots.modeUnit] using spent plain
  have result : (Slots.save k u).key.stored st ∧
      Slots.State k b ∧ b.record = true ∧ Slots.Room e.sp (Slots.bodySites q.item) 1 ∧ Active k z := by
    refine Slots.through p inj uniq mem one (addr none) (addr _) rfl available ?_
    intro input
    refine Slots.transfer input (w.completed v mem) (fun _ _ => .free)
      (fun bad => by rw [hit] at bad; contradiction) ?_
    intro q' eq prior t run
    cases Option.some.inj (hit.symm.trans eq)
    have flags := Pass.modesAt (atBlockOf atPos hit)
    rw [recordingStartOfStable (w := w) (resolvedInputStability w)] at flags
    have saved := (localRun mode prior (congrArg Prod.fst flags) room t run).1
    have on : b.record = true := by cases enter; exact congrArg Prod.fst flags
    refine ⟨saved,(Slots.Safe.enter prior enter).1,on,room,?_⟩
    have exit := activeOfSaved (k := k) saved
    have left := leave run
    cases left
    exact ⟨exit.sources.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,exit.mode⟩
  exact result.2

/-- Recover both boundary states for a committed action. -/
theorem actionStates {rs : BodyLimits.RequestRoots st} {pos : Span} {i : Nat}
    {xs : List SStmt} {tail e : SExpr} {u : St}
    (p : Phases w) (selected : BodyLimits.roots st = .ok rs)
    (atPos : w.visits[i]? = some v) (hit : blockAt v = some q)
    (cost : Slots.Cost e.sp (Slots.bodySites q.item) 1) (localRun : Slots.Local q e u)
    (action : q.sig.action = true) (body : q.item.body = .mk xs tail pos)
    (enter : Check.enter.run q.start = .ok ((),b))
    (loop : (BodyStmt.steps (checkDepth-1) q.sig.result xs tail).run b = .ok ((),z)) :
    let focus := Slots.focus (localMode v.job q.key) e.sp
    Slots.State focus b ∧ b.record = true ∧ Slots.Room e.sp (Slots.bodySites q.item) 1 ∧
      Active focus z :=
  loopStates p selected atPos hit cost localRun enter
    (fun run => afterSteps action body enter loop run)

/-- For the one charged occurrence we have a stronger, local type
proof. Use it only on that visit to recover the sources and mode for
the continuation. No equality of the observed slot is needed here. -/
theorem actionExit {rs : BodyLimits.RequestRoots st} {pos : Span} {i : Nat}
    {xs : List SStmt} {tail e : SExpr} {u : St}
    (p : Phases w) (selected : BodyLimits.roots st = .ok rs)
    (atPos : w.visits[i]? = some v) (hit : blockAt v = some q)
    (cost : Slots.Cost e.sp (Slots.bodySites q.item) 1) (localRun : Slots.Local q e u)
    (action : q.sig.action = true) (body : q.item.body = .mk xs tail pos)
    (enter : Check.enter.run q.start = .ok ((),b))
    (loop : (BodyStmt.steps (checkDepth-1) q.sig.result xs tail).run b = .ok ((),z)) :
    Active (Slots.focus (localMode v.job q.key) e.sp) z :=
  (actionStates p selected atPos hit cost localRun action body enter loop).2.2.2

/-- The selected block pays for the active slot via its local type
write. An inactive observation can pass the entire block unchanged. -/
theorem Rules.chargedLoop {rs : BodyLimits.RequestRoots st} {i : Nat}
    {e : SExpr} {u : St} {name : Option String}
    (rules : Rules policy ⟨home v.job,name,e.sp,none,none⟩)
    (p : Phases w) (selected : BodyLimits.roots st = .ok rs)
    (atPos : w.visits[i]? = some v) (hit : blockAt v = some q)
    (cost : Slots.Cost e.sp (Slots.bodySites q.item) 1) (localRun : Slots.Local q e u)
    (owner : name = none ∨ name = some q.key)
    (indexed : Slots.generated v.job = true → name = some q.key)
    (enter : Check.enter.run q.start = .ok ((),b))
    (leave : ExitAt q z) :
    CommittedInterval policy w.source b ∧ CommittedInterval policy z st := by
  obtain ⟨_,pre,post⟩ := rules.loop p selected (List.mem_of_getElem? atPos) hit cost rfl
    owner indexed enter leave
  refine ⟨pre,post ?_⟩
  intro live
  have own : (localMode v.job q.key).owner = name := live.2
  have exit := (loopStates p selected atPos hit cost localRun enter leave).2.2.2
  unfold Slots.focus at exit
  rw [Slots.modeUnit,own] at exit
  exact exit

/-- Split a charged action at its step loop. -/
theorem Rules.charged {rs : BodyLimits.RequestRoots st} {pos : Span} {i : Nat}
    {xs : List SStmt} {tail e : SExpr} {u : St} {name : Option String}
    (rules : Rules policy ⟨home v.job,name,e.sp,none,none⟩)
    (p : Phases w) (selected : BodyLimits.roots st = .ok rs)
    (atPos : w.visits[i]? = some v) (hit : blockAt v = some q)
    (cost : Slots.Cost e.sp (Slots.bodySites q.item) 1) (localRun : Slots.Local q e u)
    (owner : name = none ∨ name = some q.key)
    (indexed : Slots.generated v.job = true → name = some q.key)
    (action : q.sig.action = true) (body : q.item.body = .mk xs tail pos)
    (enter : Check.enter.run q.start = .ok ((),b))
    (loop : (BodyStmt.steps (checkDepth-1) q.sig.result xs tail).run b = .ok ((),z)) :
    CommittedInterval policy w.source b ∧ CommittedInterval policy z st :=
  rules.chargedLoop p selected atPos hit cost localRun owner indexed enter
    (fun run => afterSteps action body enter loop run)

/-- A generated action can share a span with an ordinary observation.
Its fallback uses the ordinary registry inputs, with separation charged
only to direct jobs. Split the schedule even here, so the caller gets
intervals at the two ends of the step loop. -/
theorem Rules.fallback {site pos : Span} {xs : List SStmt} {tail : SExpr}
    (rules : Rules policy ⟨home v.job,none,site,none,none⟩) (p : Phases w)
    (mem : v ∈ w.visits) (hit : blockAt v = some q) (gen : Slots.generated v.job = true)
    (sig : BodyExpr.Registry.SignatureSupport (quiet ⟨home v.job,none,site,none,none⟩) st)
    (registered : ∀ j f, f ∈ (Pass.items st j).map (·.2.2) →
      Good (quiet ⟨home v.job,none,site,none,none⟩ j) f.body)
    (direct : ∀ a ∈ w.visits, ∀ block, blockAt a = some block → Slots.generated a.job = false →
      home a.job = home v.job → Slots.Apart site (Slots.bodySites block.item))
    (action : q.sig.action = true) (body : q.item.body = .mk xs tail pos)
    (enter : Check.enter.run q.start = .ok ((),b))
    (loop : (BodyStmt.steps (checkDepth-1) q.sig.result xs tail).run b = .ok ((),z)) :
    CommittedInterval policy w.source b ∧ CommittedInterval policy z st := by
  let r : Address := ⟨home v.job,none,site,none,none⟩
  obtain ⟨setup,bodies⟩ := ordinarySources (k := quiet r) p rfl (.ofRegistry sig) registered direct
  have gaps := rules.gaps p (.ofRegistry sig) (.ofRegistry p sig) setup
  obtain ⟨xs,ys,order⟩ := List.append_of_mem mem
  have rest : ∀ a ∈ xs ++ ys, Carries policy (Active (quiet r)) a.before a.after := by
    intro a ha
    have listed : a ∈ w.visits := by
      rw [order]
      exact List.mem_append.mpr ((List.mem_append.mp ha).imp_right (List.mem_cons_of_mem _))
    exact visits rules.passive rules.named rules.blocks a listed (w.completed a listed) (bodies a listed)
  obtain ⟨⟨before,pre⟩,post⟩ := gaps.outside order rest
  have owner : OwnerInput policy r v.job := by
    cases job : v.job <;> rw [job] at gen
    · contradiction
    · trivial
  obtain ⟨start,first,t,call,resume⟩ :=
    openVisit rules.passive owner (w.completed v mem) before hit
  have exit := (rules.blocks (q := q) (j := v.job) start (bodies v mem q hit) call).1
  obtain ⟨after,last⟩ := resume exit
  have left := afterSteps action body enter loop call
  cases left
  exact ⟨.seq pre (.seq first (Walks.enter rules.passive enter start).2),
    .seq (rules.passive.change
      (fun a => { a with body := {a.body with scopes := a.body.scopes.tail} })
      (fun _ => ⟨rfl,rfl,rfl⟩) z) (.seq last (.seq (post after) (rules.passive.output p)))⟩

/-- A rejected branch restarts the handler from the original state,
so its temporary recordings never enter the committed interval. -/
theorem Walks.attempt {f : M α} {g : Check.Diag → M α}
    (first : Walks policy k f) (retry : ∀ d, Walks policy k (g d)) :
    Walks policy k (tryCatch f g) := by
  intro b x z run
  change tryCatch (f.run b) (fun d => (g d).run b) = _ at run
  cases h : f.run b with
  | error d => rw [h] at run; exact retry d run
  | ok _ => rw [h] at run; exact first (h.trans run)

private theorem Walks.restore {f : M α} {start : St → St} {reset : St → St → St}
    (ok : Passive policy)
    (setUp : ∀ a, Active k a → Active k (start a))
    (finish : ∀ b a, Active k a → Active k (reset b a))
    (pre : ∀ a, (start a).tyAt = a.tyAt ∧ (start a).wantAt = a.wantAt ∧
      (start a).monoWant = a.monoWant)
    (post : ∀ b a, (reset b a).tyAt = a.tyAt ∧ (reset b a).wantAt = a.wantAt ∧
      (reset b a).monoWant = a.monoWant)
    (inner : Walks policy k f) :
    Walks policy k (do
      let outer ← get
      modify start
      let x ← tryCatch f fun d => do modify (reset outer); throw d
      modify (reset outer)
      return x) := by
  apply Walks.read
  intro b _
  apply Walks.bind (Walks.edit ok pre setUp)
  intro _
  apply Walks.bind (inner.attempt (fun d =>
    (Walks.edit ok (post b) (finish b)).bind fun _ => Walks.failure d))
  intro x
  exact (Walks.edit ok (post b) (finish b)).bind fun _ => Walks.pure x

theorem Walks.withBody {f : M α} {x} (ok : Passive policy) (inner : Walks policy k f) :
    Walks policy k (Check.withBody x f) := by
  unfold Check.withBody
  apply Walks.restore (start := fun a => {a with body := x})
    (reset := fun b a => {a with body := b.body}) ok _ _ _ _ inner
  · exact fun _ h => ⟨h.sources.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,h.mode⟩
  · exact fun _ _ h => ⟨h.sources.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,h.mode⟩
  · exact fun _ => ⟨rfl,rfl,rfl⟩
  · exact fun _ _ => ⟨rfl,rfl,rfl⟩

theorem Walks.withSubst {f : M α} {x} (ok : Passive policy) (inner : Walks policy k f) :
    Walks policy k (Check.withSubst x f) := by
  unfold Check.withSubst
  apply Walks.restore (start := fun a => {a with tySubst := x})
    (reset := fun b a => {a with tySubst := b.tySubst}) ok _ _ _ _ inner
  · exact fun _ h => ⟨h.sources.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,h.mode⟩
  · exact fun _ _ h => ⟨h.sources.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,h.mode⟩
  · exact fun _ => ⟨rfl,rfl,rfl⟩
  · exact fun _ _ => ⟨rfl,rfl,rfl⟩

theorem Walks.withSelfTy {f : M α} {x} (ok : Passive policy) (inner : Walks policy k f) :
    Walks policy k (Check.withSelfTy x f) := by
  unfold Check.withSelfTy
  apply Walks.restore (start := fun a => {a with selfTy? := x})
    (reset := fun b a => {a with selfTy? := b.selfTy?}) ok _ _ _ _ inner
  · exact fun _ h => ⟨h.sources.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,h.mode⟩
  · exact fun _ _ h => ⟨h.sources.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,h.mode⟩
  · exact fun _ => ⟨rfl,rfl,rfl⟩
  · exact fun _ _ => ⟨rfl,rfl,rfl⟩

/-- A declaration may enter from a generated body whose own writes
are keyed. It checks in its home unit with ordinary recording enabled.
Only the surrounding mode is restored on return. -/
theorem Walks.inDeclaration {u sub} {f : M α} (ok : Passive policy)
    (inner : Walks policy (k.home u) f) :
    Walks policy k (Check.inDeclaration u sub f) := by
  intro b x t run h
  simp only [Check.inDeclaration,StateT.run_bind,StateT.run_get,StateT.run_modify,
    pure_bind,StateT.run_pure] at run
  obtain ⟨⟨_,z⟩,good,last⟩ := bindResult run
  cases last
  let reset := fun a : St => { a with within := none, inMono := false, synthetic := false }
  let outer := fun a : St => { a with within := b.within, inMono := b.inMono, synthetic := b.synthetic }
  let localKey := k.home k.mode.cur
  have start : Active localKey (reset b) :=
    ⟨h.sources.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,by
      change Mode.mk b.cur none false false = _
      rw [show b.cur = k.mode.cur from congrArg Mode.cur h.mode]; rfl⟩
  have decl := Walks.inUnit (k := localKey) (u := u) ok
    (Walks.withSubst (x := sub) ok (Walks.withSelfTy (x := none) ok
      (Walks.withBody (x := Check.freshBody .fn) ok inner)))
  obtain ⟨out,walk⟩ := decl (Pass.uncatch good (fun _ => ⟨_,rfl⟩)) start
  refine ⟨⟨out.sources.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,?_⟩,
    .seq (ok.change reset (fun _ => ⟨rfl,rfl,rfl⟩) b)
      (.seq walk (ok.change outer (fun _ => ⟨rfl,rfl,rfl⟩) z))⟩
  change {Mode.ofState b with cur := z.cur} = _
  rw [h.mode,show z.cur = k.mode.cur from congrArg Mode.cur out.mode]

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.RecordingFrame
