import Pipeline.Surface.Tr.Whole.Records.BodySlotCommitted
import Pipeline.Surface.Tr.Whole.Records.BodyExprWrites

/-! F0019, #440. Carry the last write of an expression through its
committed visit. An inner check can be the last writer even when
expectedV would reject its result. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory BodyHistory.Slots BodyLimits.Occurrence

variable {st u b : St} {g : Graph} {model : String} {w : History g model st}
  {i : Nat} {q : BodyHistory.Block} {e : SExpr} {rs : BodyLimits.RequestRoots st}
  {c : Cx} {d : Nat} {hint : Option Check.Ty} {v : V}

/-- The state at the last write and the checker flag at that point. -/
def Snapshot (k : Focus) (u : St) : Prop := State (save k u) u ∧ u.record = true

/-- Connect either kind of snapshot to the end of its declaration. -/
def SavedInBlock (q : BodyHistory.Block) (e : Expr) (u : St) : Prop :=
  ∀ mode, let k := focus mode e.sp
          State k q.start → q.start.record = true →
          Room e.sp (bodySites q.item) 1 →
          ∀ z, (checkBlock q.sig q.item).run q.start = .ok ((),z) →
            State (save k u) z ∧ Snapshot k u

/-- A direct declaration can use keyed recording for a synthetic law.
Its sole source occurrence also pays for the ordinary address. The
declaration itself runs with a different owner from that address. -/
theorem syntheticFallback {v : Visit} {sp : Span}
    (p : Phases w) (inj : BodyLimits.SpanInjective st) (uniq : Pass.Unique st)
    (mem : v ∈ w.visits) (hit : blockAt v = some q) (cost : Cost sp (bodySites q.item) 1)
    (direct : Slots.generated v.job = false)
    (keyed : (localMode v.job q.key).owner = some q.key) :
    st.tyAt.get? (home v.job,sp.lo,sp.hi) = none := by
  have row := lines p uniq mem
  let addr : Address := ⟨home v.job,none,sp,none⟩
  have track : Tracks (chosen v q sp) st addr :=
    tracksChosen row hit _ (.inl rfl) (by simp [direct]) _
  obtain ⟨one,spent⟩ := chosenFacts row hit cost
  have full : addr.stored st ∧ True := by
    refine through p inj uniq mem one track track rfl (fun _ => spent direct) ?_
    intro start
    refine transfer start (w.completed _ mem) (fun _ => ⟨rfl,trivial⟩) ?_
    intro b same before z run
    cases Option.some.inj (same.symm.trans hit)
    have off : Good (⟨addr,localMode v.job q.key⟩ : Focus) q.item.body :=
      .inl fun on => False.elim (Option.some_ne_none _ (keyed.symm.trans on.2))
    have body : Slots.Safe ⟨addr,localMode v.job q.key⟩ (checkBlock q.sig q.item) := by
      unfold checkBlock
      split
      · exact Slots.Safe.stepBlock _ _ off
      · exact seq (Slots.Safe.fnBlock _ _ off) (fun _ _ => ret trivial)
    exact ⟨(body before run).1,trivial⟩
  exact full.1

structure SavedAddress (q : BodyHistory.Block) (e : Expr) (u st : St) : Prop where
  unit : u.cur = q.start.cur
  owner : u.within = some q.key
  active : u.record = true
  fallback : u.inMono = false → (u.inMono || u.synthetic) = true →
    st.tyAt.get? (u.cur,e.sp.lo,e.sp.hi) = none
  mono : (u.inMono || u.synthetic) = true →
    u.monoClash.contains (q.key,u.cur,e.sp.lo,e.sp.hi) = false ∧
    st.monoTy.get? (q.key,u.cur,e.sp.lo,e.sp.hi) =
      u.monoTy.get? (q.key,u.cur,e.sp.lo,e.sp.hi)
  plain : (u.inMono || u.synthetic) = false →
    st.monoTy.get? (q.key,u.cur,e.sp.lo,e.sp.hi) = none ∧
    st.tyAt.get? (u.cur,e.sp.lo,e.sp.hi) = u.tyAt.get? (u.cur,e.sp.lo,e.sp.hi)

/-- Use the selected visit and the single source occurrence to carry the
saved address across later visits. For plain writes, also follow the
absent owner address so lookup cannot shadow the ordinary entry. -/
theorem savedAddress (selected : BodyLimits.roots st = .ok rs)
    (visit : At w i q) (cost : Cost e.sp (bodySites q.item) 1) (localRun : SavedInBlock q e u) :
    SavedAddress q e u st := by
  obtain ⟨v,pos,hit⟩ := Option.bind_eq_some_iff.mp visit.position
  have mem := List.mem_of_getElem? pos
  obtain ⟨p⟩ := phases w
  have inj := BodyLimits.roots_spanInjective selected
  have uniq := Pass.unique (BodyLimits.roots_distinctDeclarations selected)
  have row := lines p uniq mem
  have room := sourceRoom inj row.unit row.source e.sp
  rw [← (row.block _ hit).2.1] at room
  let m := localMode v.job q.key
  let k := focus m e.sp
  have addr (y) : Tracks (chosen v q e.sp) st (k.expect y).key := by
    have a : m.owner = none ∨ m.owner = some q.key := by
      unfold m Mode.owner
      rw [modeKey]
      split <;> simp
    have h := tracksChosen (sp := e.sp) row hit _ a (fun h => monoOwner h) y
    simpa only [k,focus,Focus.expect,m,modeUnit] using h
  obtain ⟨one,spent⟩ := chosenFacts row hit cost
  have available : k.key.owner = none → 1 ≤ weight k.key.span (sourceFns st k.key.unit) := by
    intro off
    have plain : Slots.generated v.job = false := by
      apply Bool.eq_false_iff.mpr
      intro g
      have bad := (addr none).instanceOwner g
      change k.key.owner = some q.key at bad
      rw [off] at bad; contradiction
    simpa only [k,focus,m,modeUnit] using spent plain
  have flags := Pass.modesAt visit
  rw [recordingStartOfStable (w := w) (resolvedInputStability w)] at flags
  have result : (save k u).key.stored st ∧ Snapshot k u ∧ q.start.cur = m.cur := by
    refine through p inj uniq mem one (addr none) (addr _) rfl available ?_
    intro input
    refine transfer input (w.completed v mem) (fun bad => by rw [hit] at bad; contradiction) ?_
    intro b eq prior t run
    cases Option.some.inj (hit.symm.trans eq)
    obtain ⟨last,recorded⟩ := localRun m prior (congrArg Prod.fst flags) room t run
    exact ⟨last,recorded,prior.cur⟩
  obtain ⟨saved,⟨snap,on⟩,eq⟩ := result
  have unit : u.cur = m.cur := snap.cur
  have key : u.within = some q.key := snap.within.trans (modeKey v.job q.key)
  have mode : m.owner = if u.inMono || u.synthetic then some q.key else none := by
    have same : Mode.ofState u = m := snap.mode
    rw [← same,Mode.owner]
    simp only [Mode.ofState,key]
  refine ⟨unit.trans eq.symm,key,on,?_,?_,?_⟩
  · intro direct active
    have gen : Slots.generated v.job = false :=
      (modeGen v.job q.key).symm.trans ((congrArg Mode.instance_ snap.mode.symm).trans direct)
    rw [unit,show m.cur = home v.job from modeUnit _ _]
    exact syntheticFallback p inj uniq mem hit cost gen (show m.owner = some q.key by simp [mode,active])
  · intro active
    have own : m.owner = some q.key := by simp [mode,active]
    have clear := snap.clear q.key own
    simp only [save,focus,Focus.expect,Address.stored,Address.value,k,own] at clear saved
    rw [unit]
    exact ⟨clear,saved.1⟩
  · intro plain
    have off : m.owner = none := by simp [mode,plain]
    have miss := absent p inj uniq mem hit cost off
    simp only [save,focus,Focus.expect,Address.stored,Address.value,k,off] at saved
    rw [unit]
    exact ⟨by simpa [m] using miss,saved⟩


theorem SavedAddress.full (h : SavedAddress q e u st)
    (run : (Check.exprAt d e hint).run b = .ok (v,u)) : Committed q e u st := by
  have active := (((Pass.step d).exprAt e hint).run (b := true) run).record.symm.trans h.active
  exact ⟨h.unit,h.owner,⟨d,hint,b,v,active,run⟩,h.mono,h.plain⟩

/-- When the inner write is last, read it directly. In instance mode
the recorded key must be present to prevent fallback to a plain entry. -/
theorem SavedAddress.inner (h : SavedAddress q e u st)
    (finalState : c.st = st) (unit : c.unit = u.cur) (owner : c.key = q.key)
    (run : (Check.exprInnerAt (d+1) e hint).run b = .ok (v,u)) :
    RetainedSlot c u e.sp := by
  unfold RetainedSlot
  rw [Cx.tyAtRec,finalState,unit,owner]
  refine ⟨fun on => (h.mono on).1,?_⟩
  cases mode : (u.inMono || u.synthetic) with
  | false =>
    obtain ⟨miss,same⟩ := h.plain mode
    simp only [BodyStmt.TypeWrite.slot,mode,Bool.false_eq_true,↓reduceIte,miss,same]
    rfl
  | true =>
    have write := innerSlot run h.active
    rw [ite_eq_left mode] at write
    have present := write q.key h.owner (h.mono mode).1
    simp only [BodyStmt.TypeWrite.slot,mode,↓reduceIte,(h.mono mode).2,present]
    rfl

set_option maxHeartbeats 1200000 in
/-- Capture the intrinsic write without constructing an expectedV run.
The source occurrence is unique, so a live owner slot is empty before
the write and the conflicting-key branch cannot fire. -/
theorem snapshotInner {n : Nat} {m : Mode} (h : State (focus m e.sp) b)
    (active : b.record = true)
    (room : Room e.sp (BodyLimits.Occurrence.visit n (.expr e)) 1)
    (run : (Check.exprInnerAt (d+1) e hint).run b = .ok (v,u)) :
    Snapshot (focus m e.sp) u := by
  refine ⟨?_,(((Pass.step (d+1)).exprInnerAt e hint).run (b := true) run).record.trans active⟩
  obtain ⟨s,body⟩ := innerRun run
  have pre := (insideBody (children room rfl) h body).1
  have fresh (o) (on : (s.inMono || s.synthetic) = true) (key : s.within = some o) :
      s.monoTy.get? (o,s.cur,e.sp.lo,e.sp.hi) = none := by
    have eq : m.owner = some o := by
      have same : Mode.ofState s = m := pre.mode
      rw [← same,Mode.owner]
      simp only [Mode.ofState,on,key,↓reduceIte]
    have stored := pre.stored
    simp only [focus,Address.stored,eq] at stored
    rw [pre.cur]
    exact stored.1
  rw [Check.exprInnerAt,StateT.run_bind,body,okBind] at run
  clear body
  repeat' first
    | simp only [StateT.run_bind,StateT.run_get,StateT.run_set,StateT.run_pure,
        pure_bind,Check.unit] at run
    | split at run
    | cases run
  all_goals first | exact State.capture pre rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl | skip
  all_goals
    have cl := fresh _ (by grind) (by assumption)
    exfalso; grind

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
