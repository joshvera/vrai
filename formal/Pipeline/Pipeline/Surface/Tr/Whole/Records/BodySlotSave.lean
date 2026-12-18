import Pipeline.Surface.Tr.Whole.Records.BodySlotChain

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Slots
open _root_.Surface
open BodyLimits.Occurrence

open _root_.Surface.Check (St M)
variable {s t z st : St} {g : Graph} {m : String} {w : History g m st}
  {xs ys : List Visit} {v : Visit} {q : Block} {sp : Span}

variable {u : St} {i : Nat} {e : Expr} {rs : BodyLimits.RequestRoots st}

/-- Protect only the type at this node. Read it from the selected
post-state itself, leaving the result of literal narrowing intact. -/
def focus (mode : Mode) (sp : Span) : Focus :=
  ⟨⟨mode.cur,mode.owner,sp,none,none⟩,mode⟩

def save (k : Focus) (u : St) : Focus := k.expect (k.key.value u)

/-- The two actual end points of an expression visit. A sibling
probe can stop after intrinsic typing without an expected-value check. -/
def Write (e : Expr) (u : St) : Prop :=
  ∃ d a b v, (b : St).record = true ∧
    ((Check.exprAt d e a).run b = .ok (v,u) ∨ (Check.exprInnerAt d e a).run b = .ok (v,u))

structure Recorded (k : Focus) (e : Expr) (u : St) : Prop where
  atNode : State (save k u) u
  checked : Write e u

def Local (q : Block) (e : Expr) (u : St) : Prop :=
  ∀ mode, let k := focus mode e.sp
          State k q.start → q.start.record = true →
          Room e.sp (bodySites q.item) 1 →
          ∀ z, (checkBlock q.sig q.item).run q.start = .ok ((),z) →
            State (save k u) z ∧ Recorded k e u

theorem absent (p : Phases w) (inj : BodyLimits.SpanInjective st) (uniq : Pass.Unique st)
    (mem : v ∈ w.visits) (hit : blockAt v = some q) (cost : Cost sp (bodySites q.item) 1)
    (ordinary : (localMode v.job q.key).owner = none) :
    st.monoTy.get? (q.key,home v.job,sp.lo,sp.hi) = none := by
  have row := lines p uniq mem
  let addr : Address := ⟨home v.job,some q.key,sp,none,none⟩
  have track : Tracks (chosen v q sp) st addr :=
    tracksChosen row hit _ (.inr rfl) (fun _ => rfl) _
  have full : addr.stored st ∧ True := by
    refine through p inj uniq mem (chosenFacts row hit cost).1 track track rfl (by simp [addr]) ?_
    intro start
    refine transfer start (w.completed _ mem) (fun _ _ => .free) (fun _ => ⟨rfl,trivial⟩) ?_
    intro b same before z run
    cases Option.some.inj (same.symm.trans hit)
    have off : Good (⟨addr,localMode v.job q.key⟩ : Focus) q.item.body :=
      .inl fun on => by
        have bad : (localMode v.job q.key).owner = some q.key := on.2
        rw [ordinary] at bad
        contradiction
    have quiet : Safe (ρ := .expression) ⟨addr,localMode v.job q.key⟩ (checkBlock q.sig q.item) := by
      unfold checkBlock
      split
      · exact Safe.stepBlock _ _ off
      · exact seq (Safe.fnBlock _ _ off) (fun _ _ => ret trivial)
    exact ⟨(quiet before run).1,trivial⟩
  exact full.1.1

/-- The corresponding final typed location. Ordinary writes also need
the proof that the owner's more specific lookup stayed absent. -/
structure Committed (q : Block) (e : Expr) (u st : St) : Prop where
  unit : u.cur = q.start.cur
  owner : u.within = some q.key
  typed : Write e u
  mono : (u.inMono || u.synthetic) = true →
    u.monoClash.contains (q.key,u.cur,e.sp.lo,e.sp.hi) = false ∧
    st.monoTy.get? (q.key,u.cur,e.sp.lo,e.sp.hi) =
      u.monoTy.get? (q.key,u.cur,e.sp.lo,e.sp.hi)
  plain : (u.inMono || u.synthetic) = false →
    st.monoTy.get? (q.key,u.cur,e.sp.lo,e.sp.hi) = none ∧
    st.tyAt.get? (u.cur,e.sp.lo,e.sp.hi) = u.tyAt.get? (u.cur,e.sp.lo,e.sp.hi)
  noShadow : (u.inMono || u.synthetic) = false →
    ∀ site, st.monoRes.get? (q.key,site) = none

theorem committedWithTables (selected : BodyLimits.roots st = .ok rs)
    (visit : At w i q) (cost : Cost e.sp (bodySites q.item) 1) (localRun : Local q e u) :
    Committed q e u st ∧ ((u.inMono || u.synthetic) = false → Vacant (some (q.key,none)) st) := by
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
    have plain : generated v.job = false := by
      apply Bool.eq_false_iff.mpr
      intro g
      have bad := (addr none).instanceOwner g
      change k.key.owner = some q.key at bad
      rw [off] at bad; contradiction
    simpa only [k,focus,m,modeUnit] using spent plain
  have flags := Pass.modesAt visit
  rw [recordingStartOfStable (w := w) (resolvedInputStability w)] at flags
  have result : (save k u).key.stored st ∧ Recorded k e u ∧ q.start.cur = m.cur := by
    refine through p inj uniq mem one (addr none) (addr _) rfl available ?_
    intro input
    refine transfer input (w.completed v mem) (fun _ _ => .free) (fun bad => by rw [hit] at bad; contradiction) ?_
    intro b eq prior t run
    cases Option.some.inj (hit.symm.trans eq)
    obtain ⟨last,recorded⟩ := localRun m prior (congrArg Prod.fst flags) room t run
    exact ⟨last,recorded,prior.cur⟩
  obtain ⟨saved,⟨snap,checked⟩,eq⟩ := result
  have unit : u.cur = m.cur := snap.cur
  have key : u.within = some q.key := snap.within.trans (modeKey v.job q.key)
  have mode : m.owner = if u.inMono || u.synthetic then some q.key else none := by
    have same : Mode.ofState u = m := snap.mode
    rw [← same,Mode.owner]
    simp only [Mode.ofState,key]
  have tables (plain : (u.inMono || u.synthetic) = false) :=
    ordinaryTables p inj uniq mem hit (show m.owner = none by simp [mode,plain])
  refine ⟨⟨unit.trans eq.symm,key,checked,?_,?_,fun plain => (tables plain).owner⟩,tables⟩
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

theorem committed (selected : BodyLimits.roots st = .ok rs)
    (visit : At w i q) (cost : Cost e.sp (bodySites q.item) 1) (localRun : Local q e u) :
    Committed q e u st := by
  exact (committedWithTables selected visit cost localRun).1

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Slots
