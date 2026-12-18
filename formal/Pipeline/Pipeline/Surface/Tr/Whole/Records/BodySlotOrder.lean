import Pipeline.Surface.Tr.Whole.Records.CheckerTables
import Pipeline.Surface.Tr.Whole.Records.BodySlotFile

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Slots
open _root_.Surface
open BodyLimits.Occurrence

open _root_.Surface.Check (St M)
variable {s t z st : St} {g : Graph} {m : String} {w : History g m st}
  {xs ys : List Visit} {v : Visit} {q : Block} {sp : Span}

def home : Job → Nat
  | .ordinary u _ => u
  | .instanceOf mb => mb.unit

def label (s : St) : Job → String
  | .ordinary u h => Pass.key s u h
  | .instanceOf mb => mb.key

def generated : Job → Bool
  | .ordinary .. => false
  | .instanceOf .. => true

def keyOf (st : St) (v : Visit) := label st v.job

/-- The consumed prefix of the registration log spans both drains.
The middle model pass may enqueue additional methods. -/
structure Queue (st s : St) (xs : List Visit) : Prop where
  units : s.units = st.units
  sources : Pass.Located s
  consumed : s.callableOrder.reverse = xs.map (keyOf st) ++ s.pending.map (·.key)
  methods : ∀ v ∈ xs, generated v.job = true ∧
    Pass.HasMethod st.units (home v.job) v.job.item

theorem Queue.after (h : Queue st s xs) (e : Pass.Progress true s t) : Queue st t xs :=
  ⟨(e.tables rfl).units.trans h.units,e.located h.sources,e.ledger _ h.consumed,h.methods⟩

theorem Queue.drain {n} (h : Queue st s xs) (run : (queue n).run s = .ok (ys,t))
    (all : ∀ v ∈ ys, Completed v) : Queue st t (xs ++ ys) := by
  refine (BodyHistory.drain (P := Queue st) (Q := Completed) ?_ run h all).2
  intro b prev mb ms a pop prior done
  have src := prior.sources
  have here := src.2.2 mb (by rw [pop]; exact .head _)
  have cut : Queue st {b with pending := ms} (prev ++ [⟨.instanceOf mb,{b with pending := ms},a⟩]) := by
    refine ⟨prior.units,⟨src.1,src.2.1,fun j mem => src.2.2 j (by rw [pop]; exact .tail _ mem)⟩,
      ?_,List.forall_mem_append.mpr ⟨prior.methods,?_⟩⟩
    · simp only [prior.consumed,pop,List.map_cons,List.map_append,List.append_assoc,
        List.map_nil,List.cons_append,List.nil_append]; rfl
    · intro v mem
      cases List.mem_singleton.mp mem
      rw [← prior.units]
      exact ⟨rfl,here⟩
  exact cut.after ((Pass.Safe.job _).progress done)

theorem queueOrder (p : Phases w) : Queue st p.drained (p.early ++ p.late) := by
  have eq := recordingStartOfStable (w := w) (resolvedInputStability w)
  have init : Queue st w.source [] := by
    rw [eq]
    constructor <;> simp [Pass.Located,BodyEntry.recordingStart]
  have h := Pass.setupWithLedger p.setup
  have first : Queue st p.declared [] :=
    ⟨(congrArg BodyLimits.Cache.Source.units h.2.1).trans init.units,
      h.2.2.2.2.1 init.sources,h.1 _ init.consumed,init.methods⟩
  have all := w.completed
  rw [p.visits] at all
  obtain ⟨pre,late⟩ := List.forall_mem_append.mp all
  have early := (first.after (Pass.direct p.calls).effect).drain p.first (List.forall_mem_append.mp pre).2
  have model : Pass.Progress true p.defined p.lowered :=
    (show Pass.Safe (Check.inUnit 0 (Check.lowerModel false)) by checker_effect).progress p.model
  exact (early.after model).drain p.second late


theorem logPrefix (p : Phases w) :
    List.Sublist ((p.early ++ p.late).map (keyOf st)) st.callableOrder.reverse := by
  have eq : st.callableOrder = p.drained.callableOrder := by
    apply (show ∀ a : St, a = {w.final with effects := st.effects} →
      a.callableOrder = p.drained.callableOrder from ?_) st w.output
    rintro a rfl
    change w.final.callableOrder = _
    rw [p.finished]
  rw [eq,(queueOrder p).consumed]
  exact List.sublist_append_left _ _

structure Line (st : St) (v : Visit) : Prop where
  unit : home v.job < st.units.size
  source : v.job.item ∈ sourceFns st (home v.job)
  category : generated v.job = true ↔ keyOf st v ∈ st.callableOrder
  block : ∀ p, blockAt v = some p → p.key = keyOf st v ∧ p.item = v.job.item ∧
    (generated v.job = false → Pass.formulaClass v.job.item = none)

theorem lineBlock {k sig b} (read : lookup v = .ok (k,sig,b)) (hit : blockAt v = some q) :
    q.key = k ∧ q.item = v.job.item ∧ sig = some q.sig := by
  rw [blockAt,read] at hit
  cases sig with
  | none => contradiction
  | some a =>
    change (enter v.job k a b).toOption = some q at hit
    cases h : enter v.job k a b with
    | error => rw [h] at hit; contradiction
    | ok r =>
      rw [h] at hit; cases hit
      obtain ⟨key,item,_,sig,_⟩ := Pass.entered h
      exact ⟨key,item,congrArg some sig.symm⟩

theorem queuedLine (p : Phases w) (hv : v ∈ p.early ++ p.late) : Line st v := by
  obtain ⟨gen,lt,j,source,method⟩ := (queueOrder p).methods v hv
  have listed := (logPrefix p).subset (List.mem_map_of_mem (f := keyOf st) hv)
  refine ⟨lt,List.mem_flatMap.mpr ⟨.impl j,source,method⟩,iff_of_true gen (List.mem_reverse.mp listed),?_⟩
  intro q hit
  obtain ⟨job,b,t⟩ := v
  cases job with
  | ordinary => contradiction
  | instanceOf mb =>
    let z := Job.localState b (.instanceOf mb)
    have read : lookup ⟨.instanceOf mb,b,t⟩ =
        .ok (mb.key,signature (z.callables.get? mb.key),z) := rfl
    obtain ⟨key,item,_⟩ := lineBlock read hit
    exact ⟨key,item,by intro eq; contradiction⟩


private theorem directBook (p : Phases w) (uniq : Pass.Unique st) :
    Pass.Book p.declared (Pass.slots p.declared (List.range p.declared.units.size)) := by
  have empty : Account w.source [] := by
    rw [recordingStartOfStable (w := w) (resolvedInputStability w)]
    exact Pass.emptyStart _
  exact (Pass.setupRun p.setup).2.2.2.2 empty
    ((Pass.direct p.calls).effect.toEffect.trail.unique ((Pass.logs p).1.unique uniq))

theorem directLine (p : Phases w) (uniq : Pass.Unique st) (hv : v ∈ p.direct) : Line st v := by
  have jobs := Pass.direct p.calls
  have endLog := (Pass.logs p).1
  have after := endLog.unique uniq
  have env := jobs.effect.toEffect.env.trans endLog.env
  have book := directBook p uniq
  have pos := List.mem_map_of_mem (f := Visit.job) hv
  rw [jobs.jobs] at pos
  obtain ⟨⟨u,o,i,f⟩,hj,job⟩ := List.mem_map.mp pos
  have valid := (book.listed _ hj).1
  have ok := env.valid.mpr valid
  have done := w.completed v (by rw [p.visits]; exact List.mem_append_left _ (List.mem_append_left _ hv))
  have prior := (((Pass.Safe.job _).run done).trans (jobs.steps _ hv).2.toEffect).trail.unique after
  have read := Pass.ordinaryLookup (jobs.steps _ hv).1.toEffect prior valid job.symm
  refine ⟨?_,?_,?_,?_⟩
  · rw [← job]; exact List.mem_range.mp ok.1
  · rw [← job]; exact (fromFile st u).subset (List.mem_map_of_mem (f := fun h : Header => h.2.2) ok.2)
  · unfold keyOf
    rw [← job]
    exact iff_of_false (by simp [generated]) (uniq.outside ok)
  · intro q hit
    obtain ⟨name,item,which⟩ := lineBlock read hit
    refine ⟨?_,item,?_⟩
    · rw [keyOf,← job,label,env.keyEq]; exact name
    · intro _
      rw [← job]
      exact book.regular _ hj q.sig which

theorem lines (p : Phases w) (uniq : Pass.Unique st) (hv : v ∈ w.visits) : Line st v := by
  rw [p.visits,List.append_assoc] at hv
  exact (List.mem_append.mp hv).elim (directLine p uniq) (queuedLine p)

/-- A key belongs to a single visit, including synthetic laws and both
queue drains. This separates synthetic copies from ordinary visits. -/
theorem visitKeys (p : Phases w) (uniq : Pass.Unique st) :
    (w.visits.map (keyOf st)).Nodup := by
  rw [p.visits,List.append_assoc,List.map_append,List.nodup_append]
  have jobs := Pass.direct p.calls
  have env := jobs.effect.toEffect.env.trans (Pass.logs p).1.env
  have direct : p.direct.map (keyOf st) =
      (Pass.slots p.declared (List.range p.declared.units.size)).map
        (fun j => Pass.key p.declared j.1 j.2) := by
    change p.direct.map (label st ∘ Visit.job) = _
    rw [← List.map_map,jobs.jobs]
    simp only [List.map_map,Function.comp_def,label,env.keyEq]
  have rev : st.callableOrder.reverse.Nodup :=
    List.pairwise_reverse.mpr (uniq.order.imp fun h => Ne.symm h)
  refine ⟨direct.symm ▸ (directBook p uniq).distinct,(logPrefix p).nodup rev,?_⟩
  intro a ha b hb same
  rw [direct] at ha
  obtain ⟨j,mem,rfl⟩ := List.mem_map.mp ha
  have valid := env.valid.mpr ((directBook p uniq).listed j mem).1
  apply uniq.outside valid
  rw [env.keyEq,same,← List.mem_reverse]
  exact (logPrefix p).subset hb

theorem sameVisit {v' : Visit} (p : Phases w) (uniq : Pass.Unique st)
    (left : v ∈ w.visits) (right : v' ∈ w.visits)
    (eq : keyOf st v = keyOf st v') : v = v' := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp left
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp right
  have hit : (w.visits.map (keyOf st))[i]'(by simpa) =
      (w.visits.map (keyOf st))[j]'(by simpa) := by simpa using eq
  cases (visitKeys p uniq).getElem_inj.mp hit
  rfl

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Slots
