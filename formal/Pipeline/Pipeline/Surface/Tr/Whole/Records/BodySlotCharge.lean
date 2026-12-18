import Pipeline.Surface.Tr.Whole.Records.BodySlotOrder

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Slots
open _root_.Surface
open BodyLimits.Occurrence

open _root_.Surface.Check (St M)
variable {s t z st : St} {g : Graph} {m : String} {w : History g m st}
  {xs ys : List Visit} {v : Visit} {q : Block} {sp : Span}

/-- Ordinary declarations compete by unit and span. Instances compete
by registration key, even if they check the same source declaration. -/
structure Target where
  unit : Nat
  key : String
  span : Span
  queued : Bool

variable {a : Target}

noncomputable def Target.charge (a : Target) : Job → Nat
  | .ordinary u h => if a.queued = false ∧ u = a.unit then point a.span h.2.2 else 0
  | .instanceOf mb => if a.queued = true ∧ mb.key = a.key then 1 else 0

noncomputable def Target.total (a : Target) (xs : List Visit) : Nat :=
  ((xs.map Visit.job).map a.charge).sum

@[simp] theorem Target.nil : a.total [] = 0 := rfl
@[simp] theorem Target.single : a.total [v] = a.charge v.job := by simp [total]
@[simp] theorem Target.add : a.total (xs ++ ys) = a.total xs + a.total ys := by
  simp [total]

private theorem oneUnit (u : Nat) (hs : List Header) :
    ((hs.map (fun h => Job.ordinary u h)).map a.charge).sum =
      if a.queued = false ∧ u = a.unit then weight a.span (hs.map (·.2.2)) else 0 := by
  induction hs with
  | nil => simp
  | cons h hs ih =>
    simp only [List.map_cons,List.sum_cons,ih,Target.charge,weight_cons]
    split <;> simp

private theorem units (s : St) (a : Target) (us : List Nat) (nd : us.Nodup) :
    ((((Pass.slots s us).map fun j => Job.ordinary j.1 j.2).map a.charge).sum) =
    if a.queued = false ∧ a.unit ∈ us then
      weight a.span ((Pass.items s a.unit).map (·.2.2)) else 0 := by
  induction us with
  | nil => simp [Pass.slots]
  | cons u us ih =>
    obtain ⟨miss,nd⟩ := List.nodup_cons.mp nd
    rw [Pass.slots,List.flatMap_cons,List.map_append,List.map_append,List.sum_append]
    have h := ih nd
    unfold Pass.slots at h
    rw [h]
    have one := oneUnit (a := a) u (Pass.items s u)
    simp only [List.map_map,Function.comp_def] at one ⊢
    rw [one]
    by_cases same : u = a.unit
    · subst u; simp [miss]
    · simp [same,Ne.symm same]

theorem directTotal (p : Phases w) :
    a.total p.direct = if a.queued = false ∧ a.unit < st.units.size then
      weight a.span ((Pass.items st a.unit).map (·.2.2)) else 0 := by
  have h := Pass.direct p.calls
  have env := h.effect.toEffect.env.trans (Pass.logs p).1.env
  rw [Target.total,h.jobs,units _ _ _ List.nodup_range]
  simp only [List.mem_range,env.units,env.itemsEq]

theorem queueTotal (p : Phases w) :
    a.total (p.early ++ p.late) =
      if a.queued then ((p.early ++ p.late).map (keyOf st)).count a.key else 0 := by
  suffices ∀ vs : List Visit, (∀ v ∈ vs, generated v.job = true) →
      a.total vs = if a.queued then (vs.map (keyOf st)).count a.key else 0 from
    this _ (fun v hv => ((queueOrder p).methods v hv).1)
  intro vs methods
  induction vs with
  | nil => simp
  | cons v vs ih =>
    have head := methods v (.head _)
    have rest := ih (fun v hv => methods v (.tail _ hv))
    change a.total ([v] ++ vs) = _
    rw [Target.add,Target.single,rest,List.map_cons,List.count_cons]
    obtain ⟨j,b,c⟩ := v
    cases j with
    | ordinary => contradiction
    | instanceOf mb =>
      cases q : a.queued <;> simp [keyOf,label,Target.charge,q,Nat.add_comm]

theorem bounded (p : Phases w) (inj : BodyLimits.SpanInjective st)
    (uniq : Pass.Unique st) : a.total w.visits ≤ 1 := by
  rw [p.visits,List.append_assoc,Target.add,directTotal p,queueTotal p]
  cases h : a.queued
  · simp only [true_and,Bool.false_eq_true,↓reduceIte,Nat.add_zero]
    split
    · exact Nat.le_trans (lighter (fromFile st a.unit)) (sourceWeight inj (by assumption))
    · decide
  · have rev : st.callableOrder.reverse.Nodup := by
      apply List.pairwise_reverse.mpr
      exact uniq.order.imp (fun h => Ne.symm h)
    have nd := (logPrefix p).nodup rev
    simp only [Bool.true_eq_false,false_and,↓reduceIte,Nat.zero_add,nd.count]
    split <;> decide


def localMode (j : Job) (key : String) : Mode :=
  match j with
  | .ordinary u (o,_,f) => ⟨u,some key,false,Check.lawCopy o f⟩
  | .instanceOf mb => ⟨mb.unit,some key,true,Check.lawCopy none mb.item⟩

@[simp] theorem modeUnit (j key) : (localMode j key).cur = home j := by cases j <;> rfl
@[simp] theorem modeKey (j key) : (localMode j key).within = some key := by cases j <;> rfl
@[simp] theorem modeGen (j key) : (localMode j key).instance_ = generated j := by cases j <;> rfl

theorem forcedKey {j key o} (h : (localMode j key).owner = some o) : key = o := by
  rw [Mode.owner,modeKey] at h
  split at h <;> first | exact Option.some.inj h | contradiction

theorem monoOwner {j key} (gen : generated j = true) :
    (localMode j key).owner = some key := by simp [Mode.owner,gen]

/-- No committed callable can enter specialized recording under
the key of an ordinary block, even at a different source span. -/
theorem ordinaryExcludes {v' : Visit} {q' : Block} (p : Phases w) (uniq : Pass.Unique st)
    (mem : v ∈ w.visits) (hit : blockAt v = some q)
    (plain : (localMode v.job q.key).owner = none)
    (other : v' ∈ w.visits) (body : blockAt v' = some q') :
    (localMode v'.job q'.key).owner ≠ some q.key := by
  intro active
  have key := forcedKey active
  have first := ((lines p uniq mem).block _ hit).1
  have second := ((lines p uniq other).block _ body).1
  have eq := sameVisit p uniq other mem (second.symm.trans (key.trans first))
  subst v'
  rw [key,plain] at active
  contradiction

def chosen (v : Visit) (q : Block) (sp : Span) : Target :=
  ⟨home v.job,q.key,sp,generated v.job⟩

structure Tracks (a : Target) (st : St) (r : Address) : Prop where
  unit : r.unit = a.unit
  span : r.span = a.span
  owner : r.owner = none ∨ r.owner = some a.key
  instanceOwner : a.queued = true → r.owner = some a.key
  unreserved : r.reserved = none
  category : a.queued = true ↔ a.key ∈ st.callableOrder

variable {r : Address}

theorem Tracks.later (addr : Tracks a st r) (row : Line st v)
    (hit : blockAt v = some q) (free : a.charge v.job = 0) :
    Good (⟨r,localMode v.job q.key⟩ : Focus) q.item.body := by
  obtain ⟨name,item,regular⟩ := row.block _ hit
  left
  rintro ⟨cur,own⟩
  change (localMode v.job q.key).owner = r.owner at own
  have u : home v.job = a.unit := by rw [← addr.unit,← modeUnit v.job q.key]; exact cur
  have same : generated v.job = true ↔ a.queued = true := by
    have eq : r.owner = some a.key → q.key = a.key :=
      fun named => forcedKey (own.trans named)
    constructor
    · intro g
      have key := monoOwner (key := q.key) g
      have owner := addr.owner.resolve_left (by rw [← own,key]; simp)
      rw [addr.category,← eq owner,name]
      exact row.category.mp g
    · intro g
      rw [row.category,← name,eq (addr.instanceOwner g)]
      exact addr.category.mp g
  by_cases gen : generated v.job = true
  · have k := forcedKey (own.trans (addr.instanceOwner (same.mp gen)))
    have charge : a.charge v.job = 1 := by
      rw [name] at k
      have active := same.mp gen
      clear same
      unfold keyOf at k
      cases h : v.job <;> rw [h] at gen k <;> try contradiction
      simp [Target.charge,active,label] at k ⊢
      exact k
    omega
  have no := Bool.eq_false_iff.mpr gen
  have ordinary := Bool.eq_false_iff.mpr (mt same.mpr gen)
  have zero : point a.span v.job.item = 0 := by
    cases h : v.job <;> rw [h] at u free no <;> try contradiction
    simp [Target.charge,ordinary,home,Job.item] at u free ⊢
    simpa [u] using free
  have apart : Apart a.span (bodySites v.job.item) := by
    apply Classical.byContradiction
    intro bad
    rw [point,ite_eq_left ⟨regular no,bad⟩] at zero
    contradiction
  rw [item]
  exact ⟨checkDepth-1,by change Apart r.span (bodySites v.job.item); rwa [addr.span]⟩


theorem chosenFacts (row : Line st v) (hit : blockAt v = some q)
    (cost : Cost sp (bodySites q.item) 1) :
    (chosen v q sp).charge v.job = 1 ∧
    (generated v.job = false → 1 ≤ weight sp (sourceFns st (home v.job))) := by
  obtain ⟨name,item,regular⟩ := row.block _ hit
  have pos : generated v.job = false → point sp v.job.item = 1 := by
    intro gen
    have notEmpty : ¬ Apart sp (bodySites v.job.item) := by
      rintro ⟨x,y,walk,len⟩
      rw [item] at cost
      have := cost x y walk
      omega
    rw [point,ite_eq_left ⟨regular gen,notEmpty⟩]
  refine ⟨?_,fun no => (pos no).symm ▸ point_le row.source⟩
  unfold keyOf at name
  cases h : v.job <;> rw [h] at pos name <;>
    simp only [chosen,h,home,Target.charge,generated,label,Job.item] at pos name ⊢ <;>
    simp [pos,name]

theorem tracksChosen (row : Line st v) (hit : blockAt v = some q)
    (m : Option String) (has : m = none ∨ m = some q.key)
    (own : generated v.job = true → m = some q.key) (y : Option Check.Ty) :
    Tracks (chosen v q sp) st ⟨home v.job,m,sp,y,none⟩ := by
  refine ⟨rfl,rfl,has,own,rfl,?_⟩
  change generated v.job = true ↔ q.key ∈ st.callableOrder
  rw [(row.block _ hit).1,row.category]

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Slots
