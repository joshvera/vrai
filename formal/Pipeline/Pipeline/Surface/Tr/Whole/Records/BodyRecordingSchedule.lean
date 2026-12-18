import Pipeline.Surface.Tr.Whole.Records.BodyRecordingSupport

/-! F0019, #440. Compose recording intervals over a successful
schedule. Keep both sides of a distinguished visit, including the
pop immediately before an instance and the intervening model pass. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.RecordingFrame
open _root_.Surface
open _root_.Surface.Check (St)
open Slots (Focus Good)

variable {s t z st : St} {xs ys : List Visit} {v : Visit} {g : Graph} {m : String}
  {w : History g m st} {policy : Policy} {ready : St → Prop}

/-- The auxiliary invariant supplies the syntax for subsequent
lookups. Neither the observation nor its value occurs in this predicate. -/
def Carries (policy : Policy) (ready : St → Prop) (s t : St) : Prop :=
  ready s → ready t ∧ CommittedInterval policy s t

theorem Carries.refl (s) : Carries policy ready s s := fun h => ⟨h,.empty⟩

theorem Carries.trans (first : Carries policy ready s t) (next : Carries policy ready t z) :
    Carries policy ready s z := by
  intro start
  obtain ⟨mid,a⟩ := first start
  obtain ⟨last,b⟩ := next mid
  exact ⟨last,.seq a b⟩

/-- Only the gaps have been traversed. A visit itself can be
processed as a whole or opened to reach the selected guard. -/
private inductive Route (policy : Policy) (ready : St → Prop) : St → St → List Visit → Prop where
  | stop {s t : St} (link : Carries policy ready s t) : Route policy ready s t []
  | job {s t : St} {v : Visit} {xs : List Visit} (link : Carries policy ready s v.before)
      (rest : Route policy ready v.after t xs) : Route policy ready s t (v :: xs)

private theorem Route.prepend (pre : Carries policy ready s t) (rest : Route policy ready t z xs) :
    Route policy ready s z xs := by
  cases rest with
  | stop last => exact .stop (pre.trans last)
  | job link more => exact .job (pre.trans link) more

private theorem Route.append (first : Route policy ready s t xs) (rest : Route policy ready t z ys) :
    Route policy ready s z (xs ++ ys) := by
  induction first with
  | stop last => exact rest.prepend last
  | job link _ ih => exact .job link (ih rest)

private theorem Route.cut (visits : Route policy ready s t (xs ++ v :: ys)) :
    Route policy ready s v.before xs ∧ Route policy ready v.after t ys := by
  induction xs generalizing s with
  | nil =>
    cases visits with
    | job link rest => exact ⟨.stop link,rest⟩
  | cons x xs ih =>
    cases visits with
    | job link rest =>
      obtain ⟨front,back⟩ := ih rest
      exact ⟨.job link front,back⟩

private theorem Route.run (path : Route policy ready s t xs)
    (jobs : ∀ j ∈ xs, Carries policy ready j.before j.after) : Carries policy ready s t := by
  induction path with
  | stop link => exact link
  | job link _ ih =>
    obtain ⟨first,next⟩ := List.forall_mem_cons.mp jobs
    exact link.trans (first.trans (ih next))

private theorem headerRoute {u hs} (run : (BodyHistory.headers u hs).run s = .ok (xs,t)) :
    Route policy ready s t xs := by
  unfold BodyHistory.headers at run
  induction hs generalizing s xs with
  | nil => rw [List.mapM_nil] at run; cases run; exact .stop (.refl _)
  | cons h hs ih =>
    rw [List.mapM_cons] at run
    obtain ⟨v,b,one,rest⟩ := bindRun run
    obtain ⟨vs,c,more,last⟩ := bindRun rest
    cases last
    unfold visit at one
    rw [StateT.run_bind,StateT.run_get,pure_bind] at one
    obtain ⟨⟨⟩,z,_,done⟩ := bindRun one
    cases done
    exact .job (.refl _) (ih more)

private theorem directRoute {us} (run : (ordinary us).run s = .ok (xs,t)) :
    Route policy ready s t xs := by
  induction us generalizing s xs with
  | nil => rw [ordinary] at run; cases run; exact .stop (.refl _)
  | cons u us ih =>
    rw [ordinary,StateT.run_bind,Pass.localItems,okBind] at run
    obtain ⟨vs,c,one,h⟩ := bindRun run
    obtain ⟨more,d,rest,last⟩ := bindRun h
    cases last
    exact (headerRoute one).append (ih rest)

private theorem queueRoute {n} (run : (queue n).run s = .ok (xs,t))
    (pop : ∀ (b : St) mb ms, b.pending = mb :: ms →
      Carries policy ready b { b with pending := ms }) :
    Route policy ready s t xs := by
  suffices Route policy ready s t ([] ++ xs) from this
  refine (drain (P := Route policy ready s) (Q := fun _ => True)
    ?_ run (.stop (.refl _)) (by simp)).2
  intro b prev mb ms z head pre _
  exact pre.append (.job (pop b mb ms head) (.stop (.refl _)))

/-- The only transitions between visits are the two drains' pops
and one model lowering. Setup starts at the resolved source. -/
structure Gaps (policy : Policy) (ready : St → Prop) {g : Graph} {m : String} {st : St} {w : History g m st}
    (p : Phases w) : Prop where
  setup : ready p.declared ∧ CommittedInterval policy w.source p.declared
  pop : ∀ (b : St) mb ms, b.pending = mb :: ms → Carries policy ready b { b with pending := ms }
  model : Carries policy ready p.defined p.lowered

variable {p : Phases w}

private theorem Gaps.route (gaps : Gaps policy ready p) :
    Route policy ready p.declared p.drained w.visits := by
  rw [p.visits]
  exact ((directRoute p.calls).append (queueRoute p.first gaps.pop)).append
    ((queueRoute p.second gaps.pop).prepend gaps.model)

/-- The expression observer consumes the entire interval. No
assumption about visits other than those in this history is needed. -/
theorem Gaps.whole (gaps : Gaps policy ready p)
    (jobs : ∀ j ∈ w.visits, Carries policy ready j.before j.after) :
    CommittedInterval policy w.source p.drained :=
  .seq gaps.setup.2 (gaps.route.run jobs gaps.setup.1).2

/-- Split at a particular occurrence. No preservation across the
selected visit itself is assumed, including across an actual write. -/
theorem Gaps.outside (gaps : Gaps policy ready p)
    (order : w.visits = xs ++ v :: ys)
    (jobs : ∀ j ∈ xs ++ ys, Carries policy ready j.before j.after) :
    (ready v.before ∧ CommittedInterval policy w.source v.before) ∧
    (ready v.after → CommittedInterval policy v.after p.drained) := by
  have path := gaps.route
  rw [order] at path
  obtain ⟨front,back⟩ := path.cut
  obtain ⟨left,right⟩ := List.forall_mem_append.mp jobs
  obtain ⟨start,pre⟩ := gaps.setup
  obtain ⟨before,head⟩ := front.run left start
  exact ⟨⟨before,.seq pre head⟩,fun after => (back.run right after).2⟩

/-- The outstanding local step for a scheduled job includes its
owner resolution even when no block is selected. The block premise
is always at the actual mark, never at the surrounding quiet mode. -/
def Jobs (policy : Policy) (ready : St → Prop) (r : Slots.Address)
    {g : Graph} {m : String} {st : St} (w : History g m st) : Prop :=
  ∀ j ∈ w.visits, Completed j →
    (∀ q, blockAt j = some q → Good (⟨r,Slots.localMode j.job q.key⟩ : Focus) q.item.body) →
    Carries policy ready j.before j.after

variable {r : Slots.Address}

/-- The three registry inputs supply the source side of a full
ordinary pass. Setup, model and job effects remain separate from
source support. -/
theorem ordinarySchedule {k : Focus} (owner : k.key.owner = none)
    (sig : Entries k st)
    (registered : ∀ j f, f ∈ (Pass.items st j).map (·.2.2) → Good (k.home j) f.body)
    (direct : ∀ v ∈ w.visits, ∀ q, blockAt v = some q → Slots.generated v.job = false →
      Slots.home v.job = k.key.unit → Slots.Apart k.key.span (Slots.bodySites q.item))
    (pass : AtRegistration k w.source st → Gaps policy ready p)
    (jobs : Jobs policy ready k.key w) :
    CommittedInterval policy w.source p.drained := by
  obtain ⟨setup,bodies⟩ := ordinarySources p owner sig registered direct
  exact (pass setup).whole fun j mem => jobs j mem (w.completed j mem) (bodies j mem)

/-- The source charge of one actual occurrence exhausts the budget.
Every earlier and later job can therefore use the common rule, even
when the protected visit lies between two pops of the same drain. -/
theorem Gaps.around {target : Slots.Target} {rs : BodyLimits.RequestRoots st}
    (gaps : Gaps policy ready p) (jobs : Jobs policy ready r w)
    (selected : BodyLimits.roots st = .ok rs) (addr : Slots.Tracks target st r)
    (mem : v ∈ w.visits) (one : target.charge v.job = 1) :
    (ready v.before ∧ CommittedInterval policy w.source v.before) ∧
    (ready v.after → CommittedInterval policy v.after p.drained) := by
  have uniq := Pass.unique (BodyLimits.roots_distinctDeclarations selected)
  have bound := Slots.bounded (a := target) p (BodyLimits.roots_spanInjective selected) uniq
  obtain ⟨front,back,order⟩ := List.append_of_mem mem
  apply gaps.outside order
  intro j other
  have visited : j ∈ w.visits := by
    rw [order]
    rcases List.mem_append.mp other with earlier | later
    · exact List.mem_append_left _ earlier
    · exact List.mem_append_right _ (.tail _ later)
  apply jobs j visited (w.completed j visited)
  intro q hit
  apply addr.later (Slots.lines p uniq visited) hit
  rw [order] at bound
  change target.total (front ++ ([v] ++ back)) ≤ 1 at bound
  rw [Slots.Target.add,Slots.Target.add,Slots.Target.single,one] at bound
  obtain ⟨l,r,eq⟩ := List.append_of_mem other
  have free : target.total (front ++ back) = 0 := by rw [Slots.Target.add]; omega
  rw [eq] at free
  change target.total (l ++ ([j] ++ r)) = 0 at free
  rw [Slots.Target.add,Slots.Target.add,Slots.Target.single] at free
  omega

/-- Protect either lookup of a direct occurrence, or the keyed lookup
of a generated occurrence. The ordinary fallback of a generated
occurrence needs its own source argument. -/
theorem Gaps.chosen {rs : BodyLimits.RequestRoots st} {q : Block} {name : Option String}
    {sp : Span}
    (gaps : Gaps policy ready p)
    (jobs : Jobs policy ready ⟨Slots.home v.job,name,sp,none,none⟩ w)
    (selected : BodyLimits.roots st = .ok rs)
    (mem : v ∈ w.visits) (hit : blockAt v = some q)
    (cost : Slots.Cost sp (Slots.bodySites q.item) 1)
    (owner : name = none ∨ name = some q.key)
    (indexed : Slots.generated v.job = true → name = some q.key) :
    (ready v.before ∧ CommittedInterval policy w.source v.before) ∧
    (ready v.after → CommittedInterval policy v.after p.drained) := by
  have row := Slots.lines p (Pass.unique (BodyLimits.roots_distinctDeclarations selected)) mem
  exact gaps.around jobs selected (Slots.tracksChosen row hit _ owner indexed none) mem
    (Slots.chosenFacts row hit cost).1

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.RecordingFrame
