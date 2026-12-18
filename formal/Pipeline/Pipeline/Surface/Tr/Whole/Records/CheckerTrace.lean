import Pipeline.Surface.Tr.Whole.Records.CheckerLower
import Pipeline.Surface.Tr.Whole.Records.CheckerDistinct

/-! Reconstruct ordinary dispatch in source order. Each completed job
ends with a suffix of the final log, even across the two queue drains. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory
open _root_.Surface
open _root_.Surface.Check (St M Diag Ty)
namespace Pass

variable {s t z st : St} {xs ys : List Visit}

structure Trail (s t : St) : Prop where
  env : Env s t
  order : s.callableOrder <:+ t.callableOrder

theorem Effect.trail (e : Effect true s t) : Trail s t := ⟨e.env,e.order⟩

theorem Trail.trans (a : Trail s t) (b : Trail t z) : Trail s z :=
  ⟨a.env.trans b.env,a.order.trans b.order⟩

theorem Trail.unique (a : Trail s t) (d : Unique t) : Unique s := by
  refine ⟨a.order.sublist.nodup d.order,?_⟩
  intro u hu h hh mem
  apply d.separate u (by rwa [a.env.units]) h (by rwa [a.env.itemsEq])
  rw [a.env.keyEq]
  exact a.order.subset mem

abbrev Slot := Nat × Header

def slots (s : St) (us : List Nat) : List Slot :=
  us.flatMap fun u => (items s u).map (u,·)

theorem Env.slotsEq (e : Env s t) (us : List Nat) : slots t us = slots s us := by
  simp only [slots,e.itemsEq]

structure Direct (s t : St) (xs : List Visit) (js : List Slot) : Prop where
  effect : Progress true s t
  steps : ∀ v ∈ xs, Progress true s v.before ∧ Progress true v.after t
  jobs : xs.map Visit.job = js.map (fun j => Job.ordinary j.1 j.2)

private theorem Direct.nil (s : St) : Direct s s [] [] :=
  ⟨.refl _,by simp,rfl⟩

private theorem Direct.append {js ks} (a : Direct s t xs js) (b : Direct t z ys ks) :
    Direct s z (xs ++ ys) (js ++ ks) := by
  refine ⟨a.effect.trans b.effect,?_,by rw [List.map_append,List.map_append,a.jobs,b.jobs]⟩
  intro v hv
  rcases List.mem_append.mp hv with x | y
  · exact ⟨(a.steps v x).1,(a.steps v x).2.trans b.effect⟩
  · exact ⟨a.effect.trans (b.steps v y).1,(b.steps v y).2⟩

private theorem headerJobs {u hs} (run : (headers u hs).run s = .ok (xs,t)) :
    Direct s t xs (hs.map (u,·)) := by
  unfold headers at run
  induction hs generalizing s xs with
  | nil => rw [List.mapM_nil] at run; cases run; exact .nil _
  | cons h hs ih =>
    rw [List.mapM_cons] at run
    obtain ⟨v,b,one,rest⟩ := bindRun run
    obtain ⟨vs,c,more,last⟩ := bindRun rest
    cases last
    unfold visit at one
    rw [StateT.run_bind,StateT.run_get,pure_bind] at one
    obtain ⟨⟨⟩,z,done,last⟩ := bindRun one
    cases last
    have head : Direct s b [⟨.ordinary u h,s,b⟩] [(u,h)] :=
      ⟨(Safe.job _).progress done,by
        intro v hv; cases List.mem_singleton.mp hv; exact ⟨.refl _,.refl _⟩,rfl⟩
    exact head.append (ih more)

theorem direct {us} (run : (ordinary us).run s = .ok (xs,t)) :
    Direct s t xs (slots s us) := by
  induction us generalizing s xs with
  | nil => rw [ordinary] at run; cases run; exact .nil _
  | cons u us ih =>
    rw [ordinary,StateT.run_bind,localItems,okBind] at run
    obtain ⟨vs,c,one,h⟩ := bindRun run
    obtain ⟨more,d,rest,last⟩ := bindRun h
    cases last
    have a := headerJobs one
    have b := ih rest
    rw [a.effect.toEffect.env.slotsEq] at b
    exact a.append b

private structure Segment (s t : St) (xs : List Visit) : Prop where
  trail : Trail s t
  ends : ∀ v ∈ xs, v.after.callableOrder <:+ t.callableOrder

private theorem Segment.append (x : Segment s t xs) (y : Segment t z ys) :
    Segment s z (xs ++ ys) := by
  refine ⟨x.trail.trans y.trail,?_⟩
  intro v hv
  rcases List.mem_append.mp hv with a | b
  · exact (x.ends v a).trans y.trail.order
  · exact y.ends v b

private theorem drained {n} (run : (queue n).run s = .ok (xs,t))
    (writes : ∀ v ∈ xs, Effect true v.before v.after) : Segment s t xs := by
  have init : Segment s s [] := ⟨(Effect.refl _).trail,by simp⟩
  suffices Segment s t ([] ++ xs) from this
  refine (drain (P := Segment s) (Q := fun v => Effect true v.before v.after)
    ?_ run init writes).2
  intro b prev mb ms a head pre write
  have pop : Trail b {b with pending := ms} := ⟨⟨rfl,rfl,rfl⟩,List.suffix_refl _⟩
  exact pre.append ⟨pop.trans write.trail,by
    intro v hv; cases List.mem_singleton.mp hv; exact List.suffix_refl _⟩

variable {g : Graph} {m : String} {w : History g m st}

theorem completed (w : History g m st) (v : Visit) (hv : v ∈ w.visits) :
    Effect true v.before v.after := (Safe.job _).run (w.completed v hv)

theorem model (p : Phases w) : Effect true p.defined p.lowered :=
  (show Safe (Check.inUnit 0 (Check.lowerModel false)) by checker_effect).run p.model

private theorem finish : Safe Check.markRecursion := by
  unfold Check.markRecursion
  checker_effect

theorem logs (p : Phases w) :
    Trail p.beforeEarly st ∧ Trail p.lowered st ∧
    ∀ v ∈ w.visits, v.after.callableOrder <:+ st.callableOrder := by
  have writes := completed w
  rw [p.visits] at writes
  obtain ⟨pre,late⟩ := List.forall_mem_append.mp writes
  have first := drained p.first (List.forall_mem_append.mp pre).2
  have last := drained p.second late
  have endLog : Trail p.drained st := by
    apply (show ∀ x : St, x = { w.final with effects := st.effects } → Trail p.drained x from ?_) st w.output
    rintro x rfl
    have f : Effect true p.drained w.final := finish.run p.finish
    exact ⟨⟨f.input,(f.names rfl).1,(f.names rfl).2⟩,f.order⟩
  have back := last.trail.trans endLog
  have mid := first.trail.trans ((model p).trail.trans back)
  refine ⟨mid,back,?_⟩
  rw [p.visits]
  intro v hv
  rcases List.mem_append.mp hv with a | b
  · rcases List.mem_append.mp a with d | e
    · exact ((direct p.calls).steps v d).2.order.trans mid.order
    · exact (first.ends v e).trans ((model p).order.trans back.order)
  · exact (last.ends v b).trans endLog.order

end Pass
end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory
