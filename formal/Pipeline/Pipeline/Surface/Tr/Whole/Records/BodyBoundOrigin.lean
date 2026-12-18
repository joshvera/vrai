import Pipeline.Surface.Tr.Whole.Records.BodyDispatchPath

/-! F0019, #440. Locate a retained endpoint in the committed checker
schedule. A later visit can use a shared key without writing it. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface BodyHistory NamedDispatch.HeaderName
open _root_.Surface.Check (St BoundPayload)

namespace BoundOrigin

variable {s t z st : St} {xs ys : List Visit} {key : String} {value : BoundPayload}
  {g : Graph} {m : String} {w : History g m st}

structure Inserted (key : String) (value : BoundPayload) (s t : St) : Prop where
  absent : s.boundExprs.get? key = none
  present : t.boundExprs.get? key = some value

theorem Inserted.cut (hit : Inserted key value s z) (later : Pass.BoundFrame t z) :
    Inserted key value s t ∨ Inserted key value t z := by
  cases mid : t.boundExprs.get? key with
  | none => exact .inr ⟨mid,hit.present⟩
  | some old =>
    cases Option.some.inj ((later _ _ mid).1.symm.trans hit.present)
    exact .inl ⟨hit.absent,mid⟩

private structure Segment (s t : St) (xs : List Visit) : Prop where
  keep : Pass.BoundFrame s t
  locate : ∀ {k b}, Inserted k b s t → ∃ v ∈ xs, Inserted k b v.before v.after

private theorem Segment.same (values : t.boundExprs = s.boundExprs)
    (names : t.boundNames = s.boundNames) : Segment s t [] := by
  refine ⟨.same values names,?_⟩
  intro k b hit
  cases hit.absent.symm.trans (values ▸ hit.present : s.boundExprs.get? k = some b)

private theorem Segment.job {v : Visit} (done : Completed v) :
    Segment v.before v.after [v] :=
  ⟨((Pass.Safe.job _).progress (b := true) done).bounds,fun h => ⟨v,.head _,h⟩⟩

private theorem Segment.append (l : Segment s t xs) (r : Segment t z ys) :
    Segment s z (xs ++ ys) := by
  refine ⟨l.keep.trans r.keep,?_⟩
  intro k b hit
  rcases hit.cut r.keep with early | late
  · obtain ⟨v,mem,atV⟩ := l.locate early
    exact ⟨v,List.mem_append_left _ mem,atV⟩
  obtain ⟨v,mem,atV⟩ := r.locate late
  exact ⟨v,List.mem_append_right _ mem,atV⟩

private theorem headersRun {u hs} (run : (headers u hs).run s = .ok (xs,t)) :
    Segment s t xs := by
  unfold headers at run
  induction hs generalizing s xs with
  | nil => rw [List.mapM_nil] at run; cases run; exact .same rfl rfl
  | cons hd hs ih =>
    rw [List.mapM_cons] at run
    obtain ⟨_,_,head,rest⟩ := bindRun run
    obtain ⟨_,_,tail,last⟩ := bindRun rest
    cases last
    rw [BodyHistory.visit,StateT.run_bind,StateT.run_get,pure_bind] at head
    obtain ⟨⟨⟩,a,done,exit⟩ := bindRun head
    cases exit
    exact (Segment.job (v := ⟨.ordinary u hd,s,_⟩) done).append (ih tail)

private theorem directRun {us} (run : (ordinary us).run s = .ok (xs,t)) :
    Segment s t xs := by
  induction us generalizing s xs with
  | nil => rw [ordinary] at run; cases run; exact .same rfl rfl
  | cons unit us ih =>
    rw [ordinary,StateT.run_bind,Pass.localItems,okBind] at run
    obtain ⟨_,_,first,more⟩ := bindRun run
    obtain ⟨_,_,rest,last⟩ := bindRun more
    cases last
    exact (headersRun first).append (ih rest)

private theorem queueRun {n} (run : (queue n).run s = .ok (xs,t))
    (done : ∀ v ∈ xs, Completed v) : Segment s t xs := by
  suffices Segment s t ([] ++ xs) from this
  refine (drain (xs := []) (P := Segment s) (Q := Completed) ?_ run (.same rfl rfl) done).2
  intro b prev mb ms a _ before job
  have pop : Segment b {b with pending := ms} [] := .same rfl rfl
  exact before.append (pop.append (Segment.job (v := ⟨.instanceOf mb,_,a⟩) job))

private theorem finish (p : Phases w) : st.boundExprs = p.drained.boundExprs := by
  have kept : BodyExpr.Lexical.Keeps (fun s => Prefix.entries s = Prefix.entries p.drained)
      Check.markRecursion := by
    unfold Check.markRecursion
    prefix_effect
  have same := kept rfl p.finish
  simp only [Prefix.entries,Prod.mk.injEq] at same
  exact (congrArg St.boundExprs w.output).trans same.2.2.2.1

/-- The prefix and suffix are actual checker runs, so even a duplicated
constant key does not let a later row stand in for the writer. -/
def ConstantAt (f : St → String → Check.M Unit) (s t : St) (ks : List String)
    (key : String) (value : BoundPayload) : Prop :=
  ∃ ls k rs a b, ks = ls ++ k :: rs ∧ ConstantRows.Visits f s ls a ∧
    (f a k).run a = .ok ((),b) ∧ ConstantRows.Visits f b rs t ∧ Inserted key value a b

theorem constantAt {f ks} (rows : ConstantRows.Visits f s ks t)
    (safe : ∀ a k, Pass.Safe (f a k)) (hit : Inserted key value s t) :
    ConstantAt f s t ks key value := by
  induction rows with
  | nil => cases hit.absent.symm.trans hit.present
  | @cons s k a rest t one tail ih =>
    rcases hit.cut (tail.progress safe).bounds with here | later
    · exact ⟨[],k,rest,s,a,rfl,.nil,one,tail,here⟩
    obtain ⟨ls,j,rs,b,c,rfl,left,run,right,write⟩ := ih later
    exact ⟨k::ls,j,rs,b,c,rfl,.cons one left,run,right,write⟩

private theorem localExit {v : Visit} (done : Completed v) :
    ∃ t, v.job.definition.run (v.job.localState v.before) = .ok ((),t) ∧
      t.boundExprs = v.after.boundExprs := by
  obtain ⟨j,b,a⟩ := v
  cases j with
  | ordinary u h =>
    obtain ⟨o,i,f⟩ := h
    obtain ⟨z,run,rfl⟩ := Pass.inUnitEffect (i := u) (f := Check.defineCallable o i f)
      (s := b) (t := a) (a := ()) done
    exact ⟨z,run,rfl⟩
  | instanceOf mb =>
    obtain ⟨_,run,rfl⟩ := Pass.inUnitEffect (i := mb.unit)
      (f := Check.withSubst mb.subst (Check.defineMono mb)) (s := b) (t := a) (a := ()) done
    simp only [Check.withSubst,StateT.run_bind,StateT.run_get,StateT.run_modify,pure_bind,
      StateT.run_pure] at run
    obtain ⟨⟨_,z⟩,ok,reset⟩ := bindResult run
    cases reset
    exact ⟨z,Pass.uncatch ok (fun _ => ⟨_,rfl⟩),rfl⟩

private theorem keyState {j : Job} {k} (run : j.key.run s = .ok (k,t)) : t = s := by
  cases j with
  | ordinary u h =>
    obtain ⟨o,i,f⟩ := h
    exact (Prod.mk.inj (Except.ok.inj ((Pass.keyRun s (o,i,f)).symm.trans run))).2.symm
  | instanceOf => cases run; rfl

/-- An ordinary job may first resolve an alias while recovering its
owner. In a specialization the owner is already a type. -/
inductive JobSource (v : Visit) (key : String) (value : BoundPayload) : Prop where
  | owner {u o i f ty y}
      (shape : v.job = .ordinary u (some o,i,f))
      (run : (Check.namedType o).run (v.job.localState v.before) = .ok (ty,y))
      (hit : Inserted key value (v.job.localState v.before) y)
  | body {q : BodyHistory.Block} {d}
      (atBlock : blockAt v = some q)
      (run : (checkBlock q.sig q.item).run q.start = .ok ((),d))
      (hit : Inserted key value q.start d)

private theorem ownerSource {v : Visit} {o}
    (run : v.job.owner.run (v.job.localState v.before) = .ok (o,t))
    (hit : Inserted key value (v.job.localState v.before) t) : JobSource v key value := by
  cases h : v.job with
  | instanceOf =>
    rw [h] at run hit
    cases run
    cases hit.absent.symm.trans hit.present
  | ordinary u header =>
    obtain ⟨opt,i,f⟩ := header
    rw [h] at run hit
    cases opt with
    | none =>
      cases run
      cases hit.absent.symm.trans hit.present
    | some name =>
      simp only [Job.owner,Option.mapM,← bind_pure_comp] at run
      obtain ⟨ty,y,ok,endRun⟩ := bindRun run
      cases endRun
      exact .owner h (by rw [h]; exact ok) (by rw [h]; exact hit)

theorem job {v : Visit} (done : Completed v) (hit : Inserted key value v.before v.after) :
    JobSource v key value := by
  obtain ⟨z,run,same⟩ := localExit done
  have input : (v.job.localState v.before).boundExprs.get? key = none := by
    cases v.job <;> exact hit.absent
  have output : z.boundExprs.get? key = some value := by rw [same]; exact hit.present
  rw [dispatch_eq,dispatch] at run
  obtain ⟨name,b,read,tail⟩ := bindRun run
  cases keyState read
  rw [StateT.run_bind,StateT.run_get,pure_bind] at tail
  dsimp only at tail
  cases hs : signature ((v.job.localState v.before).callables.get? name) with
  | none =>
    rw [hs] at tail
    cases tail
    cases input.symm.trans output
  | some sig =>
    have found : lookup v = .ok (name,some sig,v.job.localState v.before) := by
      rw [lookup,read,okBind]
      simp only [hs]; rfl
    rw [hs] at tail
    unfold call at tail
    obtain ⟨o,y,owner,rest⟩ := bindRun tail
    obtain ⟨args,_,pars,nested⟩ := bindRun rest
    cases parametersUnchanged pars
    let q : BodyHistory.Block :=
      ⟨name,v.job.item,sig,{v.job.mark name y with selfTy? := o,body := args}⟩
    have pos : blockAt v = some q := by
      rw [blockAt,found]
      change (enter v.job name sig _).toOption = _
      simp only [enter,owner,okBind,pars]; rfl
    rw [StateT.run_bind,StateT.run_modify,pure_bind] at nested
    obtain ⟨⟨⟩,_,inside,clear⟩ := bindRun nested
    simp only [Check.withSelfTy,StateT.run_bind,StateT.run_get,StateT.run_modify,
      pure_bind,StateT.run_pure] at inside
    obtain ⟨⟨_,_⟩,called,reset⟩ := bindResult inside
    cases reset
    have body := Pass.uncatch called (fun _ => ⟨_,rfl⟩)
    simp only [Check.withBody,StateT.run_bind,StateT.run_get,StateT.run_modify,
      pure_bind,StateT.run_pure] at body
    obtain ⟨⟨_,d⟩,ok,reset⟩ := bindResult body
    cases reset
    have actual : (checkBlock q.sig q.item).run q.start = .ok ((),d) :=
      Pass.uncatch ok (fun _ => ⟨_,rfl⟩)
    have last : d.boundExprs.get? key = some value := by
      cases j : v.job <;> rw [j] at clear <;> cases clear <;> exact output
    have start : q.start.boundExprs = y.boundExprs := by
      unfold q
      cases v.job <;> rfl
    cases old : y.boundExprs.get? key with
    | none => exact .body pos actual ⟨by rw [start,old],last⟩
    | some prior =>
      have safe : Pass.Safe (checkBlock q.sig q.item) := by unfold checkBlock; checker_effect
      have kept := ((safe.progress (b := true) actual).bounds key prior (by rw [start,old])).1
      cases Option.some.inj (kept.symm.trans last)
      exact ownerSource owner ⟨input,old⟩
/-- Keep the phase boundaries from this history. In particular the
model can enqueue a new specialization which writes only in the late drain. -/
inductive Source (p : Phases w) (key : String) (value : BoundPayload) : Prop where
  | types {a b c s : St}
      (types : Check.declareTypes.run (BodyEntry.recordingStart st) = .ok ((),a))
      (consts : (Check.declareConsts false).run a = .ok ((),b))
      (givens : Check.checkGivens.run b = .ok ((),c))
      (defs : Check.defineTypes.run c = .ok ((),s))
      (clear : Prefix.Clear c) (hit : Inserted key value c s)
  | header {s t : St}
      (front : Index.beforeHeaders.run (BodyEntry.recordingStart st) = .ok ((),s))
      (calls : Check.declareCallables.run s = .ok ((),t))
      (write : Registered s t st key value)
  | constant {a b : St}
      (start : ConstantRows.headers.run (BodyEntry.recordingStart st) = .ok ((),a))
      (run : Check.defineConsts.run a = .ok ([],p.declared))
      (types : ConstantRows.Visits ConstantRows.checkType a a.constOrder b)
      (values : ConstantRows.Visits ConstantRows.checkValue b a.constOrder p.declared)
      (write : ConstantAt ConstantRows.checkType a b a.constOrder key value ∨
        ConstantAt ConstantRows.checkValue b p.declared a.constOrder key value)
  | job {v : Visit} (mem : v ∈ w.visits) (hit : Inserted key value v.before v.after)
      (site : JobSource v key value)
  | model (hit : Inserted key value p.defined p.lowered)

theorem afterSetup (p : Phases w) (hit : Inserted key value p.declared st) :
    Source p key value := by
  have all := w.completed
  rw [p.visits] at all
  obtain ⟨early,late⟩ := List.forall_mem_append.mp all
  have jobs := (directRun p.calls).append (queueRun p.first (List.forall_mem_append.mp early).2)
  obtain ⟨_,model,post⟩ := Lookup.schedule p
  rcases hit.cut post.bounds with before | after
  · rcases before.cut model.bounds with head | during
    · obtain ⟨v,mem,write⟩ := jobs.locate head
      have inside : v ∈ w.visits := by rw [p.visits]; exact List.mem_append_left _ mem
      exact .job inside write (job (w.completed v inside) write)
    exact .model during
  have tail : Inserted key value p.lowered p.drained :=
    ⟨after.absent,by rw [← finish p]; exact after.present⟩
  obtain ⟨v,mem,write⟩ := (queueRun p.second late).locate tail
  have inside : v ∈ w.visits := by rw [p.visits]; exact List.mem_append_right _ mem
  exact .job inside write (job (w.completed v inside) write)

theorem stored {rs : BodyLimits.RequestRoots st} (p : Phases w)
    (selected : BodyLimits.roots st = .ok rs) (hit : st.boundExprs.get? key = some value) :
    Source p key value := by
  obtain ⟨s,t,front,calls,_,cut⟩ := registrationCases p selected hit
  obtain ⟨a,b,c,types,consts,givens,_,_,clear,defs⟩ := Prefix.before front
  rcases cut with early | header | rest
  · exact .types types consts givens defs clear ⟨clear.2.1 _,early⟩
  · exact .header front calls header
  cases old : p.declared.boundExprs.get? key with
  | none => exact afterSetup p ⟨old,hit⟩
  | some prior =>
    cases Option.some.inj (((Pass.intervals p).total.bounds _ _ old).1.symm.trans hit)
    have setup := p.setup
    rw [recordingStartOfStable (w := w) (resolvedInputStability w)] at setup
    unfold declarations at setup
    rw [StateT.run_bind,types,okBind,StateT.run_bind,consts,okBind,
      StateT.run_bind,givens,okBind,StateT.run_bind,defs,okBind,StateT.run_bind,calls,okBind] at setup
    obtain ⟨⟨⟩,_,derived,next⟩ := bindRun setup
    obtain ⟨⟨⟩,x,specs,run⟩ := bindRun next
    have same := (Prefix.after derived specs).2
    simp only [Prefix.entries,Prod.mk.injEq] at same
    have written : Inserted key value x p.declared :=
      ⟨by rw [same.2.2.2.1]; exact rest,old⟩
    obtain ⟨y,tys,vals⟩ := ConstantRows.passes run
    have start : ConstantRows.headers.run (BodyEntry.recordingStart st) = .ok ((),x) := by
      unfold ConstantRows.headers
      rw [StateT.run_bind,types,okBind,StateT.run_bind,consts,okBind,
        StateT.run_bind,givens,okBind,StateT.run_bind,defs,okBind,StateT.run_bind,calls,okBind,
        StateT.run_bind,derived,okBind]
      exact specs
    refine .constant start run tys vals ?_
    rcases written.cut (vals.progress ConstantRows.valueSafe).bounds with ty | val
    · exact .inl (constantAt tys ConstantRows.typeSafe ty)
    exact .inr (constantAt vals ConstantRows.valueSafe val)

private theorem assigned {k} (run : (ConstantRows.checkValue s k).run s = .ok ((),t))
    (hit : Inserted key value s t) :
    ∃ row x, s.consts.get? k = some row ∧ row.value = some x := by
  cases val : (s.consts.get! k).value with
  | none =>
    simp only [ConstantRows.checkValue,val] at run
    cases run
    cases hit.absent.symm.trans hit.present
  | some x =>
    rw [Std.HashMap.get!_eq_getElem!,Std.HashMap.getElem!_eq_get!_getElem?,
      ← Std.HashMap.get?_eq_getElem?] at val
    cases row : s.consts.get? k with
    | none => rw [row] at val; contradiction
    | some d => rw [row] at val; exact ⟨d,x,rfl,val⟩

/-- The writer in an assignment is a committed expression check in
the assignment unit. Recover its actual item even for a model setting
or a given imported through a different unit. -/
theorem assignment {a b : St} (p : Phases w)
    (start : ConstantRows.headers.run (BodyEntry.recordingStart st) = .ok ((),a))
    (types : ConstantRows.Visits ConstantRows.checkType a a.constOrder b)
    (write : ConstantAt ConstantRows.checkValue b p.declared a.constOrder key value) :
    ∃ k row x, st.consts.get? k = some row ∧ row.value = some x ∧
      row.valueUnit < st.units.size ∧
      (∃ i ∈ st.units[row.valueUnit]!.file.items,
        ConstantRows.Assignment st.units[row.valueUnit]!.pre x i k) ∧
      ∃ v : ConstantRows.Visit st p.declared k row x,
        Inserted key value (ConstantRows.entering v.before row) v.after := by
  obtain ⟨ls,k,rs,y,z,order,left,run,right,hit⟩ := write
  obtain ⟨row,x,found,val⟩ := assigned run hit
  obtain ⟨v,d,inside,rfl⟩ := ConstantRows.expression found val run
  have final : st.consts.get? k = some row := by
    rw [(Pass.intervals p).total.constants,(right.progress ConstantRows.valueSafe).constants]
    have expr := ((Pass.step checkDepth).exprAt _ _).progress (b := true) inside
    change d.consts.get? k = some row
    rw [expr.constants]
    exact found
  obtain ⟨lt,item⟩ := ConstantRows.assignmentItem p final val
  exact ⟨k,row,x,final,val,lt,item,
    ⟨a,b,y,d,ls,rs,v,start,order,types,left,found,inside,right⟩,hit.absent,hit.present⟩

/-- A key still absent after model lowering can only be introduced
by the body of a specialization in the second queue. -/
theorem late (p : Phases w) (hit : Inserted key value p.lowered st) :
    ∃ v ∈ p.late, ∃ (q : BodyHistory.Block) (d : St), blockAt v = some q ∧
      (checkBlock q.sig q.item).run q.start = .ok ((),d) ∧ Inserted key value q.start d := by
  have all := w.completed
  rw [p.visits] at all
  have done := (List.forall_mem_append.mp all).2
  have tail : Inserted key value p.lowered p.drained :=
    ⟨hit.absent,by rw [← finish p]; exact hit.present⟩
  obtain ⟨v,mem,write⟩ := (queueRun p.second done).locate tail
  cases job (done v mem) write with
  | owner shape =>
    have gen := ((Slots.queueOrder p).methods v (List.mem_append_right _ mem)).1
    rw [shape] at gen
    contradiction
  | body pos run inside => exact ⟨v,mem,_,_,pos,run,inside⟩

end BoundOrigin

open BodyHistory.Slots

/-- At a residual diagnostic, pair the model's resolution write with
the first insertion of the endpoint whose syntax spends that name.
The two witnesses use the same history and full occurrence span. -/
theorem BoundDispatch.source {g m st err} {rs : BodyLimits.RequestRoots st}
    (miss : BoundDispatch g m st err) (selected : BodyLimits.roots st = .ok rs) :
    ∃ (w : History g m st) (p : Phases w), ∃ key e adj,
      ModelWrite p err ∧ OutsideDispatch w err ∧
      st.boundExprs.get? key = some (e,err.unit,adj) ∧
      BoundOrigin.Source p key (e,err.unit,adj) ∧
      ∀ d, ByRole.Cost err.span (BodyLimits.Occurrence.visit d (.expr e)) 1 .resolution := by
  cases miss with
  | entry p _ write hit _ cost _ _ pending =>
    exact ⟨_,p,_,_,_,write,(pending.excluded p selected).1,hit,BoundOrigin.stored p selected hit,cost⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
