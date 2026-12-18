import Pipeline.Surface.Tr.Whole.Records.BodySites
import Pipeline.Surface.Tr.Whole.Records.BodyVisits

/-! F0019, #440. Relate final callable tables to the actual recording
schedule. A signature can be present while its body is still pending.
Only a successful drain discharges that alternative. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory
open _root_.Surface
open _root_.Surface.Check (M St Pending)

variable {s t : St} {xs ys : List Visit} {m : String} {g : Graph}

/-- Both source arguments and a receiver consume slots in the signature.
The body checker zips two lists, which alone cannot establish this count. -/
structure Declaration (s : St) (k : String) (f : FnItem) (u : Nat) (a : Signature) : Prop where
  item : s.fnDefs.get? k = some (f,u)
  callable : signature (s.callables.get? k) = some a
  kind : f.kind = (if a.action then .action else .fn)
  arity : a.params.length = f.params.length + f.selfParam.toList.length

def Queued (s : St) (mb : Pending) := ∃ a, Declaration s mb.key mb.item mb.unit a

/-- Account for a prefix, including the point just after model lowering. -/
structure Account (s : St) (xs : List Visit) : Prop where
  coverage : ∀ k a, signature (s.callables.get? k) = some a →
    (∃ v ∈ xs, dispatched k v = true) ∨ ∃ mb ∈ s.pending, mb.key = k
  visited : ∀ v ∈ xs, ∀ p, blockAt v = some p → Declaration s p.key p.item p.start.cur p.sig
  pending : ∀ mb ∈ s.pending, Queued s mb

/-- Local effect of an instantiation-capable check. Only the outer
drain removes jobs. The body can enqueue further instances. -/
structure Growth (s t : St) : Prop where
  retain : ∀ {k f u a}, Declaration s k f u a → Declaration t k f u a
  enqueue : ∃ added, t.pending = s.pending ++ added ∧
    (∀ mb ∈ added, Queued t mb) ∧
    ∀ k a, signature (t.callables.get? k) = some a →
      signature (s.callables.get? k) = some a ∨ ∃ mb ∈ added, mb.key = k
  /-- A lookup can precede the visit that pairs it with a declaration. -/
  read : ∀ {k c}, s.callables.get? k = some c → t.callables.get? k = some c

/-- A check which only affects other fields leaves the callable
account unchanged. -/
theorem Growth.unchanged (items : t.fnDefs = s.fnDefs) (calls : t.callables = s.callables)
    (queue : t.pending = s.pending) : Growth s t := by
  constructor
  · intro k f u a d
    exact ⟨by rw [items,d.item],by rw [calls,d.callable],d.kind,d.arity⟩
  · exact ⟨[],by simp [queue],by simp,fun k a sig => .inl (by rwa [calls] at sig)⟩
  · intro k c hit; rwa [calls]

theorem Growth.trans {b : St} (x : Growth s b) (y : Growth b t) : Growth s t := by
  obtain ⟨xs,xq,xsOk,xsAll⟩ := x.enqueue
  obtain ⟨ys,yq,ysOk,ysAll⟩ := y.enqueue
  refine ⟨fun d => y.retain (x.retain d),
    ⟨xs ++ ys,by rw [yq,xq,List.append_assoc],?_,?_⟩,fun hit => y.read (x.read hit)⟩
  · intro mb mem
    rcases List.mem_append.mp mem with old | new
    · obtain ⟨a,d⟩ := xsOk mb old
      exact ⟨a,y.retain d⟩
    · exact ysOk mb new
  · intro k a sig
    rcases ysAll k a sig with prior | ⟨mb,mem,key⟩
    · rcases xsAll k a prior with old | ⟨mb,mem,key⟩
      · exact .inl old
      · exact .inr ⟨mb,List.mem_append_left _ mem,key⟩
    · exact .inr ⟨mb,List.mem_append_right _ mem,key⟩

/-- The paired writes at the end of declareMonoAt and stampImplAt.
Freshness is needed *after* checking the argument and result types. -/
theorem Growth.register {mb : Pending} {c : Check.Callable} {a : Signature}
    (fresh : s.callables.get? mb.key = none)
    (sig : signature (some c) = some a)
    (kind : mb.item.kind = (if a.action then .action else .fn))
    (arity : a.params.length = mb.item.params.length + mb.item.selfParam.toList.length)
    (items : t.fnDefs = s.fnDefs.insert mb.key (mb.item,mb.unit))
    (calls : t.callables = s.callables.insert mb.key c)
    (queue : t.pending = s.pending ++ [mb]) : Growth s t := by
  constructor
  · intro k f u b prior
    have ne : mb.key ≠ k := by
      intro eq
      have hit := prior.callable
      rw [← eq,fresh] at hit; contradiction
    refine ⟨?_,?_,prior.kind,prior.arity⟩
    · rw [items,Std.HashMap.get?_insert,ite_eq_right (by simpa using ne),prior.item]
    · rw [calls,Std.HashMap.get?_insert,ite_eq_right (by simpa using ne),prior.callable]
  · refine ⟨[mb],queue,?_,?_⟩
    · intro job mem
      cases List.mem_singleton.mp mem
      exact ⟨a,by simp [items],by simp [calls,sig],kind,arity⟩
    · intro k b found
      by_cases eq : mb.key = k
      · exact .inr ⟨mb,.head _,eq⟩
      · rw [calls,Std.HashMap.get?_insert,ite_eq_right (by simpa using eq)] at found
        exact .inl found
  · intro k value hit
    have ne : mb.key ≠ k := by
      intro eq
      rw [← eq,fresh] at hit
      contradiction
    rw [calls,Std.HashMap.get?_insert,ite_eq_right (by simpa using ne),hit]

theorem Account.grow (inv : Account s xs) (write : Growth s t) : Account t xs := by
  obtain ⟨added,eq,news,covers⟩ := write.enqueue
  constructor
  · intro k a sig
    rw [eq]
    rcases covers k a sig with old | ⟨mb,member,key⟩
    · rcases inv.coverage k a old with done | ⟨mb,member,key⟩
      · exact .inl done
      · exact .inr ⟨mb,List.mem_append_left _ member,key⟩
    · exact .inr ⟨mb,List.mem_append_right _ member,key⟩
  · exact fun v mem p atV => write.retain (inv.visited v mem p atV)
  · intro mb member
    rw [eq] at member
    rcases List.mem_append.mp member with old | new
    · obtain ⟨a,h⟩ := inv.pending mb old
      exact ⟨a,write.retain h⟩
    · exact news mb new

section ReadOnly
variable {α β : Type}

/-- For queries and loops with only local accumulator updates. -/
private def ReadOnly (f : M α) : Prop :=
  ∀ {s t a}, f.run s = .ok (a,t) → t = s

private theorem pureRead (a : α) : ReadOnly (pure a) := by
  intro s t b h; cases h; rfl

private theorem bindRead {f : M α} {k : α → M β} (x : ReadOnly f)
    (y : ∀ a, ReadOnly (k a)) : ReadOnly (f >>= k) := by
  intro s t b h
  obtain ⟨a,z,hx,hy⟩ := bindRun h
  exact (y a hy).trans (x hx)

private theorem loopRead {xs : List α} {b : β} {f : α → β → M (ForInStep β)}
    (read : ∀ a c, ReadOnly (f a c)) : ReadOnly (forIn xs b f) := by
  induction xs generalizing b with
  | nil => rw [List.forIn_nil]; apply pureRead
  | cons a xs ih =>
    rw [List.forIn_cons]
    apply bindRead (read a b)
    intro next
    cases next
    · apply pureRead
    · apply ih

private theorem getRead : ReadOnly (get : M St) := by
  intro s t b h; cases h; rfl

private theorem paramsRead (f : FnItem) (a : Signature) (o : Option Check.Ty) :
    ReadOnly (parameters f a o) := by
  unfold parameters
  cases f.selfParam.isSome <;> simp only [Bool.false_eq_true,↓reduceIte]
  all_goals
    apply bindRead
    · apply loopRead
      rintro ⟨⟨n,pt,sp⟩,ty⟩ c
      dsimp only
      split
      · intro s t b h; contradiction
      · apply pureRead
    · intro c; apply pureRead

theorem parametersUnchanged {f a o body} (run : (parameters f a o).run s = .ok (body,t)) :
    t = s := paramsRead f a o run

private theorem recursionRead : ReadOnly Check.markRecursion := by
  unfold Check.markRecursion
  apply bindRead getRead
  intro s
  apply bindRead
  · apply loopRead
    rintro ⟨k,c⟩ acc
    cases c <;> try apply pureRead
    dsimp only
    erw [Std.Legacy.Range.forIn_eq_forIn_range']
    apply bindRead
    · apply loopRead
      intro i state
      split
      · apply pureRead
      · split
        · intro s t b h; contradiction
        · split <;> apply pureRead
    · intro acc'
      split
      · apply pureRead
      · intro s t b h; contradiction
  · intro x; apply pureRead

end ReadOnly

private theorem instanceBlock {mb : Pending} {a : Signature} {p : Block}
    (sig : signature (s.callables.get? mb.key) = some a)
    (block : blockAt ⟨.instanceOf mb,s,t⟩ = some p) :
    p.key = mb.key ∧ p.item = mb.item ∧ p.start.cur = mb.unit ∧ p.sig = a := by
  let z := Job.localState s (.instanceOf mb)
  have h : lookup ⟨.instanceOf mb,s,t⟩ = .ok (mb.key,some a,z) := by
    change Except.ok (ε := Check.Diag) (mb.key, signature (s.callables.get? mb.key),z) = _
    rw [sig]
  rw [blockAt,h] at block
  change (enter (.instanceOf mb) mb.key a z).toOption = some p at block
  cases he : enter (.instanceOf mb) mb.key a z with
  | error _ => rw [he] at block; contradiction
  | ok q =>
    rw [he] at block
    cases block
    unfold enter at he
    obtain ⟨⟨_,_⟩,owner,rest⟩ := bindResult he
    cases owner
    obtain ⟨⟨_,_⟩,params,last⟩ := bindResult rest
    cases paramsRead _ _ _ params
    cases last
    exact ⟨rfl,rfl,rfl,rfl⟩

private theorem Declaration.pending {k f u a} (h : Declaration s k f u a)
    {ms : List Pending} : Declaration {s with pending := ms} k f u a :=
  ⟨h.item,h.callable,h.kind,h.arity⟩

/-- Transfer one queued job to the visit list at the actual pop state.
In particular no equation about a final cache can justify this step. -/
theorem Account.pop {mb : Pending} {ms : List Pending}
    (inv : Account s xs) (head : s.pending = mb :: ms) (after : St) :
    Account {s with pending := ms}
      (xs ++ [⟨.instanceOf mb,{s with pending := ms},after⟩]) := by
  obtain ⟨a,decl⟩ := inv.pending mb (by rw [head]; exact .head _)
  let v : Visit := ⟨.instanceOf mb,{s with pending := ms},after⟩
  have hit : dispatched mb.key v = true := by
    have read : lookup v = .ok (mb.key,some a,v.job.localState v.before) := by
      change Except.ok (ε := Check.Diag) (mb.key,signature (s.callables.get? mb.key),_) = _
      rw [decl.callable]
    simp only [dispatched,read,beq_self_eq_true]
  constructor
  · intro k sig found
    rcases inv.coverage k sig found with ⟨o,mem,dispatch⟩ | ⟨job,mem,key⟩
    · exact .inl ⟨o,List.mem_append_left _ mem,dispatch⟩
    · rw [head] at mem
      rcases List.mem_cons.mp mem with rfl | rest
      · exact .inl ⟨v,by simp [v],key ▸ hit⟩
      · exact .inr ⟨job,rest,key⟩
  · intro o mem p ok
    rcases List.mem_append.mp mem with old | last
    · exact (inv.visited o old p ok).pending
    · cases List.mem_singleton.mp last
      obtain ⟨key,item,home,sig⟩ := instanceBlock (s := {s with pending := ms})
        (mb := mb) (t := after) decl.callable ok
      rw [key,item,home,sig]
      exact decl.pending
  · intro job mem
    obtain ⟨sig,h⟩ := inv.pending job (by rw [head]; exact .tail _ mem)
    exact ⟨sig,h.pending⟩

/-- Each queued job starts *after* its removal. New pending jobs created
by the body therefore belong to the recursive call, including nested
instantiations. Zero fuel is an error even for an empty queue. -/
theorem drain {n : Nat} {P : St → List Visit → Prop} {Q : Visit → Prop}
    (step : ∀ {b : St} {prev mb ms z}, b.pending = mb :: ms → P b prev →
      Q ⟨.instanceOf mb,{b with pending := ms},z⟩ →
      P z (prev ++ [⟨.instanceOf mb,{b with pending := ms},z⟩]))
    (run : (queue n).run s = .ok (ys,t)) (inv : P s xs) (writes : ∀ v ∈ ys, Q v) :
    t.pending = [] ∧ P t (xs ++ ys) := by
  induction n generalizing s xs ys with
  | zero => rw [queue] at run; contradiction
  | succ n ih =>
    rw [queue,StateT.run_bind,StateT.run_get,pure_bind] at run
    dsimp only at run
    cases head : s.pending with
    | nil =>
      rw [head] at run
      cases run
      exact ⟨head,by simpa only [List.append_nil] using inv⟩
    | cons mb ms =>
      rw [head] at run
      dsimp only at run
      rw [StateT.run_bind,StateT.run_modify,pure_bind] at run
      obtain ⟨⟨v,u⟩,one,rest⟩ := bindResult run
      obtain ⟨⟨vs,z⟩,more,last⟩ := bindResult rest
      cases last
      change (visit (.instanceOf mb)).run {s with pending := ms} = .ok (v,u) at one
      unfold visit at one
      rw [StateT.run_bind,StateT.run_get,pure_bind] at one
      obtain ⟨⟨⟨⟩,a⟩,_,done⟩ := bindResult one
      cases done
      obtain ⟨first,later⟩ := List.forall_mem_cons.mp writes
      have result := ih more (step head inv first) later
      simpa only [List.append_assoc,List.singleton_append] using result

theorem queueAccount {n : Nat} (run : (queue n).run s = .ok (ys,t))
    (inv : Account s xs) (writes : ∀ v ∈ ys, Growth v.before v.after) :
    t.pending = [] ∧ Account t (xs ++ ys) :=
  drain (Q := fun v => Growth v.before v.after)
    (fun head pre write => (pre.pop head _).grow write) run inv writes

def Stable (s t : St) : Prop := BodyLimits.Cache.source t = BodyLimits.Cache.source s

theorem queueStable {n : Nat} (run : (queue n).run s = .ok (ys,t))
    (writes : ∀ v ∈ ys, Stable v.before v.after) : Stable s t :=
  (drain (xs := []) (P := fun z _ => Stable s z) (Q := fun v => Stable v.before v.after)
    (fun _ pre write => Eq.trans write pre) run rfl writes).2

/-- The history fixes the ordinary pass and both queues, including a
possibly empty first queue followed by model-triggered instantiation. -/
structure Phases {st : St} (w : History g m st) where
  declared : St
  direct : List Visit
  beforeEarly : St
  early : List Visit
  defined : St
  lowered : St
  late : List Visit
  drained : St
  info : Check.ModelInfo
  setup : declarations.run w.source = .ok ([],declared)
  calls : (ordinary (List.range declared.units.size)).run declared = .ok (direct,beforeEarly)
  first : (queue checkDepth).run beforeEarly = .ok (early,defined)
  model : (Check.inUnit 0 (Check.lowerModel false)).run defined = .ok (info,lowered)
  second : (queue checkDepth).run lowered = .ok (late,drained)
  finish : Check.markRecursion.run drained = .ok ((),w.final)
  visits : w.visits = direct ++ early ++ late

theorem phases {st : St} (w : History g m st) : Nonempty (Phases w) := by
  have h := w.trace
  rw [history,w.input,okBind] at h
  unfold schedule at h
  obtain ⟨p⟩ := passes w.run
  rw [StateT.run_bind,p.setup,okBind] at h
  rw [StateT.run_bind,StateT.run_get,pure_bind] at h
  obtain ⟨⟨direct,b⟩,calls,h⟩ := bindResult h
  obtain ⟨⟨early,c⟩,first,h⟩ := bindResult h
  obtain ⟨⟨info,d⟩,model,h⟩ := bindResult h
  obtain ⟨⟨late,e⟩,second,h⟩ := bindResult h
  obtain ⟨⟨⟨⟩,t⟩,finish,h⟩ := bindResult h
  have eq := Prod.mk.inj (Except.ok.inj h)
  rw [eq.2] at finish
  exact ⟨⟨p.declared,direct,b,early,c,d,late,e,info,p.setup,calls,first,model,second,finish,eq.1.symm⟩⟩

section Ordinary

private theorem unitQuery {α} {f : M α} (u : Nat) (read : ReadOnly f) :
    ReadOnly (Check.inUnit u f) := by
  intro s t x h
  unfold Check.inUnit at h
  simp only [StateT.run_bind,StateT.run_get,StateT.run_modify,pure_bind,StateT.run_pure] at h
  obtain ⟨⟨a,z⟩,good,last⟩ := bindResult h
  cases last
  change (tryCatch (f.run {s with cur := u}) _) = .ok (a,z) at good
  cases eq : f.run {s with cur := u} with
  | error _ => rw [eq] at good; contradiction
  | ok pair =>
    obtain ⟨b,y⟩ := pair
    rw [eq] at good
    cases good
    rw [read eq]

private theorem itemsRead : ReadOnly Check.fnItems := by
  unfold Check.fnItems Check.monoImpl Check.builtinHead Check.q Check.unit
  repeat' first
    | apply getRead
    | apply pureRead
    | apply bindRead
    | apply loopRead
    | split
    | intro x

variable {R : St → St → Prop}
  (skip : ∀ a, R a a)
  (compose : ∀ {a b c}, R a b → R b c → R a c)

include skip compose in
private theorem headerFold {hs : List Header} {u : Nat}
    (run : (headers u hs).run s = .ok (xs,t))
    (stable : ∀ v ∈ xs, R v.before v.after) : R s t := by
  unfold headers at run
  induction hs generalizing s xs with
  | nil => rw [List.mapM_nil] at run; cases run; apply skip
  | cons h hs ih =>
    rw [List.mapM_cons] at run
    obtain ⟨v,b,one,rest⟩ := bindRun run
    obtain ⟨vs,c,more,last⟩ := bindRun rest
    cases last
    unfold visit at one
    rw [StateT.run_bind,StateT.run_get,pure_bind] at one
    obtain ⟨⟨⟩,z,_,done⟩ := bindRun one
    cases done
    obtain ⟨first,later⟩ := List.forall_mem_cons.mp stable
    exact compose first (ih more later)

include skip compose in
theorem ordinaryFold {us : List Nat} (run : (ordinary us).run s = .ok (xs,t))
    (stable : ∀ v ∈ xs, R v.before v.after) : R s t := by
  induction us generalizing s xs with
  | nil => rw [ordinary] at run; cases run; apply skip
  | cons u us ih =>
    rw [ordinary] at run
    obtain ⟨hs,b,read,h⟩ := bindRun run
    cases unitQuery u itemsRead read
    obtain ⟨direct,c,one,h⟩ := bindRun h
    obtain ⟨more,d,rest,last⟩ := bindRun h
    cases last
    obtain ⟨first,later⟩ := List.forall_mem_append.mp stable
    exact compose (headerFold skip compose one first) (ih rest later)

end Ordinary

variable {st : St} {w : History g m st}

theorem Phases.finished (p : Phases w) : w.final = p.drained := recursionRead p.finish

/-- After the second drain only the recursion check and effects update
remain. Neither can invalidate a callable or install another one. -/
theorem Phases.finishAccount (p : Phases w) (direct : Account p.declared p.direct)
    (jobs : ∀ v ∈ w.visits, Growth v.before v.after)
    (lower : Growth p.defined p.lowered) :
    w.final.pending = [] ∧ Account w.final w.visits := by
  rw [p.visits] at jobs
  obtain ⟨start,late⟩ := List.forall_mem_append.mp jobs
  obtain ⟨ordinary,early⟩ := List.forall_mem_append.mp start
  have advanced := ordinaryFold (R := Growth) (fun _ => Growth.unchanged rfl rfl rfl)
    Growth.trans p.calls ordinary
  obtain ⟨_,first⟩ := queueAccount p.first (direct.grow advanced) early
  rw [p.visits,recursionRead p.finish]
  exact queueAccount p.second (first.grow lower) late

/-- Coverage needs the *completed* run. Project a concrete position
using the same key lookup as defineCallable or defineMono. -/
theorem coverageOfAccount (done : w.final.pending = []) (all : Account w.final w.visits)
    {k a} (found : signature (st.callables.get? k) = some a) :
    ∃ i p, At w i p ∧ p.key = k := by
  have final : signature (w.final.callables.get? k) = some a := by
    rw [w.output] at found
    exact found
  rcases all.coverage k a final with hit | ⟨mb,member,_⟩
  · obtain ⟨i,p,_,visit,key⟩ := pickRun w hit
    exact ⟨i,p,visit,key⟩
  · rw [done] at member; contradiction

/-- Retain every position, including when a request repeats a key. -/
theorem declarationOfAccount (all : Account w.final w.visits) {i p} (atPos : At w i p) :
    Declaration st p.key p.item p.start.cur p.sig := by
  obtain ⟨v,pos,block⟩ := Option.bind_eq_some_iff.mp atPos.position
  have h := all.visited v (List.mem_of_getElem? pos) p block
  rw [w.output]
  exact ⟨h.item,h.callable,h.kind,h.arity⟩

/-- Stability of the resolved source is independent of selection and
does not require any statement about callable lookup. -/
theorem Phases.stable (p : Phases w)
    (setup : Stable w.source p.declared)
    (jobs : ∀ v ∈ w.visits, Stable v.before v.after)
    (lower : Stable p.defined p.lowered) : Stable w.source w.final := by
  rw [p.visits] at jobs
  obtain ⟨start,late⟩ := List.forall_mem_append.mp jobs
  obtain ⟨direct,early⟩ := List.forall_mem_append.mp start
  rw [recursionRead p.finish]
  unfold Stable at *
  exact (queueStable p.second late).trans <| lower.trans <|
    (queueStable p.first early).trans <| (ordinaryFold (R := Stable) (fun _ => rfl)
      (fun a b => Eq.trans b a) p.calls direct).trans setup

private theorem canonical {s : St} (h : resolve g m = .ok s) :
    s = BodyEntry.recordingStart s := by
  unfold resolve at h
  split at h
  · obtain ⟨_,_,h⟩ := bindResult h
    dsimp only at h
    obtain ⟨_,_,h⟩ := bindResult h
    obtain ⟨⟨_,_⟩,_,h⟩ := bindResult h
    obtain ⟨_,_,h⟩ := bindResult h
    obtain ⟨_,_,h⟩ := bindResult h
    cases h; rfl
  · contradiction

theorem recordingStartOfStable (source : Stable w.source w.final) :
    w.source = BodyEntry.recordingStart st := by
  let fresh := fun x : BodyLimits.Cache.Source =>
    ({ units := x.units, model := x.model, plain := x.plain, record := true } : St)
  have : BodyLimits.Cache.source st = BodyLimits.Cache.source w.source :=
    (congrArg BodyLimits.Cache.source w.output).trans source
  exact (canonical w.input).trans (congrArg fresh this.symm)

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory
