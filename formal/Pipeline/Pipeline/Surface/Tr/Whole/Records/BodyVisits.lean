import Pipeline.Surface.Tr.Whole.Records.BodyHistory

/-! F0019, #440. Invert the two definitions of a callable body. The
signature is read at the visit, before looking up the owner's type.
Resolving that type may write to the state used to enter the block. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory
open _root_.Surface
open _root_.Surface.Check (M St Diag)

variable {s t : St} {α : Type} {x : α}

private theorem catchOk {f : M α} {k : Diag → M α}
    (bad : ∀ d, ∃ e, (k d).run s = .error e)
    (h : (tryCatch f k).run s = .ok (x,t)) : f.run s = .ok (x,t) := by
  change tryCatch (f.run s) (fun d => (k d).run s) = .ok (x,t) at h
  cases eq : f.run s with
  | ok a => rw [eq] at h; exact h
  | error d =>
    obtain ⟨e,err⟩ := bad d
    rw [eq] at h
    change (k d).run s = _ at h
    rw [err] at h; contradiction

theorem scopeRun {f : M α} (h : (Check.scope f).run s = .ok (x,t)) :
    ∃ a b, Check.enter.run s = .ok ((),a) ∧ f.run a = .ok (x,b) ∧
      Check.leave.run b = .ok ((),t) := by
  unfold Check.scope at h
  obtain ⟨_,a,entered,rest⟩ := bindRun h
  obtain ⟨v,b,good,exitRun⟩ := bindRun rest
  obtain ⟨_,z,left,last⟩ := bindRun exitRun
  cases last
  exact ⟨_,_,entered,catchOk (fun d => ⟨_,rfl⟩) good,left⟩

theorem inUnitRun {u} {f : M α} (h : (Check.inUnit u f).run s = .ok (x,t)) :
    ∃ z, f.run {s with cur := u} = .ok (x,z) := by
  unfold Check.inUnit at h
  simp only [StateT.run_bind,StateT.run_get,StateT.run_modify,pure_bind,StateT.run_pure] at h
  obtain ⟨⟨a,z⟩,good,endRun⟩ := bindResult h
  cases endRun
  exact ⟨_,catchOk (fun d => ⟨_,rfl⟩) good⟩

theorem withSubstRun {sub} {f : M α} (h : (Check.withSubst sub f).run s = .ok (x,t)) :
    ∃ z, f.run {s with tySubst := sub} = .ok (x,z) := by
  unfold Check.withSubst at h
  simp only [StateT.run_bind,StateT.run_get,StateT.run_modify,pure_bind,StateT.run_pure] at h
  obtain ⟨⟨a,z⟩,good,endRun⟩ := bindResult h
  cases endRun
  exact ⟨_,catchOk (fun d => ⟨_,rfl⟩) good⟩

theorem withBodyRun {sub} {f : M α} (h : (Check.withBody sub f).run s = .ok (x,t)) :
    ∃ z, f.run {s with body := sub} = .ok (x,z) := by
  unfold Check.withBody at h
  simp only [StateT.run_bind,StateT.run_get,StateT.run_modify,pure_bind,StateT.run_pure] at h
  obtain ⟨⟨a,z⟩,good,endRun⟩ := bindResult h
  cases endRun
  exact ⟨_,catchOk (fun d => ⟨_,rfl⟩) good⟩

theorem withSelfTyRun {sub} {f : M α} (h : (Check.withSelfTy sub f).run s = .ok (x,t)) :
    ∃ z, f.run {s with selfTy? := sub} = .ok (x,z) := by
  unfold Check.withSelfTy at h
  simp only [StateT.run_bind,StateT.run_get,StateT.run_modify,pure_bind,StateT.run_pure] at h
  obtain ⟨⟨a,z⟩,good,endRun⟩ := bindResult h
  cases endRun
  exact ⟨_,catchOk (fun d => ⟨_,rfl⟩) good⟩

def Job.item : Job → FnItem
  | .ordinary _ (_,_,f) => f
  | .instanceOf mb => mb.item

def Job.localState (s : St) : Job → St
  | .ordinary u _ => { s with cur := u }
  | .instanceOf mb => { s with cur := mb.unit, tySubst := mb.subst }

def Job.definition : Job → M Unit
  | .ordinary _ (o,i,f) => Check.defineCallable o i f
  | .instanceOf mb => Check.defineMono mb

theorem definitionRun {v : Visit} (h : Completed v) :
    ∃ z, v.job.definition.run (v.job.localState v.before) = .ok ((),z) := by
  obtain ⟨j,b,a⟩ := v
  cases j with
  | ordinary u hdr =>
    obtain ⟨o,i,f⟩ := hdr
    exact inUnitRun h
  | instanceOf mb =>
    obtain ⟨z,run⟩ := inUnitRun (f := Check.withSubst mb.subst (Check.defineMono mb))
      (u := mb.unit) (s := b) h
    exact withSubstRun run

def Job.key : Job → M String
  | .ordinary _ (o,i,f) => Check.callableKey o f i
  | .instanceOf mb => pure mb.key

def Job.owner : Job → M (Option Check.Ty)
  | .ordinary _ (o,_,_) => o.mapM Check.namedType
  | .instanceOf mb => pure (some mb.owner)

def Job.mark (key : String) (s : St) : Job → St
  | .ordinary _ (o,_,f) => { s with within := some key, synthetic := Check.lawCopy o f }
  | .instanceOf mb =>
    { s with within := some key, inMono := true, synthetic := Check.lawCopy none mb.item }

def Job.clear : Job → M Unit
  | .ordinary .. => modify fun st => { st with within := none, synthetic := false }
  | .instanceOf .. => modify fun st => { st with within := none, synthetic := false, inMono := false }

structure Signature where
  params : List Check.Ty
  action : Bool
  result : Check.Ty

def signature : Option Check.Callable → Option Signature
  | some (.fn ps r) => some ⟨ps,false,r⟩
  | some (.action ps r) => some ⟨ps,true,r⟩
  | _ => none

def parameters (f : FnItem) (sig : Signature) (o : Option Check.Ty) : M Check.Body := do
  let mut b : Check.Body := { ctx := if sig.action then .action else .fn, owner := o }
  let mut types := sig.params
  if f.selfParam.isSome then
    b := { b with hasSelf := true, selfTy := types.head!, scopes := [[("self",types.head!, .none)]] }
    types := types.tail
  for (.mk n pt _,t) in f.params.zip types do
    if (b.scopes.head!.lookup n.text).isSome then
      Check.err n.span s!"parameter {n.text} is declared twice"
    b := { b with scopes := [(n.text,t,Check.Opaque.ofType pt) :: b.scopes.head!] }
  return b

def checkBlock (sig : Signature) (f : FnItem) : M Unit := do
  if sig.action then Check.stepBlock f.body sig.result
  else let _ ← Check.block f.body (some sig.result)

def call (j : Job) (k : String) (sig : Signature) : M Unit := do
  let o ← j.owner
  let b ← parameters j.item sig o
  modify fun st => j.mark k st
  Check.withSelfTy o (Check.withBody b (checkBlock sig j.item))
  j.clear

def dispatch (j : Job) : M Unit := do
  let k ← j.key
  let some sig := signature ((← get).callables.get? k) | return
  call j k sig

theorem dispatch_eq (j : Job) : j.definition = dispatch j := by
  cases j with
  | ordinary u hdr =>
    obtain ⟨o,i,f⟩ := hdr
    simp only [Job.definition,Check.defineCallable,dispatch,Job.key]
    congr 1
    funext k
    congr 1
    funext st
    cases st.callables.get? k with
    | none => rfl
    | some c =>
      cases c <;> simp only [signature,pure_bind,call,Job.item,Job.owner,parameters,
        checkBlock,Job.mark,Job.clear]
      all_goals congr 1; funext owner; split <;> simp only [pure_bind,bind_assoc] <;> rfl
  | instanceOf mb =>
    simp only [Job.definition,Check.defineMono,dispatch,Job.key,pure_bind]
    congr 1
    funext st
    cases st.callables.get? mb.key with
    | none => rfl
    | some c =>
      cases c <;> simp only [signature,pure_bind,call,Job.item,Job.owner,parameters,
        checkBlock,Job.mark,Job.clear]
      all_goals split <;> simp only [pure_bind,bind_assoc] <;> rfl

/-- The lookup is made in the local unit and substitution. A formula
has no callable body here. Its temporal check happens in lowerModel. -/
def lookup (v : Visit) : Except Diag (String × Option Signature × St) := do
  let (k,z) ← v.job.key.run (v.job.localState v.before)
  return (k, signature (z.callables.get? k), z)

structure Block where
  key : String
  item : FnItem
  sig : Signature
  start : St

def enter (j : Job) (k : String) (sig : Signature) (z : St) : Except Diag Block := do
  let (o,w) ← j.owner.run z
  let (b,u) ← (parameters j.item sig o).run w
  return ⟨k,j.item,sig,{ j.mark k u with selfTy? := o, body := b }⟩

def blockAt (v : Visit) : Option Block := do
  let (k,some sig,z) ← (lookup v).toOption | none
  (enter v.job k sig z).toOption

def CheckedBlock (p : Block) : Prop :=
  ∃ z, if p.sig.action then (Check.stepBlock p.item.body p.sig.result).run p.start = .ok ((),z)
    else ∃ r, (Check.block p.item.body (some p.sig.result)).run p.start = .ok (r,z)

private theorem callBlock {j : Job} {k sig}
    (ok : (call j k sig).run s = .ok ((),t)) :
    ∃ p, enter j k sig s = .ok p ∧ p.key = k ∧ p.item = j.item ∧ p.sig = sig ∧
      p.start.within = some k ∧ CheckedBlock p := by
  unfold call at ok
  obtain ⟨o,w,owner,h⟩ := bindRun ok
  obtain ⟨b,u,params,h'⟩ := bindRun h
  rw [StateT.run_bind,StateT.run_modify,pure_bind] at h'
  obtain ⟨_,_,localRun,_⟩ := bindRun h'
  obtain ⟨_,bodyRun⟩ := withSelfTyRun localRun
  obtain ⟨_,run⟩ := withBodyRun bodyRun
  unfold enter
  simp only [owner,okBind,params]
  refine ⟨_,rfl,rfl,rfl,rfl,?_,?_⟩
  · cases j with
    | ordinary u head => obtain ⟨o,i,f⟩ := head; rfl
    | instanceOf mb => rfl
  · unfold checkBlock at run
    split at run
    · rename_i eq
      exact ⟨_,by rw [ite_eq_left eq]; exact run⟩
    · rename_i eq
      obtain ⟨r,z,block,_⟩ := bindRun run
      exact ⟨z,by rw [ite_eq_right eq]; exact ⟨r,block⟩⟩

/-- Every visited function or action has an actual successful block at
the unique projected state. An absent signature is the only skip. -/
theorem visitBlock {v : Visit} (h : Completed v) :
    ∃ k sig z, lookup v = .ok (k,sig,z) ∧
      match sig with
      | none => blockAt v = none
      | some sig => ∃ p, blockAt v = some p ∧ p.key = k ∧ p.item = v.job.item ∧
          p.sig = sig ∧ p.start.within = some k ∧ CheckedBlock p := by
  obtain ⟨_,run⟩ := definitionRun h
  rw [dispatch_eq,dispatch] at run
  obtain ⟨k,z,key,body⟩ := bindRun run
  rw [StateT.run_bind,StateT.run_get,pure_bind] at body
  dsimp only at body
  have read : lookup v = .ok (k,signature (z.callables.get? k),z) := by
    rw [lookup,key,okBind]; rfl
  refine ⟨_,_,_,read,?_⟩
  unfold blockAt
  rw [read]
  cases eq : signature (z.callables.get? k) with
  | none => rfl
  | some sig =>
    rw [eq] at body
    obtain ⟨p,entered,rest⟩ := callBlock body
    refine ⟨p,?_,rest⟩
    change (enter _ _ _ _).toOption = _
    rw [entered]; rfl

/-- Parameter order is observable. A named parameter is a source write
even if its spelling is also a checker slot. -/
def paramEntry : Param × Check.Ty → String × Check.Ty × Check.Opaque
  | (.mk n pt _,t) => (n.text,t,Check.Opaque.ofType pt)

private def addParams (b : Check.Body) (ps : List (Param × Check.Ty)) : M Check.Body := do
  let mut b := b
  for (.mk n pt _,t) in ps do
    if (b.scopes.head!.lookup n.text).isSome then
      Check.err n.span s!"parameter {n.text} is declared twice"
    b := { b with scopes := [(n.text,t,Check.Opaque.ofType pt) :: b.scopes.head!] }
  return b

private theorem addParamsRun {b body : Check.Body} {ps sc}
    (base : b.scopes = [sc]) (ok : (addParams b ps).run s = .ok (body,t)) :
    body = { b with scopes := [ps.reverse.map paramEntry ++ sc] } := by
  induction ps generalizing b sc with
  | nil =>
    simp only [addParams,List.forIn_nil,pure_bind] at ok
    cases ok
    simp [← base]
  | cons pair ps ih =>
    obtain ⟨⟨n,pt,sp⟩,ty⟩ := pair
    unfold addParams at ok
    simp only [List.forIn_cons] at ok
    split at ok
    · contradiction
    · simp only [pure_bind] at ok
      let b' := { b with scopes := [(n.text,ty,Check.Opaque.ofType pt) :: b.scopes.head!] }
      have rest := ih (b := b') rfl ok
      rw [rest]
      simp [b',base,List.reverse_cons,paramEntry]; rfl

def parameterScope (f : FnItem) (sig : Signature) :=
  let types := if f.selfParam.isSome then sig.params.tail else sig.params
  let self := if f.selfParam.isSome then [("self",sig.params.head!,Check.Opaque.none)] else []
  (f.params.zip types).reverse.map paramEntry ++ self

structure Installed (f : FnItem) (sig : Signature) (body : Check.Body) : Prop where
  self : body.hasSelf = f.selfParam.isSome
  receiver : body.hasSelf = true → body.selfTy = sig.params.head!
  locals : body.scopes = [parameterScope f sig]

theorem parametersRun {f sig o body} (ok : (parameters f sig o).run s = .ok (body,t)) :
    Installed f sig body := by
  unfold parameters at ok
  cases has : f.selfParam.isSome <;> simp only [has,Bool.false_eq_true,↓reduceIte] at ok
  · let b : Check.Body := { ctx := if sig.action then .action else .fn, owner := o }
    have eq := addParamsRun (b := b) (ps := f.params.zip sig.params) rfl ok
    rw [eq]
    exact ⟨has.symm,by intro h; contradiction,by simp [parameterScope,has]⟩
  · let b : Check.Body := { ctx := if sig.action then .action else .fn, owner := o,
                             hasSelf := true, selfTy := sig.params.head!,
                             scopes := [[("self",sig.params.head!, .none)]] }
    have eq := addParamsRun (b := b) (ps := f.params.zip sig.params.tail) rfl ok
    rw [eq]
    exact ⟨has.symm,fun _ => rfl,by simp [parameterScope,has]⟩

/-- No entry from a failed probe or an independently replayed block.
The index is a position in the ordered schedule, not a source span. -/
structure At {g m st} (w : History g m st) (i : Nat) (p : Block) : Prop where
  position : (w.visits[i]?.bind blockAt) = some p
  owner : p.start.within = some p.key
  checked : CheckedBlock p

theorem At.installed {g m st} {w : History g m st} {i p}
    (pos : At w i p) : Installed p.item p.sig p.start.body := by
  obtain ⟨v,_,hit⟩ := Option.bind_eq_some_iff.mp pos.position
  unfold blockAt at hit
  cases h : lookup v with
  | error _ => rw [h] at hit; contradiction
  | ok data =>
    obtain ⟨key,sig,a⟩ := data
    rw [h] at hit
    cases sig with
    | none => contradiction
    | some sig =>
      change (enter v.job key sig a).toOption = some p at hit
      cases result : enter v.job key sig a with
      | error _ => rw [result] at hit; contradiction
      | ok b =>
        rw [result] at hit
        cases hit
        unfold enter at result
        obtain ⟨⟨o,u⟩,_,rest⟩ := bindResult result
        obtain ⟨⟨body,t⟩,params,last⟩ := bindResult rest
        cases last
        exact parametersRun params

theorem checkedAt {g m st} (w : History g m st) {i : Nat} {v : Visit}
    (pos : w.visits[i]? = some v) :
    ∃ k sig z, lookup v = .ok (k,sig,z) ∧
      match sig with
      | none => blockAt v = none
      | some sig => ∃ p, At w i p ∧ p.key = k ∧ p.item = v.job.item ∧ p.sig = sig := by
  obtain ⟨k,sig,z,h,proof⟩ := visitBlock (w.completed v (List.mem_of_getElem? pos))
  refine ⟨k,sig,z,h,?_⟩
  cases sig with
  | none => exact proof
  | some sig =>
    obtain ⟨p,eq,key,item,signature,owner,checked⟩ := proof
    exact ⟨p,⟨by rw [pos]; exact eq,key.symm ▸ owner,checked⟩,key,item,signature⟩

theorem atUnique {g m st} {w w' : History g m st} {i p q}
    (a : At w i p) (b : At w' i q) : p = q := by
  have lists := (Prod.mk.inj (Except.ok.inj (w.trace.symm.trans w'.trace))).1
  have eq := a.position
  rw [lists,b.position] at eq
  exact (Option.some.inj eq).symm

/-- Select by the key read by the checker. The search predicate uses
only the signature, before parameter installation or a body check. -/
def dispatched (key : String) (v : Visit) : Bool :=
  match lookup v with
  | .ok (k,some _,_) => k == key
  | _ => false

def pick (s : St) (key : String) : Except Diag Block := do
  let (vs,_) ← schedule.run s
  let some v := vs.find? (dispatched key) | throw {span := default, msg := "missing callable"}
  let some p := blockAt v | throw {span := default, msg := "missing block"}
  return p

variable {g : Graph} {m : String} {st : St}

theorem pickRun (w : History g m st) {k} (hit : ∃ v ∈ w.visits, dispatched k v = true) :
    ∃ i p, pick w.source k = .ok p ∧ At w i p ∧ p.key = k := by
  have run := w.trace
  rw [history,w.input,okBind] at run
  obtain ⟨v,found⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hit)
  obtain ⟨i,pos⟩ := List.getElem?_of_mem (List.mem_of_find?_eq_some found)
  have yes := List.find?_some found
  obtain ⟨key,sig,z,read,entered⟩ := checkedAt w pos
  unfold dispatched at yes
  rw [read] at yes
  cases sig with
  | none => contradiction
  | some sig =>
    obtain ⟨p,real,eq,_,_⟩ := entered
    have start := real.position
    rw [pos,Option.bind_some] at start
    refine ⟨i,p,?_,real,eq.trans (eq_of_beq yes)⟩
    simp only [pick,run,okBind,found,start]; rfl

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyEntry
open _root_.Surface
open _root_.Surface.Check (St)

variable {st before after : St}

/-- The original state-only interface reconstructs the recording input.
A graph-indexed proof has the exact resolved input available directly. -/
def recordingStart (st : St) : St :=
  { units := st.units, model := st.model, plain := st.plain, record := true }

/-- A graph supplies the input directly, without trusting fields of the
final state. The state-only projection remains available for existing
callers. Neither alternative allows an arbitrary pre-block state. -/
inductive Recording where
  | graph (g : Graph) (model : String)
  | fromState

def Recording.input (st : St) : Recording → Except Check.Diag St
  | .graph g m => BodyHistory.resolve g m
  | .fromState => .ok (recordingStart st)

/-- Project the checked block from the complete schedule. Do not rerun a
second implementation of the parameter loop or stop before a later error. -/
def entryAt (st : St) (key : String) (source : Recording := .fromState) :
    Except Check.Diag St := do
  let s ← source.input st
  return (← BodyHistory.pick s key).start

/-- The equality covers the entire St, including scopes, substitutions,
receiver and recording history. Both equations use the very same input. -/
structure CommittedEntry (st : St) (key : String) (start : St)
    (source : Recording := .fromState) : Prop where
  recorded : ∃ s info final, source.input st = .ok s ∧
    (Check.run false).run s = .ok (info,final) ∧ st = { final with effects := st.effects }
  atEntry : entryAt st key source = .ok start

/-- Every dispatched key in a successful graph has a committed block.
The input is recovered from the graph. No body check, replay equation
or lookup of a final table is a premise. -/
theorem checkedEntries {g : Graph} {m : String} (hc : Check.checkModel g m true = .ok st) :
    ∃ w : BodyHistory.History g m st, ∀ k,
      (∃ v ∈ w.visits, BodyHistory.dispatched k v = true) →
      ∃ i p, BodyHistory.At w i p ∧ p.key = k ∧ CommittedEntry st k p.start (.graph g m) := by
  obtain ⟨w⟩ := BodyHistory.checkedHistory hc
  refine ⟨w,?_⟩
  intro k hit
  obtain ⟨i,p,check,atPos,key⟩ := BodyHistory.pickRun w hit
  refine ⟨i,p,atPos,key,⟨_,_,_,w.input,w.run,w.output⟩,?_⟩
  rw [entryAt,Recording.input,w.input,BodyHistory.okBind,check]; rfl

/-- The state-only specialization used by Entry. Separate the read-only
source fields from the question of which visit a selected key names. -/
theorem committedOfSource {g : Graph} {m : String} (w : BodyHistory.History g m st)
    (same : w.source = recordingStart st) {k}
    (hit : ∃ v ∈ w.visits, BodyHistory.dispatched k v = true) :
    ∃ i p, BodyHistory.At w i p ∧ p.key = k ∧ CommittedEntry st k p.start := by
  obtain ⟨i,p,check,atPos,key⟩ := BodyHistory.pickRun w hit
  refine ⟨i,p,atPos,key,⟨_,w.info,w.final,rfl,?_,w.output⟩,?_⟩
  · rw [← same]; exact w.run
  · rw [entryAt,Recording.input,BodyHistory.okBind,← same,check]; rfl

theorem entryUnique {key : String} {source : Recording} (x : CommittedEntry st key before source)
    (y : CommittedEntry st key after source) : before = after :=
  Except.ok.inj (x.atEntry.symm.trans y.atEntry)

/-- The Cell and Other structures may both have an enabled field.
Distinct receiver types already contradict equality of the entries. -/
theorem noOtherReplay {key : String} {source : Recording} {cell other : Nat}
    (actual : CommittedEntry st key before source) (cellTy : before.body.selfTy = .def_ cell)
    (replayTy : after.body.selfTy = .def_ other) (different : cell ≠ other) :
    ¬ CommittedEntry st key after source := by
  intro replay
  rw [← entryUnique actual replay,cellTy] at replayTy
  cases replayTy
  exact different rfl

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyEntry
