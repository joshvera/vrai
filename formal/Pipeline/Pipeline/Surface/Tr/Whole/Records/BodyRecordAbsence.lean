import Pipeline.Surface.Tr.Whole.Records.BodyModelGuard
import Pipeline.Surface.Tr.Whole.Records.BodyRecursiveSite
import Pipeline.Surface.Tr.Whole.Records.BodyExprRegistry
import Pipeline.Surface.Tr.Whole.Records.BodyResolutionHeaders

/-! F0019, #440. The direct path of an inferred option consumes a
resolution occurrence even though the checker writes no resolution.
Use that occurrence to protect absence through the recorded run. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
open _root_.Surface
open _root_.Surface.Check (St)
open BodyHistory BodyHistory.Slots BodyLimits.Occurrence
open BodyLayout.ConstantRows (separateAt setupAway assignmentItem)

variable {g : Graph} {model : String} {st : St} {w : History g model st}
  {rs : BodyLimits.RequestRoots st} {v : BodyHistory.Visit} {q : BodyHistory.Block}
  {sp : Span} {u : Nat} {f : FnItem}

private theorem otherItem {i : Item} (inj : BodyLimits.SpanInjective st)
    (lt : u < st.units.size) (source : f ∈ sourceFns st u)
    (cost : ByRole.Cost sp (bodySites f) 1 .resolution)
    (mem : i ∈ st.units[u]!.file.items) (away : f ∉ functions i) :
    ByRole.Room sp (itemSites i) 0 .resolution := by
  obtain ⟨j,decl,owns⟩ := List.mem_flatMap.mp source
  refine separateAt (fun _ => ByRole.growsItem) (ByRole.fileRoom inj lt sp)
    decl ?_ mem (fun eq => away (eq ▸ owns))
  intro zero
  exact Nat.not_succ_le_zero 0 ((ByRole.itemRoom zero _ owns).bound cost)

/-- Start at the file containing the recorded body. Its resolution
occurrence excludes competing occurrences in every header, including
headers of other members of the same impl. -/
private theorem nameHeaders (inj : BodyLimits.SpanInjective st)
    (lt : u < st.units.size) (source : f ∈ sourceFns st u)
    (cost : ByRole.Cost sp (bodySites f) 1 .resolution) :
    State ((ordinaryName u sp).home 0) w.source := by
  apply BodyHistory.Slots.start w.input rfl
  intro j bound i mem
  rw [recordingStartOfStable (w := w) (resolvedInputStability w)] at mem bound
  apply HeaderSites.Budget.item (owner := f)
  constructor
  · exact fun _ zero => Nat.not_succ_le_zero 0 (zero.bound cost)
  · intro live
    have same : j = u := live.1
    subst j
    exact (ByRole.fileRoom inj lt sp).each (fun _ => ByRole.growsItem) _ mem
  · intro live away
    have same : j = u := live.1
    subst j
    exact otherItem inj lt source cost mem away

/-- The ordinary name is absent after declaration checking. No
specialized write is required to justify protecting the ordinary
fallback, and constant values are charged at their assignment units. -/
theorem resolutionSetup (p : Phases w) (selected : BodyLimits.roots st = .ok rs)
    (mem : v ∈ w.visits) (hit : blockAt v = some q)
    (cost : ByRole.Cost sp (bodySites q.item) 1 .resolution) :
    State ((ordinaryName (home v.job) sp).home 0) p.declared := by
  have inj := BodyLimits.roots_spanInjective selected
  have line := lines p (Pass.unique (BodyLimits.roots_distinctDeclarations selected)) mem
  rw [(line.block _ hit).2.1] at cost
  refine setupAway p (nameHeaders inj line.unit line.source cost) ?_
  intro key row x found value
  obtain ⟨_,i,decl,src⟩ := assignmentItem p found value
  apply child.expr (d := checkDepth)
  intro live
  have same : row.valueUnit = home v.job := live.1
  rw [same] at decl
  have room := otherItem inj line.unit line.source cost decl (by cases src <;> simp [functions])
  exact (src.roomAt room).none ByRole.growsVisit

def specializedName (q : BodyHistory.Block) (u : Nat) (sp : Span) : FocusAt true :=
  ⟨⟨u,some q.key,sp,none,none⟩,Mode.ofState q.start⟩

/-- The selected visit starts with an empty specialized name slot.
A final hit has to originate in this very visit. A final miss rules
out an earlier hit by the resolution frame of the recorded interval. -/
theorem specializedStart {i} (selected : BodyLimits.roots st = .ok rs) (pos : At w i q) :
    State (specializedName q u sp) q.start := by
  refine ⟨Tables.inactive _ (fun _ h => nomatch h.2),rfl,?_,.free,fun _ h => nomatch h⟩
  obtain ⟨v,idx,hit⟩ := Option.bind_eq_some_iff.mp pos.position
  have mem := List.mem_of_getElem? idx
  obtain ⟨ph⟩ := phases w
  by_cases missing : st.monoRes.get? (q.key,u,sp.lo,sp.hi) = none
  · obtain ⟨_,_,run,after⟩ := callableInterval (w.completed v mem) hit
    have safe : Pass.Safe (checkBlock q.sig q.item) := by
      unfold checkBlock
      split <;> checker_effect
    have later := (safe.progress (b := true) run).during.trans
      (after.trans (((Pass.intervals ph).cut v mem).2))
    have kept := (later.resolutions (some q.key) (u,sp.lo,sp.hi) (.inr missing)).2
    change q.start.monoRes.get? (q.key,u,sp.lo,sp.hi) = none
    cases read : q.start.monoRes.get? (q.key,u,sp.lo,sp.hi) with
    | none => rfl
    | some r => exact nomatch missing.symm.trans (kept r read)
  exact (resolutionAt ph (BodyLimits.roots_spanInjective selected)
    (Pass.unique (BodyLimits.roots_distinctDeclarations selected)) mem hit missing).empty

/-- Preserve the empty specialized site through the selected body.
Visit-key uniqueness excludes a later write from any other body. -/
theorem specializedAbsent {i} (selected : BodyLimits.roots st = .ok rs) (pos : At w i q)
    (keep : ∀ z, (checkBlock q.sig q.item).run q.start = .ok ((),z) →
      State (specializedName q u sp) q.start → State (specializedName q u sp) z) :
    st.monoRes.get? (q.key,u,sp.lo,sp.hi) = none := by
  apply Classical.byContradiction
  intro hit
  obtain ⟨v,idx,body⟩ := Option.bind_eq_some_iff.mp pos.position
  obtain ⟨ph⟩ := phases w
  obtain ⟨z,run,present⟩ := (resolutionAt ph (BodyLimits.roots_spanInjective selected)
    (Pass.unique (BodyLimits.roots_distinctDeclarations selected))
    (List.mem_of_getElem? idx) body hit).created
  exact present (keep z run (specializedStart selected pos)).protectedSite

def ordinaryAt (v : BodyHistory.Visit) (q : BodyHistory.Block) (u : Nat) (sp : Span) :
    FocusAt true := ⟨(ordinaryName u sp).key,localMode v.job q.key⟩

private theorem beforeLookup (h : State (ordinaryName u sp) v.before) :
    State ((ordinaryName u sp).home (home v.job)) (v.job.localState v.before) := by
  cases v.job
  · exact h.atUnit _
  · exact h.restore (by simp [Mode.ofState,Job.localState,home,h.within,h.instance_,
      h.synthetic,ordinaryName]) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl (.plain rfl)

private theorem afterLookup {key sig a} (h : State (ordinaryName u sp) v.before)
    (read : lookup v = .ok (key,sig,a)) :
    State ((ordinaryName u sp).home (home v.job)) a := by
  have safe : Slots.Safe ((ordinaryName u sp).home (home v.job)) v.job.key := by
    cases v.job
    · exact Slots.Safe.callableKey _ _ _
    · exact ret trivial
  obtain ⟨⟨_,_⟩,run,last⟩ := bindResult read
  cases last
  exact (safe (beforeLookup h) run).1

/-- Follow the exact visit into its body. Owner resolution may
instantiate declarations before the checker installs the parameters. -/
theorem resolutionEntry (hit : blockAt v = some q)
    (h : State (ordinaryName u sp) v.before) : State (ordinaryAt v q u sp) q.start := by
  cases read : lookup v with
  | error => rw [blockAt,read] at hit; contradiction
  | ok data =>
    obtain ⟨key,sig,a⟩ := data
    have start := afterLookup h read
    rw [blockAt,read] at hit
    cases sig with
    | none => contradiction
    | some sig =>
      change (enter v.job key sig a).toOption = some q at hit
      cases run : enter v.job key sig a with
      | error => rw [run] at hit; contradiction
      | ok row =>
        rw [run] at hit
        cases hit
        obtain ⟨⟨_,_⟩,owner,rest⟩ := bindResult run
        obtain ⟨⟨_,_⟩,pars,done⟩ := bindResult rest
        cases done
        cases parametersUnchanged pars
        have safe : Slots.Safe ((ordinaryName u sp).home (home v.job)) v.job.owner := by
          cases v.job
          · exact optMap (fun _ _ => trivial) (fun _ _ => Slots.Safe.namedType _)
          · exact ret (fun _ _ => trivial)
        have prior := (safe start owner).1
        unfold ordinaryAt
        generalize v.job = job at prior ⊢
        cases job <;> refine prior.restore ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl .free
        all_goals simp [Mode.ofState,Job.mark,localMode,prior.cur,prior.instance_,
          ordinaryName,FocusFor.home,home]

/-- A name budget is preserved by a visit if the checked block
preserves it. The skipped-signature branch performs only key lookup. -/
private theorem dispatchName {z : St} (h : State (ordinaryName u sp) v.before)
    (run : v.job.definition.run (v.job.localState v.before) = .ok ((),z))
    (keep : ∀ q, blockAt v = some q → ∀ t,
      (checkBlock q.sig q.item).run q.start = .ok ((),t) →
      State (ordinaryAt v q u sp) q.start → State (ordinaryAt v q u sp) t) :
    State ((ordinaryName u sp).home (home v.job)) z := by
  rw [dispatch_eq,dispatch] at run
  obtain ⟨key,b,keyRun,rest⟩ := bindRun run
  rw [StateT.run_bind,StateT.run_get,pure_bind] at rest
  dsimp only at rest
  have read : lookup v = .ok (key,signature (b.callables.get? key),b) := by
    rw [lookup,keyRun,okBind]; rfl
  cases sig : signature (b.callables.get? key) with
  | none =>
    rw [sig] at rest
    cases rest
    exact afterLookup h read
  | some fn =>
    rw [sig] at rest read
    unfold call at rest
    obtain ⟨o,_,owner,rest⟩ := bindRun rest
    obtain ⟨args,a,params,rest⟩ := bindRun rest
    let q : BodyHistory.Block :=
      ⟨key,v.job.item,fn,{v.job.mark key a with selfTy? := o,body := args}⟩
    have hit : blockAt v = some q := by
      rw [blockAt,read]
      change (enter v.job key fn b).toOption = _
      simp only [enter,owner,okBind,params]; rfl
    rw [StateT.run_bind,StateT.run_modify,pure_bind] at rest
    obtain ⟨⟨⟩,_,inside,exitRun⟩ := bindRun rest
    simp only [Check.withSelfTy,StateT.run_bind,StateT.run_get,StateT.run_modify,pure_bind,
      StateT.run_pure] at inside
    obtain ⟨⟨_,_⟩,checked,last⟩ := bindResult inside
    cases last
    have nested := Pass.uncatch checked (fun _ => ⟨_,rfl⟩)
    simp only [Check.withBody,StateT.run_bind,StateT.run_get,StateT.run_modify,pure_bind,
      StateT.run_pure] at nested
    obtain ⟨⟨_,t⟩,actual,last⟩ := bindResult nested
    cases last
    have held := keep q hit t (Pass.uncatch actual (fun _ => ⟨_,rfl⟩)) (resolutionEntry hit h)
    unfold ordinaryAt at held
    have flags := held.mode
    generalize v.job = j at exitRun flags ⊢
    cases j <;> cases exitRun <;>
      refine held.restore ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl .free
    all_goals
      obtain ⟨cur,_,mono,_⟩ := Mode.mk.inj flags
      simp [Mode.ofState,home,cur,mono]

/-- The checker restores the caller's unit and substitutions on
both visit routes. The resolution table is the one after the body. -/
theorem resolutionVisit (run : Completed v) (h : State (ordinaryName u sp) v.before)
    (keep : ∀ q, blockAt v = some q → ∀ t,
      (checkBlock q.sig q.item).run q.start = .ok ((),t) →
      State (ordinaryAt v q u sp) q.start → State (ordinaryAt v q u sp) t) :
    State (ordinaryName u sp) v.after := by
  have dispatch := fun {z : St} (check :
    v.job.definition.run (v.job.localState v.before) = .ok ((),z)) =>
      dispatchName h check keep
  obtain ⟨j,b,t⟩ := v
  cases j with
  | ordinary unit hdr =>
    obtain ⟨o,i,f⟩ := hdr
    obtain ⟨z,ok,rfl⟩ := Pass.inUnitEffect (i := unit)
      (f := Check.defineCallable o i f) (s := b) (t := t) (a := ()) run
    have held := dispatch ok
    refine held.restore ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl .free
    change { Mode.ofState z with cur := b.cur } = _
    rw [held.mode,show b.cur = 0 from h.cur]; rfl
  | instanceOf mb =>
    obtain ⟨z,eq,rfl⟩ := Pass.inUnitEffect (i := mb.unit)
      (f := Check.withSubst mb.subst (Check.defineMono mb)) (s := b) (t := t) (a := ()) run
    simp only [Check.withSubst,StateT.run_bind,StateT.run_get,StateT.run_modify,pure_bind,
      StateT.run_pure] at eq
    obtain ⟨⟨_,y⟩,good,last⟩ := bindResult eq
    cases last
    have held := dispatch (Pass.uncatch good (fun _ => ⟨_,rfl⟩))
    refine held.restore ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl .free
    change { Mode.ofState y with cur := b.cur } = _
    rw [held.mode,show b.cur = 0 from h.cur]; rfl

/-- A generated body can check the same source item again. Its
specialized owner keeps the ordinary resolution slot inactive. -/
theorem resolutionInactive (run : Completed v) (h : State (ordinaryName u sp) v.before)
    (away : home v.job ≠ u ∨ Slots.generated v.job = true) :
    State (ordinaryName u sp) v.after := by
  apply resolutionVisit run h
  intro q hit t checked start
  have good : Good (ordinaryAt v q u sp) q.item.body := by
    left
    intro live
    rcases away with other | gen
    · exact (other ((modeUnit v.job q.key).symm.trans live.1)).elim
    have owner : (localMode v.job q.key).owner = none := live.2
    rw [monoOwner gen] at owner
    contradiction
  exact (Slots.Safe.checkBlock good start checked).1

/-- Every queued checker input is after the pop, including fresh
jobs scheduled during the drain. Retain both the inputs and the exit. -/
theorem resolutionDrain {n b z xs} (run : (queue n).run b = .ok (xs,z))
    (completed : ∀ j ∈ xs, Completed j) (h : State (ordinaryName u sp) b) :
    State (ordinaryName u sp) z ∧ ∀ j ∈ xs, State (ordinaryName u sp) j.before := by
  let inv := fun (s : St) (vs : List BodyHistory.Visit) =>
    State (ordinaryName u sp) s ∧ ∀ j ∈ vs, State (ordinaryName u sp) j.before
  suffices inv z ([] ++ xs) from this
  refine (drain (P := inv) (Q := Completed) ?_ run ⟨h,by simp⟩ completed).2
  intro s prev mb ms t _ prior checked
  have popped : State (ordinaryName u sp) {s with pending := ms} :=
    prior.1.restore prior.1.mode rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl .free
  refine ⟨resolutionInactive checked popped (.inr rfl),?_⟩
  intro j mem
  rcases List.mem_append.mp mem with left | right
  · exact prior.2 _ left
  cases List.mem_singleton.mp right
  exact popped

private def contiguous (b z : St) : List BodyHistory.Visit → Prop
  | [] => b = z
  | j :: js => b = j.before ∧ contiguous j.after z js

variable {b a z : St} {xs ys : List BodyHistory.Visit}

private theorem appendVisits (left : contiguous b a xs) (right : contiguous a z ys) :
    contiguous b z (xs ++ ys) := by
  induction xs generalizing b with
  | nil => cases (show b = a from left); exact right
  | cons j js ih => exact ⟨left.1,ih left.2⟩

private theorem headerVisits {hs} (run : (headers u hs).run b = .ok (xs,z)) :
    contiguous b z xs := by
  unfold headers at run
  induction hs generalizing b xs with
  | nil => rw [List.mapM_nil] at run; cases run; rfl
  | cons hd hs ih =>
    rw [List.mapM_cons] at run
    obtain ⟨_,_,head,rest⟩ := bindRun run
    obtain ⟨_,_,tail,last⟩ := bindRun rest
    cases last
    rw [BodyHistory.visit,StateT.run_bind,StateT.run_get,pure_bind] at head
    obtain ⟨⟨⟩,_,_,done⟩ := bindRun head
    cases done
    exact ⟨rfl,ih tail⟩

private theorem directVisits {us} (run : (ordinary us).run b = .ok (xs,z)) :
    contiguous b z xs := by
  induction us generalizing b xs with
  | nil => rw [ordinary] at run; cases run; rfl
  | cons unit us ih =>
    rw [ordinary,StateT.run_bind,Pass.localItems,okBind] at run
    obtain ⟨_,_,first,more⟩ := bindRun run
    obtain ⟨_,_,rest,last⟩ := bindRun more
    cases last
    exact appendVisits (headerVisits first) (ih rest)

private theorem preservedPrefix {zs : List BodyHistory.Visit}
    (order : contiguous b z (xs ++ zs)) (initial : State (ordinaryName u sp) b)
    (keep : ∀ j ∈ xs, State (ordinaryName u sp) j.before → State (ordinaryName u sp) j.after) :
    ∃ start, State (ordinaryName u sp) start ∧ contiguous start z zs := by
  induction xs generalizing b with
  | nil => exact ⟨_,initial,order⟩
  | cons j js ih =>
    obtain ⟨rfl,rest⟩ := order
    exact ih rest (keep _ (.head _) initial) (fun v mem => keep v (.tail _ mem))

/-- Cut the actual list of direct declarations immediately before a
selected visit. No assumption about the post-state of that visit or
any later visit enters the prefix proof. -/
theorem resolutionPrefix (p : Phases w) (schedule : p.direct = xs ++ v :: ys)
    (hit : blockAt v = some q) (initial : State (ordinaryName u sp) p.declared)
    (keep : ∀ j ∈ xs, State (ordinaryName u sp) j.before → State (ordinaryName u sp) j.after) :
    State (ordinaryAt v q u sp) q.start := by
  have order := directVisits p.calls
  rw [schedule] at order
  obtain ⟨_,start,same,_⟩ := preservedPrefix order initial keep
  exact resolutionEntry hit (same ▸ start)

theorem resolutionDirect (p : Phases w) (initial : State (ordinaryName u sp) p.declared)
    (keep : ∀ j ∈ p.direct, State (ordinaryName u sp) j.before → State (ordinaryName u sp) j.after) :
    State (ordinaryName u sp) p.beforeEarly := by
  have order := directVisits p.calls
  rw [← List.append_nil p.direct] at order
  obtain ⟨start,held,last⟩ := preservedPrefix order initial keep
  exact (show start = p.beforeEarly from last) ▸ held

private theorem siblingFunction {other : FnItem} {fs : List FnItem}
    (cost : ByRole.Cost sp (bodySites f) 1 .resolution)
    (room : ByRole.Room sp (fs.forM functionSites) 1 .resolution)
    (here : f ∈ fs) (there : other ∈ fs) (diff : f ≠ other) :
    ByRole.Room sp (bodySites other) 0 .resolution := by
  apply ByRole.bodyRoom
  exact separateAt (fun _ => ByRole.growsFunction) room here
    (fun zero => Nat.not_succ_le_zero 0 ((ByRole.bodyRoom zero).bound cost)) there diff

/-- Distinct declarations in the same file cannot share a name
occurrence, even for siblings in one impl or one derived field list. -/
theorem otherBody {other : FnItem} (inj : BodyLimits.SpanInjective st)
    (lt : u < st.units.size) (source : f ∈ sourceFns st u)
    (cost : ByRole.Cost sp (bodySites f) 1 .resolution)
    (there : other ∈ sourceFns st u) (diff : f ≠ other) :
    ByRole.Apart sp (bodySites other) .resolution := by
  obtain ⟨i,mem,owns⟩ := List.mem_flatMap.mp there
  apply ByRole.Room.none _ ByRole.growsVisit
  by_cases same : f ∈ functions i
  · have room := (ByRole.fileRoom (role := .resolution) inj lt sp).each
      (fun _ => ByRole.growsItem) i mem
    cases i <;> try contradiction
    case fn =>
      exact (diff ((List.mem_singleton.mp same).trans (List.mem_singleton.mp owns).symm)).elim
    case struct item =>
      rw [itemSites,loop (g := fun f => typeSites f.ty) (by intro; rfl)] at room
      exact siblingFunction cost (room.split
        (ByRole.growsList fun _ => ByRole.growsVisit)
        (ByRole.growsList fun _ => ByRole.growsFunction)).2 same owns diff
    case impl item =>
      rw [itemSites] at room
      have middle := (room.split (by site_growth) (by site_growth)).2
      exact siblingFunction cost (middle.split (by site_growth)
        (ByRole.growsList fun _ => ByRole.growsFunction)).2 same owns diff
  exact ByRole.itemRoom (otherItem inj lt source cost mem same) _ owns

/-- The only relevant visit is an ordinary check of the same source
function in the same unit. Other visits can resolve their own names. -/
theorem resolutionOther (p : Phases w) (selected : BodyLimits.roots st = .ok rs)
    (source : f ∈ sourceFns st u) (cost : ByRole.Cost sp (bodySites f) 1 .resolution)
    (mem : v ∈ w.visits)
    (away : home v.job = u → Slots.generated v.job = false → f ≠ v.job.item)
    (h : State (ordinaryName u sp) v.before) : State (ordinaryName u sp) v.after := by
  have checked := w.completed v mem
  by_cases same : home v.job = u
  · by_cases gen : Slots.generated v.job = true
    · exact resolutionInactive checked h (.inr gen)
    subst u
    have line := lines p (Pass.unique (BodyLimits.roots_distinctDeclarations selected)) mem
    have free := otherBody (BodyLimits.roots_spanInjective selected) line.unit source cost
      line.source (away rfl (Bool.eq_false_iff.mpr gen))
    apply resolutionVisit checked h
    intro q hit t run initial
    have good : Good (ordinaryAt v q (home v.job) sp) q.item.body := by
      rw [(line.block _ hit).2.1]
      exact .inl fun _ => ⟨checkDepth - 1,free⟩
    exact (Slots.Safe.checkBlock good initial run).1
  exact resolutionInactive checked h (.inl same)

private theorem tailCostAt (f : FnItem) (d : Nat) :
    Cost (Check.blockTail f.body).sp (BodyLimits.Occurrence.visit (d+1) (.block f.body)) 1 := by
  cases body : f.body with
  | mk ss tail s =>
    rw [blockSites]
    exact Cost.seq (i := 0) (growsList fun _ => growsStmt) (costRoot d tail)

private theorem tailCost (f : FnItem) : ∃ pos : Span, Cost pos (bodySites f) 1 :=
  ⟨_,tailCostAt f (checkDepth-1)⟩

private theorem directOrdinary (p : Phases w) (mem : v ∈ p.direct) :
    Slots.generated v.job = false := by
  have pos := List.mem_map_of_mem (f := BodyHistory.Visit.job) mem
  rw [(Pass.direct p.calls).jobs] at pos
  obtain ⟨_,_,job⟩ := List.mem_map.mp pos
  rw [← job]
  rfl

private theorem equalCharge {j l : Job} (a : Target)
    (left : Slots.generated j = false) (right : Slots.generated l = false)
    (same : home j = home l) (item : j.item = l.item) :
    a.charge j = a.charge l := by
  cases j <;> cases l <;> try contradiction
  simp only [home,Job.item] at same item
  simp only [Target.charge,same,item]

private theorem zeroCharge {a : Target} (none : a.total xs = 0) (mem : v ∈ xs) :
    a.charge v.job = 0 := by
  obtain ⟨front,back,rfl⟩ := List.append_of_mem mem
  change a.total (front ++ ([v] ++ back)) = 0 at none
  rw [Target.add,Target.add,Target.single] at none
  omega

private theorem directMem (p : Phases w) (mem : v ∈ p.direct) : v ∈ w.visits := by
  rw [p.visits]
  exact List.mem_append_left _ (List.mem_append_left _ mem)

/-- Charge the tail expression only to distinguish visits. The name
itself can use a different span and is paid for in the resolution role. -/
private theorem directNeighbors (p : Phases w) (selected : BodyLimits.roots st = .ok rs)
    (schedule : p.direct = xs ++ v :: ys) (hit : blockAt v = some q)
    (cost : ByRole.Cost sp (bodySites q.item) 1 .resolution) :
    ∀ j ∈ xs ++ ys, State (ordinaryName (home v.job) sp) j.before →
      State (ordinaryName (home v.job) sp) j.after := by
  have uniq := Pass.unique (BodyLimits.roots_distinctDeclarations selected)
  have mem : v ∈ p.direct := by rw [schedule]; simp
  have line := directLine p uniq mem
  obtain ⟨pos,paid⟩ := tailCost q.item
  have one := (chosenFacts line hit paid).1
  have total := bounded (a := chosen v q pos) p (BodyLimits.roots_spanInjective selected) uniq
  rw [p.visits,schedule] at total
  change (chosen v q pos).total (xs ++ ([v] ++ ys) ++ p.early ++ p.late) ≤ 1 at total
  simp only [Target.add,Target.single,one] at total
  have zero : (chosen v q pos).total (xs ++ ys) = 0 := by rw [Target.add]; omega
  rw [(line.block _ hit).2.1] at cost
  intro j before
  have also : j ∈ p.direct := by
    rw [schedule]
    simp only [List.mem_append,List.mem_cons] at before ⊢
    exact before.imp_right Or.inr
  apply resolutionOther p selected line.source cost (directMem p also)
  intro same gen item
  have free := zeroCharge zero before
  rw [equalCharge _ gen (directOrdinary p mem) same item.symm,one] at free
  contradiction

/-- The ordinary slot is empty at the recorded block entry, with no
assumptions on the names resolved by earlier declarations. -/
theorem directInitial (p : Phases w) (selected : BodyLimits.roots st = .ok rs)
    (mem : v ∈ p.direct) (hit : blockAt v = some q)
    (cost : ByRole.Cost sp (bodySites q.item) 1 .resolution) :
    State (ordinaryAt v q (home v.job) sp) q.start := by
  have initial := resolutionSetup p selected (directMem p mem) hit cost
  obtain ⟨xs,ys,schedule⟩ := List.append_of_mem mem
  exact resolutionPrefix p schedule hit initial fun j m =>
    directNeighbors p selected schedule hit cost j (List.mem_append_left _ m)

/-- Once the selected body preserves its name slot, all remaining
ordinary jobs and the first drain preserve it through to model entry. -/
theorem directExit (p : Phases w) (selected : BodyLimits.roots st = .ok rs)
    (mem : v ∈ p.direct) (hit : blockAt v = some q)
    (cost : ByRole.Cost sp (bodySites q.item) 1 .resolution)
    (keep : ∀ t, (checkBlock q.sig q.item).run q.start = .ok ((),t) →
      State (ordinaryAt v q (home v.job) sp) q.start →
      State (ordinaryAt v q (home v.job) sp) t) :
    State (ordinaryName (home v.job) sp) p.defined := by
  have full := directMem p mem
  have initial := resolutionSetup p selected full hit cost
  refine (resolutionDrain p.first (fun j m => w.completed j ?_) ?_).1
  · rw [p.visits]
    exact List.mem_append_left _ (List.mem_append_right _ m)
  apply resolutionDirect p initial
  obtain ⟨xs,ys,schedule⟩ := List.append_of_mem mem
  have others := directNeighbors p selected schedule hit cost
  rw [schedule]
  intro j m h
  rcases List.mem_append.mp m with left | rest
  · exact others j (List.mem_append_left _ left) h
  rcases List.mem_cons.mp rest with rfl | right
  · apply resolutionVisit (w.completed _ full) h
    intro block found
    cases Option.some.inj (hit.symm.trans found)
    exact keep
  exact others j (List.mem_append_right _ right) h

/-- An ordinary slot protected at model exit remains absent through
the late drain and the final installation of effects. -/
theorem afterModel (p : Phases w) (empty : State (ordinaryName u sp) p.lowered) :
    st.resAt.get? (u,sp.lo,sp.hi) = none := by
  have last := (resolutionDrain p.second
    (fun j m => w.completed j (by rw [p.visits]; exact List.mem_append_right _ m)) empty).1
  have same := congrArg St.resAt w.output
  change st.resAt = w.final.resAt at same
  rw [same,p.finished]
  exact last.protectedSite

/-- Both branches of the translator lookup are absent. This uses
the actual instance key even when the selected visit was direct. -/
theorem lookupAbsent {i} {c : Cx} (p : Phases w) (selected : BodyLimits.roots st = .ok rs)
    (pos : At w i q) (state : c.st = st) (key : c.key = q.key)
    (empty : State (ordinaryName c.unit sp) p.lowered)
    (keep : ∀ z, (checkBlock q.sig q.item).run q.start = .ok ((),z) →
      State (specializedName q c.unit sp) q.start → State (specializedName q c.unit sp) z) :
    c.resAtRec c.unit sp = none := by
  rw [Cx.resAtRec,state,key,specializedAbsent selected pos keep]
  exact afterModel p empty

open BodyExpr (directSource)
open BodyExpr.Registry (Listed registered schedule firstDrain)

private theorem queuedMem (p : Phases w) (mem : v ∈ p.early ++ p.late) :
    v ∈ w.visits := by
  rw [p.visits,List.append_assoc]
  exact List.mem_append_right _ mem

/-- Even a queued method with a temporal return type is omitted from
the headers used to register executable formula bodies. -/
theorem queuedUnlisted (p : Phases w) (selected : BodyLimits.roots st = .ok rs)
    (mem : v ∈ p.early ++ p.late) : ¬ Listed st (home v.job) v.job.item := by
  have origin := (schedule p (registered p)).2 v mem
  obtain ⟨pos,cost⟩ := tailCost v.job.item
  have line := queuedLine p mem
  exact fun listed => origin.notDirect
    (directSource (BodyLimits.roots_spanInjective selected) line.unit cost listed)

/-- Formula calls during model lowering may read the checked formula
tail at its declaring unit. A queued method's name cannot occur there. -/
theorem queuedFormulas (p : Phases w) (selected : BodyLimits.roots st = .ok rs)
    (mem : v ∈ p.early ++ p.late) (hit : blockAt v = some q)
    (cost : ByRole.Cost sp (bodySites q.item) 1 .resolution) {name b j}
    (found : p.defined.callables.get? name = some (.formula f b j)) :
    Good ((ordinaryName (home v.job) sp).home j) f.body := by
  left
  intro live
  have same : j = home v.job := live.1
  subst j
  have line := queuedLine p mem
  rw [(line.block _ hit).2.1] at cost
  have listed := (firstDrain p (registered p)).1.2.2.2 name f b _ found
  refine ⟨checkDepth-1,otherBody (BodyLimits.roots_spanInjective selected) line.unit line.source
    cost ((fromFile st _).subset listed) ?_⟩
  exact fun eq => queuedUnlisted p selected mem (eq.symm ▸ listed)

private theorem directListed (p : Phases w) (mem : v ∈ p.direct) :
    Listed st (home v.job) v.job.item := by
  have jobs := Pass.direct p.calls
  have env := jobs.effect.toEffect.env.trans (Pass.logs p).1.env
  have pos := List.mem_map_of_mem (f := BodyHistory.Visit.job) mem
  rw [jobs.jobs] at pos
  obtain ⟨⟨u,h⟩,atSlot,job⟩ := List.mem_map.mp pos
  obtain ⟨j,_,found⟩ := List.mem_flatMap.mp atSlot
  obtain ⟨entry,listed,eq⟩ := List.mem_map.mp found
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  rw [← job]
  unfold Listed
  rw [env.itemsEq]
  exact List.mem_map.mpr ⟨entry,listed,rfl⟩

/-- The ordinary fallback for a queued body is already empty at
model entry. This needs no preservation premise for a direct block. -/
theorem queuedBeforeModel (p : Phases w) (selected : BodyLimits.roots st = .ok rs)
    (mem : v ∈ p.early ++ p.late) (hit : blockAt v = some q)
    (cost : ByRole.Cost sp (bodySites q.item) 1 .resolution) :
    State (ordinaryName (home v.job) sp) p.defined ∧
      ∀ j ∈ p.early, State (ordinaryName (home v.job) sp) j.before := by
  have initial := resolutionSetup p selected (queuedMem p mem) hit cost
  have line := queuedLine p mem
  rw [(line.block _ hit).2.1] at cost
  apply resolutionDrain p.first (fun j m => w.completed j (queuedMem p (List.mem_append_left _ m)))
  apply resolutionDirect p initial
  intro j direct
  apply resolutionOther p selected line.source cost (directMem p direct)
  intro same _ item
  have listed := directListed p direct
  rw [same,← item] at listed
  exact queuedUnlisted p selected mem listed

/-- The consumed part of the order survives queue pops. Every key
in the order has a signature, so no new formula can enter there. -/
structure FormulaLog (base s : St) : Prop where
  ledger : ∃ done, s.callableOrder.reverse = done ++ s.pending.map (·.key)
  signatures : ∀ k ∈ s.callableOrder, ∃ a, signature (s.callables.get? k) = some a
  previous : ∀ k f b j, s.callables.get? k = some (.formula f b j) →
    base.callables.get? k = some (.formula f b j)

theorem FormulaLog.progress {base s t : St} (prior : FormulaLog base s)
    (eff : Pass.Progress true s t) (nd : t.callableOrder.Nodup) : FormulaLog base t := by
  obtain ⟨done,e⟩ := prior.ledger
  have next := eff.ledger done e
  have growth := eff.toEffect.growth nd
  have sig : ∀ k ∈ t.callableOrder, ∃ a, signature (t.callables.get? k) = some a := by
    intro k mem
    by_cases old : k ∈ s.callableOrder
    · obtain ⟨a,hit⟩ := prior.signatures k old
      cases row : s.callables.get? k with
      | none => rw [row] at hit; contradiction
      | some c => exact ⟨a,by rw [growth.read row,← row]; exact hit⟩
    obtain ⟨added,eq,fresh,_⟩ := growth.enqueue
    have after := List.mem_reverse.mpr mem
    rw [next,eq,List.map_append,← List.append_assoc,← e] at after
    obtain ⟨mb,here,rfl⟩ := List.mem_map.mp ((List.mem_append.mp after).resolve_left
      (mt List.mem_reverse.mp old))
    obtain ⟨a,decl⟩ := fresh mb here
    exact ⟨a,decl.callable⟩
  refine ⟨⟨done,next⟩,sig,?_⟩
  intro k f b j found
  by_cases present : k ∈ t.callableOrder
  · obtain ⟨_,hit⟩ := sig k present
    rw [found] at hit
    contradiction
  exact prior.previous k f b j ((eff.toEffect.outside k present).1.symm.trans found)

theorem formulaLogAtModel (p : Phases w) (selected : BodyLimits.roots st = .ok rs) :
    FormulaLog p.declared p.defined := by
  have source : w.source.callableOrder.reverse = [] ++ w.source.pending.map (·.key) := by
    rw [recordingStartOfStable (w := w) (resolvedInputStability w)]
    rfl
  have ledger := (Pass.setupWithLedger p.setup).1 [] source
  have account := (Pass.setup p).2 (BodyLimits.roots_distinctDeclarations selected)
  have start : FormulaLog p.declared p.declared := by
    refine ⟨⟨[],ledger⟩,?_,fun _ _ _ _ => id⟩
    intro k m
    have mem := List.mem_reverse.mpr m
    rw [ledger,List.nil_append] at mem
    obtain ⟨mb,here,rfl⟩ := List.mem_map.mp mem
    obtain ⟨a,decl⟩ := account.pending mb here
    exact ⟨a,decl.callable⟩
  have nd := ((Pass.model p).trail.trans (Pass.logs p).2.1).unique
    (Pass.unique (BodyLimits.roots_distinctDeclarations selected))
  let inv := fun (s : St) (_ : List BodyHistory.Visit) =>
    s.callableOrder.Nodup → FormulaLog p.declared s
  refine (drain (xs := []) (P := inv) (Q := Completed) ?_ p.first
    (start.progress (Pass.direct p.calls).effect)
    (fun j m => w.completed j (queuedMem p (List.mem_append_left _ m)))).2 nd.order
  intro b prev mb ms z pop pre run unique
  have eff : Pass.Progress true {b with pending := ms} z :=
    (Pass.Safe.job (.instanceOf mb)).progress run
  have before := pre (eff.order.sublist.nodup unique)
  refine FormulaLog.progress ?_ eff unique
  refine ⟨?_,before.signatures,before.previous⟩
  obtain ⟨done,eq⟩ := before.ledger
  refine ⟨done ++ [mb.key],?_⟩
  rw [pop,List.map_cons] at eq
  simpa only [List.append_assoc,List.singleton_append] using eq

private theorem directFormulaBody (p : Phases w) (selected : BodyLimits.roots st = .ok rs)
    (mem : v ∈ p.direct) (hit : blockAt v = some q) {name b}
    (found : p.defined.callables.get? name = some (.formula q.item b (home v.job))) :
    q.item.body = default := by
  have inj := BodyLimits.roots_spanInjective selected
  have line := directLine p (Pass.unique (BodyLimits.roots_distinctDeclarations selected)) mem
  let a : Address := ⟨home v.job,none,(Check.blockTail q.item.body).sp,none,none⟩
  have spent : 1 ≤ weight a.span (sourceFns st a.unit) :=
    (chosenFacts line hit (tailCostAt q.item (checkDepth-1))).2 (directOrdinary p mem)
  have source : Rest a w.source := by
    apply startAt (k := quiet a) w.input rfl
    · rw [recordingStartOfStable (w := w) (resolvedInputStability w)]
      exact inj
    · rw [recordingStartOfStable (w := w) (resolvedInputStability w)]
      exact fun _ => spent
  have setup := BodyLayout.ConstantRows.setupSlots (a := quiet a) p inj (fun _ => spent) source
  have old := (formulaLogAtModel p selected).previous _ _ _ _ found
  have good := Good.formula (setup.calls name _ old)
  rcases good with apart | same
  · obtain ⟨d,x,y,run,eq⟩ := apart ⟨rfl,rfl⟩
    have charge := tailCostAt q.item d x y run
    change y.count (pin a.span) = x.count (pin a.span) at eq
    change x.count (pin a.span) + 1 ≤ y.count (pin a.span) at charge
    omega
  exact same

/-- The tail expression separates a direct job from formula bodies,
even if its resolution name is at another span. -/
theorem directFormulas (p : Phases w) (selected : BodyLimits.roots st = .ok rs)
    (mem : v ∈ p.direct) (hit : blockAt v = some q)
    (cost : ByRole.Cost sp (bodySites q.item) 1 .resolution) {name b j}
    (found : p.defined.callables.get? name = some (.formula f b j)) :
    Good ((ordinaryName (home v.job) sp).home j) f.body := by
  by_cases same : j = home v.job
  · subst j
    by_cases item : f = q.item
    · subst f
      exact .inr (directFormulaBody p selected mem hit found)
    have line := directLine p (Pass.unique (BodyLimits.roots_distinctDeclarations selected)) mem
    have listed := (firstDrain p (registered p)).1.2.2.2 name f b _ found
    have src : q.item ∈ sourceFns st (home v.job) := (line.block _ hit).2.1.symm ▸ line.source
    exact .inl fun _ => ⟨checkDepth-1,otherBody (BodyLimits.roots_spanInjective selected)
      line.unit src cost ((fromFile st _).subset listed) (Ne.symm item)⟩
  exact .inl fun live => (same live.1).elim

open BodyLayout.NamedDispatch.HeaderName.Lookup (Guard)
open BodyExpr.Lexical (Keeps)

/-- An unwritten expression site must remain empty. A header site
can be revisited while resolving a type, but any function recorded
there must retain its signature. Both follow the same model walk. -/
inductive ModelWatch where
  | vacant
  | header

def ModelWatch.Holds (watch : ModelWatch) (u : Nat) (sp : Span) (j : Nat) (s : St) : Prop :=
  match watch with
  | .vacant => State ((ordinaryName u sp).home j) s
  | .header => Guard u sp j s

variable {watch : ModelWatch}

namespace ModelWatch.Holds
variable {s : St} {j : Nat}

theorem cur (h : watch.Holds u sp j s) : s.cur = j := by
  cases watch
  · exact State.cur h
  · exact h.1

theorem atUnit (h : watch.Holds u sp j s) (i : Nat) :
    watch.Holds u sp i {s with cur := i} := by
  cases watch
  · exact State.atUnit h i
  · exact Guard.switch h i

theorem settingsSource (h : watch.Holds u sp j s) : Good ((ordinaryName u sp).home j) s.model := by
  cases watch
  · exact (show State _ _ from h).model
  · exact h.2.1

theorem specs (h : watch.Holds u sp j s) : Good ((ordinaryName u sp).home j) s.specs := by
  cases watch
  · exact (show State _ _ from h).specs
  · exact h.2.2.1

theorem applyStep {α : Type} [Support α] {work : Check.M α} {x t}
    (h : watch.Holds u sp j s) (run : work.run s = .ok (x,t))
    (safe : Slots.Safe ((ordinaryName u sp).home j) work)
    (guarded : Keeps (Guard u sp j) work) : watch.Holds u sp j t := by
  cases watch
  · exact (safe h run).1
  · exact guarded h run

end ModelWatch.Holds

/-- Inputs to model lowering for either kind of recorded visit.
The direct-block premise is used only for an actual direct job. -/
structure ModelInputs (watch : ModelWatch) (u : Nat) (sp : Span) (s : St) (unit : Nat := 0) : Prop where
  initial : watch.Holds u sp unit s
  log : FormulaLog s s
  formulas : ∀ name f b j, s.callables.get? name = some (.formula f b j) →
    Good ((ordinaryName u sp).home j) f.body

theorem modelInputs (p : Phases w) (selected : BodyLimits.roots st = .ok rs)
    (mem : v ∈ w.visits) (hit : blockAt v = some q)
    (cost : ByRole.Cost sp (bodySites q.item) 1 .resolution)
    (keep : v ∈ p.direct → ∀ t, (checkBlock q.sig q.item).run q.start = .ok ((),t) →
      State (ordinaryAt v q (home v.job) sp) q.start →
      State (ordinaryAt v q (home v.job) sp) t) :
    ModelInputs .vacant (home v.job) sp p.defined := by
  have h := formulaLogAtModel p selected
  have log : FormulaLog p.defined p.defined := ⟨h.ledger,h.signatures,fun _ _ _ _ => id⟩
  rw [p.visits,List.append_assoc] at mem
  rcases List.mem_append.mp mem with direct | queued
  · exact ⟨directExit p selected direct hit cost (keep direct),log,
      fun _ _ _ _ found => directFormulas p selected direct hit cost found⟩
  exact ⟨(queuedBeforeModel p selected queued hit cost).1,log,
    fun _ _ _ _ found => queuedFormulas p selected queued hit cost found⟩

/-- A committed continuation sees the updated state and only formulas
that were already registered at its input. No equality of the full
callable tables is required when the checker queues new methods. -/
theorem ModelInputs.progress {s t : St} {unit} (initial : ModelInputs watch u sp s unit)
    (eff : Pass.Progress true s t) (nd : t.callableOrder.Nodup)
    (held : watch.Holds u sp unit t) : ModelInputs watch u sp t unit := by
  have log := initial.log.progress eff nd
  exact ⟨held,⟨log.ledger,log.signatures,fun _ _ _ _ => id⟩,
    fun k f b j hit => initial.formulas k f b j (log.previous k f b j hit)⟩

theorem ModelInputs.step {s t : St} {α : Type} [Support α] {work : Check.M α} {x unit}
    (initial : ModelInputs watch u sp s unit) (run : work.run s = .ok (x,t))
    (nd : t.callableOrder.Nodup) (effects : Pass.Safe work)
    (safe : Slots.Safe ((ordinaryName u sp).home unit) work)
    (guarded : Keeps (Guard u sp unit) work) : ModelInputs watch u sp t unit :=
  initial.progress (effects.progress run) nd (initial.initial.applyStep run safe guarded)

theorem modelCallable {k : FocusAt true} {e : SExpr} (what : String) (src : Good k e) :
    Slots.Safe k (Check.callable e what) := by
  unfold Check.callable
  checker_slots

theorem modelBehavior {k : FocusAt true} {settings} (owner name) (src : Good k settings) :
    Slots.Safe k (Check.behavior settings owner name) := by
  have call := @modelCallable k
  unfold Check.behavior
  generalize Check.callable = invoke at call ⊢
  checker_slots

theorem modelActions {k : FocusAt true} {value : SExpr} (key init next state)
    (src : Good k value) : Slots.Safe k (Check.actionsOf value key init next state) := by
  have call := @modelCallable k
  have reached : ∀ x, Slots.Safe k (Check.reached x) := by
    intro x
    unfold Check.reached
    checker_slots
  unfold Check.actionsOf
  generalize Check.callable = invoke at call ⊢
  generalize Check.reached = reach at reached ⊢
  checker_slots

theorem modelExpectation {k : FocusAt true} (value : SExpr) (info noSt) :
    Slots.Safe k (Check.expectSetting value info noSt) := by
  unfold Check.expectSetting
  checker_slots

theorem modelNoStates {k : FocusAt true} (settings refinements) :
    Slots.Safe k (Check.noStates settings refinements) := by
  unfold Check.noStates
  simp only [pure_bind]
  checker_slots

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
